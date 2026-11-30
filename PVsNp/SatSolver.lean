namespace PVsNp

/-- A CNF formula represented as a list of clauses of signed integer literals. -/
abbrev CNF := List (List Int)

/-- The variable index represented by a signed literal. -/
def literalVariable (literal : Int) : Nat := literal.natAbs

/-- Evaluate a signed literal using a list of Boolean values indexed by variable. -/
def evalLiteral (assignment : List Bool) (literal : Int) : Bool :=
  let value := assignment.getD (literalVariable literal) false
  if literal < 0 then !value else value

/-- A clause is true when at least one of its literals is true. -/
def evalClause (assignment : List Bool) (clause : List Int) : Bool :=
  clause.any (evalLiteral assignment)

/-- A CNF formula is true when all of its clauses are true. -/
def evalCNF (assignment : List Bool) (formula : CNF) : Bool :=
  formula.all (evalClause assignment)

/-- The number of variable indices from zero through the largest used index. -/
def variableCount (formula : CNF) : Nat :=
  formula.flatten.foldl
    (fun count literal => max count (literalVariable literal + 1)) 0

/-- Enumerate all Boolean lists of a given length. -/
def booleanVectors : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (booleanVectors n).flatMap fun assignment =>
      [false :: assignment, true :: assignment]

/-- Exhaustively search all assignments to the variables occurring in a formula. -/
def mySatSolver (formula : CNF) : Bool :=
  (booleanVectors (variableCount formula)).any (fun assignment =>
    evalCNF assignment formula)

theorem booleanVectors_length (n : Nat) :
    ∀ assignment ∈ booleanVectors n, assignment.length = n := by
  induction n with
  | zero =>
      intro assignment h
      simp [booleanVectors] at h
      subst assignment
      rfl
  | succ n ih =>
      intro assignment h
      rcases List.mem_flatMap.mp h with ⟨previous, hprevious, hassignment⟩
      have hpreviousLength := ih previous hprevious
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hassignment
      rcases hassignment with hassignment | hassignment
      · rw [hassignment, List.length_cons, hpreviousLength]
      · rw [hassignment, List.length_cons, hpreviousLength]

theorem booleanVectors_complete (n : Nat) (assignment : List Bool)
    (hassignment : assignment.length = n) : assignment ∈ booleanVectors n := by
  induction n generalizing assignment with
  | zero =>
      cases assignment with
      | nil => simp [booleanVectors]
      | cons value rest => simp at hassignment
  | succ n ih =>
      cases assignment with
      | nil => simp at hassignment
      | cons value rest =>
          have hrest : rest.length = n := by simpa using hassignment
          have hprevious := ih rest hrest
          apply List.mem_flatMap.mpr
          refine ⟨rest, hprevious, ?_⟩
          cases value <;> simp

private theorem sum_map_two {α : Type} (values : List α) :
    (values.map (fun _ => 2)).sum = 2 * values.length := by
  induction values with
  | nil => rfl
  | cons value values ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      calc
        2 + (values.map (fun _ => 2)).sum = 2 + 2 * values.length := by rw [ih]
        _ = 2 * values.length + 2 := Nat.add_comm _ _
        _ = 2 * (values.length + 1) := by
          rw [Nat.mul_add, Nat.mul_one]

theorem booleanVectors_length_eq_pow (n : Nat) :
    (booleanVectors n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [booleanVectors, List.length_flatMap, List.length_cons, List.length_nil]
      rw [sum_map_two, ih]
      simp [Nat.pow_succ, Nat.mul_comm]

/-- The solver returns true exactly when a satisfying finite assignment exists. -/
theorem mySatSolver_correct (formula : CNF) :
    mySatSolver formula = true ↔
      ∃ assignment, assignment.length = variableCount formula ∧
        evalCNF assignment formula = true := by
  unfold mySatSolver
  rw [List.any_eq_true]
  constructor
  · rintro ⟨assignment, hmember, hevaluates⟩
    exact ⟨assignment, booleanVectors_length _ assignment hmember, hevaluates⟩
  · rintro ⟨assignment, hlength, hevaluates⟩
    exact ⟨assignment, booleanVectors_complete _ assignment hlength, hevaluates⟩

/-- The solver's candidate list has `2 ^ variableCount formula` assignments.

This is an exponential search-space bound, not a polynomial-time claim. -/
theorem solver_search_space (formula : CNF) :
    (booleanVectors (variableCount formula)).length =
      2 ^ variableCount formula :=
  booleanVectors_length_eq_pow _

example : mySatSolver [] = true := by decide
example : mySatSolver [[]] = false := by decide
example : mySatSolver [[1, -1]] = true := by decide
example : mySatSolver [[1], [-1]] = false := by decide

end PVsNp
