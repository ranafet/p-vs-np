import PVsNp.Basic
import PVsNp.TuringMachine

namespace PVsNp

/-- The complement of a language over the same alphabet. -/
def Complement {Alphabet : Type} (language : Language Alphabet) :
    Language Alphabet := fun input => ¬ language input

/-- Taking a complement twice recovers the original language (classically). -/
theorem complement_complement {Alphabet : Type} (language : Language Alphabet) :
    Complement (Complement language) = language := by
  classical
  funext input
  simp [Complement]

/-- Deterministic time bounded by a supplied numerical resource function.

As in `Basic`, this class uses an abstract cost annotation. It does not claim
that the annotation is verified against an execution. -/
def IsDTIME {Alphabet : Type} (bound : Nat → Nat)
    (language : Language Alphabet) : Prop :=
  ∃ machine : Decider Alphabet,
    Decides machine language ∧ ∀ n, machine.timeBound n ≤ bound n

/-- `P` is exactly the union of the polynomial deterministic time classes. -/
theorem isP_iff_exists_poly_dtime {Alphabet : Type}
    (language : Language Alphabet) :
    IsP language ↔
      ∃ c k : Nat, IsDTIME (fun n => c * (n + 1) ^ k) language := by
  constructor
  · rintro ⟨machine, hdecides, c, k, htime⟩
    exact ⟨c, k, machine, hdecides, htime⟩
  · rintro ⟨c, k, machine, hdecides, htime⟩
    exact ⟨machine, hdecides, c, k, htime⟩

/--
This is a consequence of the abstract interface, not a result about standard
complexity classes. `Decider.accepts` is an unrestricted Lean function and its
cost annotation is independent of execution, so classical logic can install
the language's characteristic function as a constant-cost decider.
-/
theorem abstract_isP_of_any_language {Alphabet : Type}
    (language : Language Alphabet) : IsP language := by
  classical
  let machine : Decider Alphabet :=
    { accepts := fun input => if language input then true else false
      timeBound := fun _ => 0 }
  refine ⟨machine, ?_, ?_⟩
  · intro input
    simp [machine]
  · exact ⟨0, 0, by
      intro n
      simp [machine]⟩

/-- Any NP language is in abstract `P` for the same modeling reason; this is
not a proof of the open standard `NP ⊆ P` question. -/
theorem abstract_np_subset_p {Alphabet : Type} (language : Language Alphabet) :
    IsNP language → IsP language := by
  intro _
  exact abstract_isP_of_any_language language

/-- In the abstract cost-annotated definitions, `P = NP` collapses because
`abstract_isP_of_any_language` makes every language lie in `P`. This theorem is
not the standard P-vs-NP result. -/
theorem abstract_p_equals_np {Alphabet : Type} : PEqualsNP (Alphabet := Alphabet) := by
  intro language
  constructor
  · exact p_subset_np language
  · intro _
    exact abstract_isP_of_any_language language

/-- Polynomial bounds are closed under composition. -/
theorem polynomiallyBounded_comp {f g : Nat → Nat}
    (hf : PolynomiallyBounded f) (hg : PolynomiallyBounded g) :
    PolynomiallyBounded (fun n => g (f n)) := by
  rcases hf with ⟨a, k, hf⟩
  rcases hg with ⟨b, j, hg⟩
  refine ⟨b * (a + 1) ^ j, k * j, ?_⟩
  intro n
  have hpos : 0 < n + 1 := by simp
  have hone : 1 ≤ (n + 1) ^ k := Nat.one_le_pow k (n + 1) hpos
  have hbase : f n + 1 ≤ (a + 1) * (n + 1) ^ k := by
    calc
      f n + 1 ≤ a * (n + 1) ^ k + 1 := Nat.add_le_add_right (hf n) 1
      _ ≤ a * (n + 1) ^ k + (n + 1) ^ k := Nat.add_le_add_left hone _
      _ = (a + 1) * (n + 1) ^ k := by rw [Nat.add_mul, Nat.one_mul]
  calc
    g (f n) ≤ b * (f n + 1) ^ j := hg (f n)
    _ ≤ b * ((a + 1) * (n + 1) ^ k) ^ j :=
      Nat.mul_le_mul_left b (Nat.pow_le_pow_left hbase j)
    _ = b * ((a + 1) ^ j * ((n + 1) ^ k) ^ j) := by rw [Nat.mul_pow]
    _ = b * ((a + 1) ^ j * (n + 1) ^ (k * j)) := by rw [← Nat.pow_mul]
    _ = b * (a + 1) ^ j * (n + 1) ^ (k * j) := by rw [← Nat.mul_assoc]

/-- The sum of two polynomially bounded functions is polynomially bounded. -/
theorem polynomiallyBounded_add {f g : Nat → Nat}
    (hf : PolynomiallyBounded f) (hg : PolynomiallyBounded g) :
    PolynomiallyBounded (fun n => f n + g n) := by
  rcases hf with ⟨a, k, hf⟩
  rcases hg with ⟨b, j, hg⟩
  refine ⟨a + b, k + j, ?_⟩
  intro n
  have hpos : 0 < n + 1 := by simp
  have hk : k ≤ k + j := Nat.le_add_right k j
  have hj : j ≤ k + j := Nat.le_add_left j k
  calc
    f n + g n ≤ a * (n + 1) ^ k + b * (n + 1) ^ j :=
      Nat.add_le_add (hf n) (hg n)
    _ ≤ a * (n + 1) ^ (k + j) + b * (n + 1) ^ (k + j) :=
      Nat.add_le_add
        (Nat.mul_le_mul_left a (Nat.pow_le_pow_right hpos hk))
        (Nat.mul_le_mul_left b (Nat.pow_le_pow_right hpos hj))
    _ = (a + b) * (n + 1) ^ (k + j) := by rw [Nat.add_mul]

/-- Flipping a deterministic decider's answer decides the complement. -/
theorem p_closed_under_complement {Alphabet : Type}
    (language : Language Alphabet) :
    IsP language → IsP (Complement language) := by
  rintro ⟨machine, hdecides, c, k, htime⟩
  let complementMachine : Decider Alphabet :=
    { accepts := fun input => !(machine.accepts input)
      timeBound := machine.timeBound }
  refine ⟨complementMachine, ?_, c, k, htime⟩
  intro input
  change (!(machine.accepts input) = true ↔ ¬ language input)
  cases hanswer : machine.accepts input with
  | false =>
      have hfalse : ¬ language input := by
        intro hlanguage
        have haccepts := (hdecides input).2 hlanguage
        simp [hanswer] at haccepts
      simp [hfalse]
  | true =>
      have htrue : language input := (hdecides input).1 hanswer
      simp [htrue]

/-- The co-classes are defined by membership of the complement. -/
def IsCoP {Alphabet : Type} (language : Language Alphabet) : Prop :=
  IsP (Complement language)

def IsCoNP {Alphabet : Type} (language : Language Alphabet) : Prop :=
  IsNP (Complement language)

/-- P is closed under complement, so `P = coP` in this abstract model. -/
theorem isCoP_iff_isP {Alphabet : Type} (language : Language Alphabet) :
    IsCoP language ↔ IsP language := by
  constructor
  · intro h
    have h' := p_closed_under_complement (Complement language) h
    rw [complement_complement] at h'
    exact h'
  · exact p_closed_under_complement language

/-- Every language in P is in coNP. -/
theorem p_subset_coNP {Alphabet : Type} (language : Language Alphabet) :
    IsP language → IsCoNP language := by
  intro h
  exact p_subset_np (Complement language) (p_closed_under_complement language h)

/-- A polynomially bounded many-one reduction, with explicit cost and output
length annotations. `outputLengthBound` makes the size of the produced
instance explicit for composing reductions. The two bound functions are required
to be monotone so composed bounds apply to the first map's actual output size. -/
structure ManyOneReduction (Source Target : Type) where
  map : Word Source → Word Target
  timeBound : Nat → Nat
  outputLengthBound : Nat → Nat
  timeBound_monotone : ∀ ⦃n m⦄, n ≤ m → timeBound n ≤ timeBound m
  outputLengthBound_monotone : ∀ ⦃n m⦄, n ≤ m →
    outputLengthBound n ≤ outputLengthBound m

/-- A language reduces to another when a polynomial-cost map preserves answers
and has polynomially bounded output length. As with `Decider`, the cost is an
abstract annotation rather than a verified evaluator. -/
def ManyOneReduces {Source Target : Type}
    (source : Language Source) (target : Language Target) : Prop :=
  ∃ reduction : ManyOneReduction Source Target,
    PolynomiallyBounded reduction.timeBound ∧
    PolynomiallyBounded reduction.outputLengthBound ∧
    (∀ input, (reduction.map input).length ≤
      reduction.outputLengthBound input.length) ∧
    (∀ input, source input ↔ target (reduction.map input))

/-- Every language many-one reduces to itself. -/
theorem manyOneReduces_refl {Alphabet : Type}
    (language : Language Alphabet) : ManyOneReduces language language := by
  refine ⟨⟨id, id, id, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro n m hnm
    exact hnm
  · intro n m hnm
    exact hnm
  · exact ⟨1, 1, by
      intro n
      simp⟩
  · exact ⟨1, 1, by
      intro n
      simp⟩
  · intro input
    exact Nat.le_refl _
  · intro input
    exact Iff.rfl

/-- Polynomial-time many-one reducibility is transitive. The composed resource
bounds account for both maps, and monotonicity lets the second map's costs be
bounded using the first map's output-size guarantee. -/
theorem manyOneReduces_trans {Source Middle Target : Type}
    {source : Language Source} {middle : Language Middle}
    {target : Language Target}
    (h₁ : ManyOneReduces source middle)
    (h₂ : ManyOneReduces middle target) :
    ManyOneReduces source target := by
  rcases h₁ with ⟨first, hfirstTime, hfirstOutput, hfirstLength, hfirstCorrect⟩
  rcases h₂ with ⟨second, hsecondTime, hsecondOutput, hsecondLength,
    hsecondCorrect⟩
  let composed : ManyOneReduction Source Target :=
    { map := fun input => second.map (first.map input)
      timeBound := fun n => first.timeBound n +
        second.timeBound (first.outputLengthBound n)
      outputLengthBound := fun n =>
        second.outputLengthBound (first.outputLengthBound n)
      timeBound_monotone := by
        intro n m hnm
        apply Nat.add_le_add
        · exact first.timeBound_monotone hnm
        · exact second.timeBound_monotone (first.outputLengthBound_monotone hnm)
      outputLengthBound_monotone := by
        intro n m hnm
        exact second.outputLengthBound_monotone
          (first.outputLengthBound_monotone hnm) }
  refine ⟨composed, ?_, ?_, ?_, ?_⟩
  · exact polynomiallyBounded_add hfirstTime
      (@polynomiallyBounded_comp first.outputLengthBound second.timeBound
        hfirstOutput hsecondTime)
  · exact @polynomiallyBounded_comp first.outputLengthBound
      second.outputLengthBound hfirstOutput hsecondOutput
  · intro input
    change (second.map (first.map input)).length ≤
      second.outputLengthBound (first.outputLengthBound input.length)
    calc
      (second.map (first.map input)).length ≤
          second.outputLengthBound (first.map input).length :=
        hsecondLength (first.map input)
      _ ≤ second.outputLengthBound (first.outputLengthBound input.length) :=
        second.outputLengthBound_monotone (hfirstLength input)
  · intro input
    exact (hfirstCorrect input).trans (hsecondCorrect (first.map input))

/-- An NP-hard language receives a polynomial many-one reduction from every
NP language (including languages over other alphabets). -/
def IsNPHard {Target : Type} (language : Language Target) : Prop :=
  ∀ {Source : Type} (source : Language Source),
    IsNP source → ManyOneReduces source language

/-- An NP-complete language is both in NP and NP-hard. -/
def IsNPComplete {Target : Type} (language : Language Target) : Prop :=
  IsNP language ∧ IsNPHard language

theorem IsNPComplete.isNPHard {Target : Type} {language : Language Target}
    (h : IsNPComplete language) : IsNPHard language := h.2

theorem IsNPComplete.inNP {Target : Type} {language : Language Target}
    (h : IsNPComplete language) : IsNP language := h.1

namespace TM

/-- A concrete bounded-time correctness predicate for the single-tape machine
model in `TuringMachine.lean`. `timeBound input.length` is actual fuel passed to
`runFor`; a terminal transition consumes one unit of fuel. -/
def DecidesWithin {stateCount alphabetSize : Nat}
    (machine : Machine stateCount alphabetSize)
    (language : Language (Fin alphabetSize))
    (timeBound : Nat → Nat) : Prop :=
  ∀ input, ∃ answer,
    runFor machine (timeBound input.length) input = some answer ∧
    (answer = true ↔ language input)

/-- A finite-alphabet language is in the concrete TM version of P when some
finite-state, single-tape machine decides it within polynomial fuel. This is
separate from `PVsNp.IsP`, whose time bounds are abstract annotations. -/
def IsP {alphabetSize : Nat}
    (language : Language (Fin alphabetSize)) : Prop :=
  ∃ stateCount : Nat,
    ∃ machine : Machine stateCount alphabetSize,
      ∃ c k : Nat,
        DecidesWithin machine language (fun n => c * (n + 1) ^ k)

end TM
end PVsNp
