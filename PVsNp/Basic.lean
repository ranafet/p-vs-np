namespace PVsNp

/-- A finite word over an alphabet. The alphabet is intended to be finite. -/
abbrev Word (Alphabet : Type) := List Alphabet

/-- A language is a predicate deciding which words are yes-instances. -/
abbrev Language (Alphabet : Type) := Word Alphabet → Prop

/--
A deterministic decider in this file's abstract costed model.
`timeBound n` is a cost annotation for inputs of length `n`; this module does
not connect that annotation to an evaluator or verify it against a
Turing-machine execution. A concrete machine model is needed for that.
-/
structure Decider (Alphabet : Type) where
  accepts : Word Alphabet → Bool
  timeBound : Nat → Nat

/-- A numerical time bound is polynomial if it is bounded by `c * (n + 1)^k`. -/
def PolynomiallyBounded (timeBound : Nat → Nat) : Prop :=
  ∃ c k : Nat, ∀ n, timeBound n ≤ c * (n + 1) ^ k

/-- `machine` decides `language` when its Boolean answer is true exactly on it. -/
def Decides {Alphabet : Type} (machine : Decider Alphabet)
    (language : Language Alphabet) : Prop :=
  ∀ input, machine.accepts input = true ↔ language input

/-- In this abstract interface, a polynomially bounded deterministic decider exists. -/
def IsP {Alphabet : Type} (language : Language Alphabet) : Prop :=
  ∃ machine : Decider Alphabet,
    Decides machine language ∧ PolynomiallyBounded machine.timeBound

/--
An abstract certificate verifier. Its cost annotation is intended to be a
worst-case bound measured against the combined length of the instance and
certificate; this file does not verify the annotation against execution.
-/
structure Verifier (Alphabet : Type) where
  accepts : Word Alphabet → Word Alphabet → Bool
  timeBound : Nat → Nat

/--
In this abstract interface, a polynomially bounded verifier accepts some
polynomially bounded certificate exactly for the yes-instances.
-/
def IsNP {Alphabet : Type} (language : Language Alphabet) : Prop :=
  ∃ verifier : Verifier Alphabet,
    ∃ certificateC certificateK : Nat,
      PolynomiallyBounded verifier.timeBound ∧
      ∀ input, language input ↔
        ∃ certificate,
          certificate.length ≤ certificateC * (input.length + 1) ^ certificateK ∧
          verifier.accepts input certificate = true

/-- Every deterministic polynomial-time decision procedure is a verifier
that ignores its certificate, so P is contained in NP. -/
theorem p_subset_np {Alphabet : Type} (language : Language Alphabet) :
    IsP language → IsNP language := by
  intro hP
  rcases hP with ⟨machine, hdecides, c, k, htime⟩
  let verifier : Verifier Alphabet :=
    { accepts := fun input _certificate => machine.accepts input
      timeBound := fun n => c * (n + 1) ^ k }
  refine ⟨verifier, 1, 0, ?_, ?_⟩
  · refine ⟨c, k, ?_⟩
    intro n
    exact Nat.le_refl _
  · intro input
    constructor
    · intro hinput
      refine ⟨[], ?_, ?_⟩
      · simp
      · simpa [verifier] using (hdecides input).2 hinput
    · rintro ⟨certificate, _hcertificateBound, haccepts⟩
      simpa [verifier] using (hdecides input).1 haccepts

/-- The open equality P = NP, expressed as equality of membership for every language. -/
def PEqualsNP {Alphabet : Type} : Prop :=
  ∀ language : Language Alphabet, IsP language ↔ IsNP language

/-- Since P ⊆ NP, P = NP is equivalent to the currently unknown inclusion NP ⊆ P. -/
theorem p_eq_np_iff_np_subset_p {Alphabet : Type} :
    PEqualsNP (Alphabet := Alphabet) ↔
      (∀ language : Language Alphabet, IsNP language → IsP language) := by
  constructor
  · intro h language hNP
    exact (h language).2 hNP
  · intro h language
    constructor
    · exact p_subset_np language
    · exact h language

end PVsNp
