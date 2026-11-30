namespace PVsNp
namespace TM

/-- The head can move one cell left or right after a transition. -/
inductive Direction where
  | left
  | right
  deriving DecidableEq, Repr

/--
An instruction either writes a symbol and changes state, or halts with an
accept/reject result.
-/
inductive Instruction (State Symbol : Type) where
  | move (nextState : State) (writeSymbol : Symbol) (direction : Direction)
  | accept
  | reject

/--
A deterministic, single-tape Turing machine with finitely many states and
finitely many tape symbols, represented by `Fin` types. Its transition table
is total: every state/symbol pair has an instruction.
-/
structure Machine (stateCount alphabetSize : Nat) where
  blankSymbol : Fin alphabetSize
  startState : Fin stateCount
  transition : Fin stateCount → Fin alphabetSize →
    Instruction (Fin stateCount) (Fin alphabetSize)

/--
A tape with finite stored regions around the head. `left.head` and
`right.head` are the cells nearest the head; cells beyond either list are
implicitly blank.
-/
structure Tape (Symbol : Type) where
  left : List Symbol
  current : Symbol
  right : List Symbol

namespace Tape

/-- Place the head on the first input symbol; an empty input reads blank. -/
def ofInput {Symbol : Type} (blankSymbol : Symbol) (input : List Symbol) :
    Tape Symbol :=
  match input with
  | [] => { left := [], current := blankSymbol, right := [] }
  | first :: rest => { left := [], current := first, right := rest }

/-- Write the current cell, then move the head one cell in `direction`. -/
def writeAndMove {Symbol : Type} (tape : Tape Symbol) (blankSymbol writeSymbol : Symbol)
    (direction : Direction) : Tape Symbol :=
  match direction with
  | .right =>
      match tape.right with
      | [] =>
          { left := writeSymbol :: tape.left
            current := blankSymbol
            right := [] }
      | nextSymbol :: remaining =>
          { left := writeSymbol :: tape.left
            current := nextSymbol
            right := remaining }
  | .left =>
      match tape.left with
      | [] =>
          { left := []
            current := blankSymbol
            right := writeSymbol :: tape.right }
      | nextSymbol :: remaining =>
          { left := remaining
            current := nextSymbol
            right := writeSymbol :: tape.right }

end Tape

/-- A machine configuration consists of the control state and tape. -/
structure Configuration (State Symbol : Type) where
  state : State
  tape : Tape Symbol

/-- The initial configuration for an input word. -/
def initialConfiguration {stateCount alphabetSize : Nat}
    (machine : Machine stateCount alphabetSize)
    (input : List (Fin alphabetSize)) :
    Configuration (Fin stateCount) (Fin alphabetSize) :=
  { state := machine.startState
    tape := Tape.ofInput machine.blankSymbol input }

/--
Run from a configuration for at most `fuel` transition lookups. `some true`
and `some false` mean accept and reject; `none` means the fuel ran out before
an accept/reject instruction was reached. A terminal instruction consumes one
fuel unit, just like a move instruction.
-/
def runFrom {stateCount alphabetSize : Nat}
    (machine : Machine stateCount alphabetSize) :
    Nat → Configuration (Fin stateCount) (Fin alphabetSize) → Option Bool
  | 0, _ => none
  | fuel + 1, configuration =>
      match machine.transition configuration.state configuration.tape.current with
      | .accept => some true
      | .reject => some false
      | .move nextState writeSymbol direction =>
          runFrom machine fuel
            { state := nextState
              tape := Tape.writeAndMove configuration.tape machine.blankSymbol
                writeSymbol direction }

def runFor {stateCount alphabetSize : Nat}
    (machine : Machine stateCount alphabetSize) (fuel : Nat)
    (input : List (Fin alphabetSize)) : Option Bool :=
  runFrom machine fuel (initialConfiguration machine input)

end TM
end PVsNp
