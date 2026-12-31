module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Airtight
public import OAI.NumberTheory.Langlands.LatticeModifications.Traj.Bracket
public import OAI.NumberTheory.Langlands.Digit.Moves
public import OAI.NumberTheory.Langlands.BLine.Box.Test

/-!
An arioso is a line of trajectories with analytic playback geometry:
around any box, raw shells can be arranged in a common environment,
with common height and moving paths.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas
open Cyc LatticeModifications BLine

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]

def Arioso (t : Pt p → Traj p ι) : Prop :=
  ∀ b : Box (K p), b.set ⊆ punct p →
  ∃ U, IsOpen U ∧ U ⊆ punct p ∧ b.set ⊆ U ∧
    ∀ s : Study (K p), U ⊆ s.region → s.RegOn U id →
    ∀ H, 0 ≤ H →
    ∃ (E : Traj.Env p ι) (T : K p → Traj p ι),
      (∀ z : Pt p, pt z.val ∈ U → T z.val = t z) ∧
      (∀ z, E.Bounds (T z) H) ∧
      (∀ z z', Fr.height (T z).M = Fr.height (T z').M) ∧
      Digit.MovesOn s U (fun z => E.path (T z).M 0) ∧
      Digit.MovesOn s U (fun z => E.path (T z).M H)

end OAI.NumberTheory.Langlands.ArithmeticShtukas
