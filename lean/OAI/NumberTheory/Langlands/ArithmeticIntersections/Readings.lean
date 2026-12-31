module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Portable.Correct.Register
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Screen.Valid.Register
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.Ordinary.Ord

/-! # Jensen motion registration statements, for readers -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Digit Arith BLine Filter
open scoped _root_.Topology

variable [HaveSun] {B : Base} [Full B.R] {T : PlaceTower}

/-- Locally constant on a disk common to all evaluations, at the
specified grouped prime. A single integrated equality, hence also
equality of the representatives at every evaluation. -/
def Still {p : Nat.Primes} {A : Row B.R.B}
    (V : Set (BLine (Tilt p (Cp p))))
    (x : Tilt p (Cp p) → (B.prime p).system A) : Prop :=
  ∀ z, pt z ∈ V → ∀ᶠ y in 𝓝 z, x y = x z

namespace Persistence.Portable

variable (P : Portable B T)

/-- Physical model value in the integrated arithmetic system. -/
def printed (w) (p : Nat.Primes) (D : ALab finiteKit) (U : DShell p D) :
    (B.prime p).system (P.row w D.lab) :=
  (P.states w p).rep ((P.model w p).read D U)

def PrintedMoves (m : Marking B) : Prop :=
  ∀ w {p : Nat.Primes} {S : Study (Tilt p (Cp p))} {V}, S.Domain V →
  ∀ {D : ALab finiteKit} [PPower p D] {U}, MovesOn S V U →
    m.Registers S V (fun z => P.printed w p D (U z)) ∧
    Still V (fun z => P.printed w p D (U z))

end Persistence.Portable

namespace BX.Ordinary

variable {C : GField → ℝ} {o : OrdFrame} (X : Ordinary B T C o)

/-- Lifted ordinary model value in the integrated arithmetic system. -/
def printed (t) (p : Nat.Primes) (D : o.replica)
    (U : OShell p (fun i => D.seq i)) :
    (B.prime p).system (X.lift.row t D.obj.lab) :=
  X.lift.loc t _ ((X.screen.ordModel p (B.prime p)).read D U)

def PrintedMoves (m : Marking B) : Prop :=
  ∀ t {p : Nat.Primes} {S : Study (Tilt p (Cp p))} {V}, S.Domain V →
  ∀ {D : o.replica} [∀ i, PPower p (D.seq i)] {U}, WideMovesOn o.digitScale S V U →
    m.Registers S V (fun z => X.printed t p D (U z)) ∧
    (BranchMovesOn o.digitScale S V U → Still V (fun z => X.printed t p D (U z)))

end BX.Ordinary
end OAI.NumberTheory.Langlands.ArithmeticIntersections
