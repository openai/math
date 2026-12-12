module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.Specialization
public import OAI.AlgebraicGeometry.ZilberPink.Transport.SingleTransport

/-! Interface to the disk sampling argument.
A seed (on one band) with anchors, pp residue, specialization,
pp residue. PiecewiseMinimality guarantees geometry and arithmetic for layout of
any size with this single color. Conclusions simultaneous for all
such requests via a filter.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Transport.Protocol
open Grid ValuedLattice Nonstandard OAI.NumberTheory.Transcendence Groups PeriodBounds
open Filter

section

variable [M : World] [Arith M] [ExactWireKit M]
variable {S : Scale} (P : Protocol S)

structure Report where
  n : ★ FI
  dim : Standard ☆(Fintype.card n.α)
  R : ★ Region
  len : Limited ((☆(R.len) : ★ ℕ) / S.ρ)
  small : (stereo n R).Small S.ρ
  x : P.Sample (stereo n R)
  music : PiecewiseMinimality x
  A : Wire
  B : Wire
  smallA : A.Small S.ρ
  smallB : B.Small S.ρ
  Y : Wire
  Z : Wire
  one : DropSpec ((stereo n R).prod (A.prod B)) Y
  two : DropSpec Y Z
  y : P.Center Y
  spec : Refocus (fun q => residue one (prod (x q) (prod ⊥ ⊤))) y

variable {P}

def Report.z (r : Report P) : P.Center r.Z :=
  fun q => residue r.two (r.y q)

def Report.Agrees (r : Report P) (d : P.GridChoice) : Prop :=
  ∀ i j, size (r.z (d,i)) = size (r.z (d,j))

end

def Sampling : Prop :=
  ∀ᵂ M, ∀ [ExactWireKit M] {S : Scale}, S.Good → ∀ P : Protocol S,
    ∃ F : Filter P.GridChoice, F.NeBot ∧ ∀ r : Report P, ∀ᶠ d in F, r.Agrees d

end OAI.AlgebraicGeometry.ZilberPink.Transport.Protocol
