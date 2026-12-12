module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.Target
public import OAI.AlgebraicGeometry.ZilberPink.Transport.Admissibility

/-!
# Call arguments to availability
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups Matrix
open scoped Kronecker
open Period Nonstandard PeriodBounds MarkedSystems FormalFlags FlagInterpolation

variable [M : World] [Arith M]

open Transport

abbrev PacketBook (I : Ix) := ★(HodgeBounds.Leaf I.α)
abbrev CardAt {I : Ix} (L : PacketBook I) (i : I.E) := ★(HodgeBounds.Pick L i)
abbrev cardAut {I : Ix} {L : PacketBook I} {i : I.E} (p : CardAt L i) : ★(ℂ ≃+* ℂ) :=
  ☆p.aut

def rotate [AutWorld M] (K : Subfield (★ℂ)) (σ : ★(ℂ ≃+* ℂ)) : K →+* ★ℂ :=
  (asAut σ).toRingHom.comp K.subtype

structure IntervalOK (k α b₀ b₁ : ★ℝ) : Prop where
  k : Huge k
  α_lim : Limited α
  b₀_lim : Limited b₀
  b₁_lim : Limited b₁
  α_pos : 0 < st α
  gap : (1 + st α) / 2 < st b₀
  floor : 7/10 < st b₀
  interval : st b₀ < st b₁
  upper : st b₁ < 1

structure PacketBounds (I : Ix) (L : PacketBook I) (k α : ★ℝ) (K : Subfield (★ℂ)) : Prop where
  packet : Nonempty I.E
  finite : Finite I.E
  log : 1 + sLog k ≤ ☆L.δ * k ^ α
  fix_i : ☆(∀ i (p : HodgeBounds.Pick L i), p.aut Complex.I = Complex.I)
  height {z} : z ∈ K → ☆(IsAlgebraic ℚ z) ∧
    ☆(Arith.height z) ≤ ☆L.δ * k ^ α

structure Call (X : InternalSystem) (I : Ix) (L : PacketBook I) (k α b₀ b₁ : ★ℝ)
    (K : Subfield (★ℂ)) (x : Head X) (j : ∀ i, CardAt L i → Jump X) : Prop where
  interval : IntervalOK k α b₀ b₁
  book : PacketBounds I L k α K
  closed : IsAlgClosed K
  trdeg : Algebra.trdeg ℚ K < Cardinal.aleph0
  place : PlaceIn K.subtype X (tplace X x)
  overE : ☆(X.X.H.E ≤ L.D ∧ ∀ i (p : HodgeBounds.Pick L i), ∀ z : X.X.H.E, p.aut z = z)
  jump (i) (p : CardAt L i) : RightJump X x (cardAut p) (j i p)

/-- Implicit binder in Question for finite external expression index. -/
structure Question (X : InternalSystem) (I : Ix) (L : PacketBook I) (k α b₀ b₁ : ★ℝ)
    (K : Subfield (★ℂ)) (x : Head X) (j : ∀ i, CardAt L i → Jump X)
    (e : ★TensorExpr) [Finite (X.track e).E] (n : ℕ)
    (d w : (X.track e).E → ℤ) (F : ModuleFlag K (X.track e).E) : Prop where
  call : Call X I L k α b₀ b₁ K x j
  stock : Standard ☆(stock e)
  cost : (n : ★ℕ) = ☆(cost e)
  marks : MarkGrades X e d w
  high : High X e K.subtype (tplace X x) d F

/-- Stronger call context, for the generation interface. -/
structure Stage (S : Scale) (X : InternalSystem) (x : Head X) (j : S.Pick → Jump X) : Prop where
  good : S.Good
  closed : IsAlgClosed S.K
  trdeg : Algebra.trdeg ℚ S.K < Cardinal.aleph0
  place : PlaceIn S.K.subtype X (tplace X x)
  overE : S.Over ☆X.X.H.E
  jump (p : S.Pick) : RightJump X x p.aut (j p)

end OAI.AlgebraicGeometry.ZilberPink.Availability

namespace OAI.AlgebraicGeometry.ZilberPink.Transport.Scale
open Nonstandard Availability
variable [M : World] [Arith M] [AutWorld M] (S : Scale)

def twist (p : S.Pick) := rotate S.K p.aut

abbrev diagram [TwoAdic M] := Diagram.ofIn S.twist

end OAI.AlgebraicGeometry.ZilberPink.Transport.Scale
