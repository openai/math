module

public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.ClosureField
public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.DyadicAction

/-!
# Hops for MarkedOrbitBranch calls
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.MumfordTate

open Period Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags FlagInterpolation
open scoped Matrix.Norms.Elementwise

open Nonstandard Availability

open HodgeBounds SchwarzBounds
local notation "Wick" => SchwarzBounds.MarkedOrbitBranch

local instance (I : Type) : Nonempty (Leaf I) :=
  ⟨{ D := ⊥, P := fun _ => {algebraMap _ ℂ}, δ := 1, pos := one_pos, mass := by intro; simp }⟩

def toHop {H : Hall} {I : Type} (b : Wick H I) {i} (p : Pick b.leaf i) : EmbeddingReturn H where
  x := b.x
  y := b.plays p
  φ := p.aut.toRingHom
  via := RingHom.ext (b.plays_spec p)

lemma toHop_move {i : FI} {X : AffineSystem i} (g : X.Good)
    {Z : Hall} (f : Pass Z X.H) (e : TensorExpr) {I : Type}
    (b : Wick Z I) {j} (p : Pick b.leaf j) :
    (toHop (b.pass f) p).moveZ (pan X.V e).toArithmeticSystem = gammaOn X f e (b.jump p) := by
  apply ArithmeticSystem.Integral.up_injective
  rw [EmbeddingReturn.map_moveZ _ _ (four_pan g.four e).integral, gammaOn_jump g f e b p, MarkedOrbitBranch.jump,
    ArithmeticSystem.onAnchor_moor]; rfl

section
variable [M : World] {I : Ix} {Z : ★Hall}

abbrev PacketSteps (Z : ★Hall) (I : Ix) := ★(Wick Z I.α)

abbrev register (b : PacketSteps Z I) : PacketBook I := ✧b.leaf

variable (X : InternalSystem) (f : ★(Pass Z X.X.H)) (b : PacketSteps Z I)

abbrev depart : Head X := ✧(f.lift b.x)

abbrev ride (i) (p : CardAt (register b) i) : Availability.Jump X := ✧(toHop (b.pass f) p)
end

lemma ride_call : ∀ᵂ M, ∀ {X : InternalSystem} {I : Ix} [Finite I.E] [Nonempty I.E]
    {Z : ★Hall} {f : ★(Pass Z X.X.H)} {b : PacketSteps Z I},
    ☆(∀ i (p : Pick b.leaf i), X.X.Here (f.lift (b.plays p))) →
    ∀ {k α b₀ b₁ c S}, FieldBounds (register b) k c S → S.Finite →
    PlaceIn (vault S).subtype X (tplace X (depart X f b)) →
    IntervalOK k α b₀ b₁ → c < st α →
    Call X I (register b) k α b₀ b₁ (vault S) (depart X f b) (ride X f b) := by
  eventually M =>
  intro X I _ _ Z f b h k α b₀ b₁ c S l fin place ok hα
  refine ⟨ok, ‡ledger_ok ok.k l ok.α_lim hα, vault_closed S, vault_trdeg fin,place,?_,?_⟩
  · transfer [h]
    exact ⟨(b.pass f).le, fun _ p => (b.pass f).fixes p.has⟩
  intro i p
  unfold RightJump
  transfer [h]
  exact ⟨rfl,rfl,h i p⟩

end OAI.AlgebraicGeometry.ZilberPink.MumfordTate
