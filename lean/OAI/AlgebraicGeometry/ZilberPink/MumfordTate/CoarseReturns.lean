module

public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.DyadicAction
import all OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.Dyadic.Comparison

/-!
# Colors via coarse supply

Using (also privately) InsertionMatch Back;
-/

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.MumfordTate

open Period Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open scoped Matrix.Norms.Elementwise

open ArithmeticOrbits HodgeBounds SchwarzBounds

local notation "O" => ℤ_[2]

/-- Colors of dyadic translates produce requests. -/
public lemma quill {Z : Hall} {I : Type} [DecidableEq I] [Fintype I]
    {ρ : Z.Anchor →* GL I O} (cont : Continuous ρ) {K : Type} [Finite K]
    (paint : (ρ).range → K) (lc : IsLocallyConstant paint)
    (stable : ∀ a b c, paint a = paint b → paint (c*a) = paint (c*b)) :
    ∃ (M : Dart Z) (tag : (ρ).range → M.I),
      Nat.card M.I ≤ Nat.card K ∧
      ∀ a p, M.act p (tag 1) = tag a → paint ((ρ).rangeRestrict p) = paint a := by
  obtain ⟨M,tag,n,h⟩ := InsertionMatch.exists_colorAction ρ cont ⟨K,paint,Set.toFinite _,lc,stable⟩
  exact ⟨M,tag,n.le.trans (Set.ncard_le_card _),fun a p e => (h a p e).choose_spec⟩

@[expose] public section

variable {i : FI} {X : AffineSystem i} {Z : Hall} {f : Pass Z X.H}
    {e : TensorExpr} {m : Z.Mark} {C : ℝ} {J : Type}

local notation "ρ" => gammaOn X f e

variable (X f m C) in
structure Mail (D : ℕ) (b : MarkedOrbitBranch Z J) : Prop where
  region {j} (p : Pick b.leaf j) : b.plays p ∈ sectorLocus X f m C
  home : ∃ (j : J) (p : Pick b.leaf j), p.aut = RingEquiv.refl ℂ ∧ b.plays p = b.x
  height : Arith.affineHeight ((b.pass f).pt ∘ X.coord) ≤ C
  mass : 1 ≤ D * b.leaf.δ * C

variable (X f e) in
def journey (b : MarkedOrbitBranch Z J) {j} (p : Pick b.leaf j) : (ρ).range :=
  (ρ).rangeRestrict (b.jump p)

lemma journey_up (g : X.Good) (b : MarkedOrbitBranch Z J) {j} (p : Pick b.leaf j) :
    GeneralLinearGroup.map (algebraMap O ℚ_[2]) (journey X f e b p).val =
      (pan X.V e).toArithmeticSystem.onAnchor ((b.pass f).jump p) :=
  gammaOn_jump g f e b p

lemma ReturnContext.mail (h : ReturnContext X f m C) (g : X.Good) {K : Type} [Finite K]
    (paint : (ρ).range → K) (lc : IsLocallyConstant paint)
    (stable : ∀ a b c, paint a = paint b → paint (c*a) = paint (c*b))
    [Finite J] (want : J → (ρ).range) (origin : ∃ j, want j = 1) :
    ∃ b : MarkedOrbitBranch Z J, Mail X f m C (Nat.card K) b ∧
      ∀ j (p : Pick b.leaf j), paint (journey X f e b p) = paint (want j) := by
  obtain ⟨M,tag,count,colors⟩ := quill (gammaOn_continuous g f e) paint lc stable
  obtain ⟨j,a⟩ := origin
  obtain ⟨b,hb⟩ := h.supply M (tag ∘ want) j
  refine ⟨b,⟨hb.region, ⟨j,hb.home⟩, hb.cost.1,hb.cost.2.trans ?_⟩,fun k p =>
    colors _ _ (by rw [← a]; exact hb.hits p)⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr count) b.leaf.pos.le) (zero_le_one.trans h.cost)

end
end OAI.AlgebraicGeometry.ZilberPink.MumfordTate
