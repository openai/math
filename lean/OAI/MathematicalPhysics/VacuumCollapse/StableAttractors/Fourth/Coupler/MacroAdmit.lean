module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Deck.MacroPatch
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.MacroWeather
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Margin.MacroMargin
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Region.ThirdKitRulings

/-!
# Allowable couplers at macro scales

These conditions do not depend on any ERun clocks/steps/frequencies.
They can test any point with clearance (`Margin`) in the region.
On any registered true macro chart they test the coupler as a *field*
(in cylinder components) for good oscillatory structure.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Coupler

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ep (K H)

variable [Epoch] {k : Shape}

/-- Good pairing on deck d. -/
def Fits (R : Region) (C : ℋ (Coupler k)) (d : ℋ Deck) : Prop :=
  Opt.Pair K d (K.val ^ R.soft) (H.val ^ (10000 : ℝ))
    (C.host ∘ d.host.y) (C.actual ∘ d.act.y)

/-- Region-wide bounds, agreement, pairing. The coupler coefficients
are normalized; users can exit this normalization separately. -/
structure Good (R : Region) (C : ℋ (Coupler k)) : Prop where
  tame (δ : ℋ ℝ) (hδ : Margin δ) (x : ℋ (X 4)) (hx : Ev (R.safeAt δ x)) :
    K.Tame x R.soft 0 C.host ∧ K.Tame x coarse 0 C.actual
  away (δ : ℋ ℝ) (hδ : Margin δ) (x : ℋ (X 4)) (hx : Ev (R.safeAt δ x)) :
    Ev (Away R.rulings (Ep.shutter ^ (0.8 : ℝ)) x) → Ev (C.actual x = C.host x)
  fits {δ : ℋ ℝ} (hδ : Margin δ) {S : Scale} {d : ℋ Deck}
    (hd : Deck.Stage R δ S false d) : Fits R C d

/-- Use host for both sides in a dummy chart. -/
def localize (free : Bool) (C : Coupler k) : Coupler k :=
  ⟨C.host, if free then C.host else C.actual⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Coupler
