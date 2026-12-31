module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Dressing.Gain -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Dressing.Crossing -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthExteriorBalance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Dressing.DeckAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Climate -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdFillRegion
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonScales
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SecondFoundryPeriod
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthExteriorPeriod
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinLinear

/-!
# Approximate equations in the exterior (EXLow)

* Solution accuracy on the safe zones and collar.
* The low-input solve, used on clear sources.
* The local correction gain for the constraint system (for EXVac).
* The rescaled crossing path `crossingX` to extrapolate through post.
-/

public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open scoped Tactic.Generic
open ER Cyl
open Fill Fill.Dressing -- internal

/-- Collar of high agreement with the nominal metric. -/
@[expose] def inletX [Epoch] [Cur] : Set (X 4) :=
  {x | x ∈ tube 1 ∧ startX .inner x ∈ Set.Icc 0.5 25}

/-- Equation accuracy through the operating zones. -/
theorem gX_residual : Usually (
    ∀ s : Side,
      (View.of H (zoneX s 0.8 macroX)).Low lowX (- (lowX : ℝ))
        (s.region.frozen.F (gX s))) := /-impl-/ by
  generic e =>
    have : Underway := demand% underway
    exact finished_residual (demand% climate)

/-- Collar comparison of fields and constraint. -/
theorem gX_agree : Usually (
    (View.of H inletX).Low (2 * lowX) (-2 * lowX) (gX .inner - gStar) ∧
    (View.of H inletX).Low (2 * lowX) (-2 * lowX)
      (Region.annulus.frozen.C (gX .inner))) := /-impl-/ by
  generic e =>
    have : Underway := demand% underway
    have : Ladder := demand% ladder
    exact finished_inlet (demand% climate)

/-- Low exterior solve. Acceleration normalization in chart; for use with
low sources on clear patches, hence the agreement condition on the source. -/
theorem solve_lowX : Usually (
    ∀ (s : Side) (T : ℋ ℝ),
      Ev (∃ n : ℕ, T = n * Δ ∧ 1 ≤ T ∧ T ≤ H.val) →
    ∀ (a : ℋ ℝ),
      Ev (3 < a) → H.Lo 0 (a - 3) →
    ∀ (f : ℋ TenF) (c : ℝ),
      (View.all H _).Band 0 (σX / 10) c f →
      Ev (PerX T f ∧ StartsX s a f) →
      Ev (∀ x, f x ≠ 0 → s.region.actual x = s.region.host x) →
    ∃ u : ℋ TenF,
      Ev (COn ⊤ u Set.univ ∧ PerX T u ∧ StartsX s 3 u) ∧
      (View.all H _).Band 0 5 (c + 10) u ∧
      (View.of H (zoneX s 2 widthX)).Low vacX (c - vacX)
        (s.region.frozen.linF (gX s) u - f)) := /-impl-/ by
  generic e =>
    have : Underway := demand% underway
    have : Ladder := demand% ladder
    have c := demand% climate
    intro s T p a ha lo f b bd start clear
    obtain ⟨u, r, h, q⟩ := Underway.win.linear s T p a ha lo f b bd start
      (fun y hy => clear_force clear y hy)
    refine ⟨u, r, h, ?_⟩
    intro y hy
    apply (q y hy).congr
    evt [zone_mirror c s hy (by norm_num) cv_width] with g
    rw [emission]
    filter_upwards [g] with z hz
    rw [Pi.sub_apply, Pi.sub_apply, hz.linF]
    rfl

/-! ## Local repair for the constraint -/

/-- Slow plus ribbon class at inlet `a`, slow cap `b`, size `c`. -/
def CorX [Epoch] : Side → ℝ → ℝ → ℝ → (ℋ VecF) → Prop := /-impl-/
  Cor

/-- Ratio due to mixed normalization of the tube solve. -/
def qRatioX [Epoch] [Cur] : Side → ScalF := /-impl-/
  factor pilot

theorem qRatioX_band : Usually (
    ∀ s, (View.of H (zoneX s 0.8 macroX)).Band 0 5 5 (qRatioX s)) := /-impl-/ by
  generic e =>
    have : Underway := demand% underway
    have : Ladder := demand% ladder
    exact factor_band

theorem corX_band : Usually (
    ∀ (s : Side) a b c (v : ℋ VecF), CorX s a b c v →
      Ev (PerX Δ v ∧ StartsX s a v) ∧
      (View.all H _).Band 0 5 (c + 10) v) := /-impl-/ by
  generic e =>
    intro s a b c v h
    exact ⟨Cor.ready h, Cor.band h⟩

/-- Add a slow field at wider cap or earlier inlet.
Like `corX_gain` we restrict to a fixed range of inlets
(even though that restriction isn't needed here). -/
theorem corX_add_slow : Usually (
    ∀ (s : Side) a b c (v : ℋ VecF), CorX s a b c v →
    ∀ a' b' c', 1 ≤ a' → a' ≤ a → a ≤ 1.4 →
      υX^2 ≤ b → b ≤ b' → b' ≤ 2 * υX^2 → c ≤ c' →
    ∀ w : ℋ VecF,
      Ev (PerX Δ w ∧ StartsX s a' w) →
      (View.all H _).Band 0 b' c' w →
      CorX s a' b' c' (v + w)) := /-impl-/ by
  generic e =>
    have : Underway := demand% underway
    have : Ladder := demand% ladder
    intro s a b c v h a' b' c' _ ha _ lo hb hi hc w
    exact Cor.add_slow h ha hb hc ⟨lo.trans hb, hi⟩

/-- Initial representative, allowing any cap-zero inlet multiplier. -/
theorem corX_initial : Usually (
    ∀ (s : Side) (χ : ℋ ScalF),
      Ev (PerX Δ χ ∧ StartsX s 1.3 χ) →
      (View.all H _).Band 0 0 0 χ →
      ∃ v : ℋ VecF, CorX s 1.3 (υX^2) 10 v ∧
        ∀ x : ℋ (X 4), Ev (x ∈ zoneX s 0.8 macroX) →
          H.Negl (v x - χ x • s.region.frozen.C (gX s) x)) := /-impl-/ by
  generic e =>
    have : Underway := demand% underway
    have : Ladder := demand% ladder
    have n := demand% climate
    have p := demand% stationX_periodic
    intro s χ r d
    obtain ⟨v, k, u⟩ := initial_cor Range.seed (p.mono fun p => p s) (by norm_num) χ r d
    refine ⟨v, k, fun x hx => (u x (onDeck_of_zone hx)).congr ?_⟩
    evt [(onDeck_of_zone hx).see n] with m
    rw [emission, m.C]

/-- Local repair step. Remainder `f` is slow, as needed for a host solve.
The gain is stated with value-only negligible residual. -/
theorem corX_gain : Usually (
    ∀ (s : Side) a b c (v : ℋ VecF), CorX s a b c v →
    ∀ a', 1 ≤ a' → a' < a → a ≤ 1.4 →
      υX^2 ≤ b → b ≤ 2 * υX^2 →
      ∃ r f : ℋ VecF, CorX s a' b (c - 0.1) r ∧
        Ev (PerX Δ f ∧ StartsX s a' f) ∧
        (View.all H _).Band 0 b (c - 0.1) f ∧
        ∀ x : ℋ (X 4), Ev (x ∈ zoneX s 0.8 macroX) →
          H.Negl (s.region.frozen.cF s.region.host r x -
            (s.region.frozen.cF s.region.host v x -
             qRatioX s x • s.region.frozen.cF (gX s) v x +
             f x))) := /-impl-/ by
  generic e =>
    have : Underway := demand% underway
    have : Ladder := demand% ladder
    have n := demand% climate
    intro s a b c v h a' e g t lo hi
    obtain ⟨_, _, k⟩ := Cor.gain h ⟨lo, hi⟩ e g t
    exact ⟨_, _, k.cor, k.ready, k.band, fun _ hx => k.post h n (onDeck_of_zone hx)⟩

/-- A rescaled crossing path for extrapolating the value of the constraint. -/
theorem crossingX : Usually (
    ∀ (s : Side) (x : ℋ (X 4)),
      Ev (x ∈ zoneX s 0.8 (1000*widthX) ∧ -(1000*widthX) ≤ postX s x) →
      ∃ p : ℋ (ℝ → X 4),
        Ev (p 0 = x ∧ Set.MapsTo p (Set.Icc (-2) (-1))
          (zoneX s 2 (-(1000*widthX)))) ∧
        ∀ t : ℋ ℝ, Ev (t ∈ Set.Icc (-2) 0) →
          H.g.Sym ⊤ (s.region.frozen.C (gX s) ∘ p) t
            (fun _ => H.val ^ (-υX / 2)) (H.val ^ (5:ℕ))) := /-impl-/ by
  generic e =>
    have : Underway := demand% underway
    have : Ladder := demand% ladder
    intro s x
    exact across_post (demand% climate)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
