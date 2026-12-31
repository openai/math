module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Dip
public import OAI.NumberTheory.Langlands.Digit.ShellAPI

/-!
# Sewing two spectral shells: the local energy formula
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open ArithmeticGeometry.Langlands

open Filter MeasureTheory Set Real Measurements
open scoped ENNReal Topology
open ENNReal (ofReal)
open Digit

section Geometry

variable {X : Type} [Lattice X] (g : Geometry X) [g.Laws]

/-- The bill along one slice after log shell integration. -/
def charge (x z : X) (h : ℝ) : ℝ :=
  g.gap g.std (x ⊓ g.delta h z) + g.gap g.std (g.std ⊓ g.delta (-h) g.std)

/-- Colength of the intersection. -/
lemma colength {x z : X} (hx : g.valid x) (hz : g.valid z) (he : g.gap x g.std = 0) :
    g.gap g.std (x ⊓ z) = g.cost x + g.gap x z := by
  have h := g.valid_inf hx hz
  have h0 := g.gap_of_le h hx inf_le_left
  have hZ := g.gap_zero_trans h hx g.valid_std h0 he
  have hh := g.cost_sub h hx
  rw [h0, g.gap_inf hx hz] at hh
  have : g.cost (x ⊓ z) = g.gap g.std (x ⊓ z) := by rw [Geometry.cost, hZ, sub_zero]
  rw [← this]
  linarith only [hh]

lemma charge_pair {x z : X} (hx : g.valid x) (hz : g.valid z) (he : g.gap x g.std = 0)
    {h : ℝ} (hh : 0 ≤ h) :
    charge g x z h + charge g x z (-h) =
    g.cost x + g.cost z + 2*g.mass*h + (g.gap (g.delta h x) z + g.gap (g.delta h z) x) := by
  have hs (t : ℝ) :
      g.gap g.std (g.std ⊓ g.delta t g.std) = max t 0 * g.mass := by
    rw [g.gap_inf g.valid_std (g.valid_delta _ g.valid_std)]
    simpa only [g.delta_zero, sub_zero] using g.gap_delta_delta_same g.valid_std 0 t
  have hv := g.gap_shift hx hz 0 (-h)
  rw [g.delta_zero, zero_sub, neg_neg] at hv
  have hw := g.cost_sub hx (g.valid_delta h hz)
  rw [g.cost_delta h hz] at hw
  rw [charge, charge, neg_neg, colength g hx (g.valid_delta h hz) he,
    colength g hx (g.valid_delta (-h) hz) he, hs, hs, max_eq_left hh,
    max_eq_right (neg_nonpos.mpr hh), hv]
  linarith only [hw]

lemma geometry_dip {a b H B : ℝ} (hH : 0 ≤ H) {x z : X}
    (hx : g.Window 0 B x) (hz : g.Window 0 B z) {f : Plane → ℝ≥0∞}
    (hf : AEMeasurable f (strip a b))
    (he : ∀ y : ℝ, slice a b f y = ofReal (charge g x z (H*y)) ∧
      0 ≤ charge g x z (H*y)) :
    Dip H g.mass (g.cost x + g.cost z) (g.dSq x z) (g.rank x z) B
      (∫⁻ u, f u ∂(strip a b)) := by
  have hc : 0 ≤ g.cost x + g.cost z := by
    linarith only [hx.cost_lower, hz.cost_lower]
  let r := fun t => g.gap (g.delta t x) z + g.gap (g.delta t z) x
  have hr : Dipola r (g.dSq x z) (g.rank x z) B := by
    refine ⟨?_, ?_, ?_, ?_, rfl⟩
    · exact fun t _ => add_nonneg (g.gap_nonneg (g.valid_delta _ hx.valid) hz.valid)
        (g.gap_nonneg (g.valid_delta _ hz.valid) hx.valid)
    · exact (g.integrableOn_gap_delta hx.valid hz.valid _).add
        (g.integrableOn_gap_delta hz.valid hx.valid _)
    · intro t _ ht
      have ht' : B - 0 ≤ t := by simpa
      unfold r
      rw [hx.gap_delta_zero hz ht', hz.gap_delta_zero hx ht', add_zero]
    · simp only [r, g.delta_zero, Geometry.rank]
  apply dip hH g.mass_nonneg hc hr hf
  intro y hy
  have he' := hx.lo
  rw [g.delta_zero] at he'
  rw [(he _).1, (he (-y)).1, ← ENNReal.ofReal_add (he y).2 (he (-y)).2,
    mul_neg, charge_pair g hx.valid hz.valid he' (mul_nonneg hH hy.le), ← mul_assoc]

end Geometry

variable {p : ℕ} [Fact p.Prime] {M : Type} [AddCommGroup M] [Module (AinfC p) M]

/-- Formula to expect of the integrand on the strip. -/
def DigCharge (U V : Shell p M) (a b H : ℝ) (f : Plane → ℝ≥0∞) : Prop :=
  ∀ u ∈ Ioc a b, ∀ t,
    f ⟨exp (-u), t⟩ = boxOut p (std p M) (U u ⊓ shift (H*t) (V u)) ∧
    f ⟨-exp (-u), t⟩ = boxOut p (std p M) (std p M ⊓ shift (H*t) (std p M))

variable {a b : ℝ} [FiberFacts p M] [ShellFacts p M a b]
local notation "g" => shellOn p M a b

theorem DigCharge.dip {U V : Shell p M} {H B : ℝ} (hH : 0 ≤ H)
    (hU : (g).Window 0 B U) (hV : (g).Window 0 B V) {f : Plane → ℝ≥0∞}
    (hf : AEMeasurable f (strip a b)) (hd : DigCharge U V a b H f) :
    Dip H (g).mass ((g).cost U + (g).cost V) ((g).dSq U V) ((g).rank U V) B
      (∫⁻ z, f z ∂(strip a b)) := by
  refine geometry_dip g hH hU hV hf fun y => ?_
  let P := U ⊓ delta (H*y) V
  let N := (g).std ⊓ delta (-(H*y)) (g).std
  have hu : IsShellOn U a b := hU.valid
  have hv : IsShellOn V a b := hV.valid
  have hs : IsShellOn (g).std a b := isShellOn_std
  have hp : IsShellOn P a b := hu.inf (hv.delta _)
  have hn : IsShellOn N a b := hs.inf (hs.delta _)
  refine slice_real (fun u h => ?_) (ShellFacts.integrable_gap hs hp)
    (ShellFacts.integrable_gap hs hn) rfl
  dsimp only
  have he (W : Shell p M) (hW : IsShellOn W a b) (c : ℝ≥0∞)
      (hc : c = boxOut p ((g).std u) (W u)) :
      ofReal (exp u) * c = ofReal (exp u * boxGap p ((g).std u) (W u)) ∧
      0 ≤ exp u * boxGap p ((g).std u) (W u) := by
    rw [hc, boxGap, ENNReal.ofReal_mul (exp_pos _).le,
      ENNReal.ofReal_toReal (FiberFacts.finite (hs.isLat h) (hW.isLat h))]
    exact ⟨rfl, by positivity⟩
  refine ⟨he P hp _ ?_, he N hn _ ?_⟩
  · rw [(hd u h _).1, ← mul_assoc]
    rfl
  · rw [(hd u h _).2, ← mul_assoc, mul_neg, ← neg_mul]
    rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
