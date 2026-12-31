module

public import OAI.MathematicalPhysics.NavierStokes.TerminalTrace.Statement
import OAI.MathematicalPhysics.NavierStokes.TerminalTrace.Upper
import OAI.MathematicalPhysics.NavierStokes.TerminalTrace.Peak
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# From bubbles to critical growth and trace (Paper IV)

Applications of level estimates. We use the same estimates on the way in
and on the terminal trace. Also: lemmas for passage to ancient snapshots.

Essentials:

* `Profile.logs`: abstract argument for both preterminal and terminal log estimates.
  Keeps the upper estimate of `cor:log`; gets lower bound on each scale from
  a bubble instead of first passing through cubed-L³ concentration.
* `mass_tendsto`, `mass_zoom`, `not_mem`: tools for `AncientLimits.snapshot`.
* `critical`, `terminalTrace` give the results.
-/

open OAI.Analysis.Fourier.WeightedSobolev OAI.Analysis.HeatKernel OAI.Analysis.LorentzSpace
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

open _root_.MeasureTheory Filter Set
open scoped ENNReal Real Topology
open ENNReal (ofReal)

namespace TerminalTrace
open scoped FastVector FastLp FastSob

open Lorentz

/-! ## Integrating level bounds -/

-- If bounding the cube of the level size from above by a constant or
-- a linear function, we'll use these two integrals.
def ramp (a p t : ℝ) := (ofReal (a * t)) ^ p / ofReal t
def flat (a p t : ℝ) := (ofReal a) ^ p / ofReal t

section

variable {a p b l : ℝ}

lemma below (ha : 0 ≤ a) (hp : 0 < p) (hb : 0 ≤ b) :
    ∫⁻ t in Ioc 0 b, ramp a p t = ofReal ((a * b) ^ p / p) := by
  rw [Real.mul_rpow ha hb, mul_div_assoc, ENNReal.ofReal_mul (Real.rpow_nonneg ha p),
      ← lintegral_pow hp hb, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  rw [ramp, ENNReal.ofReal_rpow_of_nonneg (mul_nonneg ha ht.1.le) hp.le,
      ← ENNReal.ofReal_div_of_pos ht.1, ← ENNReal.ofReal_mul (Real.rpow_nonneg ha p),
      Real.mul_rpow ha ht.1.le, Real.rpow_sub_one ht.1.ne', mul_div_assoc]

lemma band (ha : 0 ≤ a) (hp : 0 < p) (hl : 0 < l) (hb : l ≤ b) :
    ∫⁻ t in Ioc l b, flat a p t = ofReal (a ^ p * Real.log (b / l)) := by
  have hz (x : ℝ) (hx : x ∈ uIcc l b) : x ≠ 0 :=
    let h : x ∈ Icc l b := uIcc_of_le hb ▸ hx
    (hl.trans_le h.1).ne'
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg ha p),
      ← integral_inv (fun h => hz 0 h rfl), intervalIntegral.integral_of_le hb,
      ofReal_integral_eq_lintegral_ofReal
        (intervalIntegral.intervalIntegrable_inv hz continuousOn_id).1,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  · refine setLIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    rw [flat, ENNReal.ofReal_rpow_of_nonneg ha hp.le,
        ENNReal.ofReal_inv_of_pos (hl.trans ht.1), div_eq_mul_inv]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact inv_nonneg.mpr (hl.trans hx.1).le

end

def integrand (u : R3 → R3) (A : Set R3) (q t : ℝ) : ℝ≥0∞ :=
  cube u A t ^ (q / 3) / ofReal t

variable {u : R3 → R3} {A : Set R3} {B : ℝ}

lemma mass_eq (u : R3 → R3) (A : Set R3) (q : ℝ) :
    mass u A q = ∫⁻ t in Ioi 0, integrand u A q t := by
  refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
  rw [integrand, cube, ENNReal.ofReal_pow ht.le, ← level_cube,
      ← ENNReal.rpow_natCast_mul]
  norm_num
  rw [show 3 * (q / 3) = q by ring]

lemma truncate {q b : ℝ} (hq : 0 < q) (hb : 0 ≤ b)
    (h : ∀ᵐ x ∂volume, x ∈ A → ‖u x‖ ≤ b) :
    mass u A q = ∫⁻ t in Ioc 0 b, integrand u A q t := by
  have hz (t : ℝ) (ht : b < t) : integrand u A q t = 0 := by
    have h0 : volume {x | x ∈ A ∧ t < ‖u x‖} = 0 := by
      apply le_zero_iff.mp
      rw [← measure_empty (μ := (volume : Measure R3))]
      exact measure_mono_ae (h.mono fun _ hx h' => (h'.2.not_ge ((hx h'.1).trans ht.le)).elim)
    rw [integrand, cube, h0, mul_zero, ENNReal.zero_rpow_of_pos (by positivity), ENNReal.zero_div]
  rw [mass_eq, Lorentz.split _ hb, setLIntegral_congr_fun measurableSet_Ioi hz,
      lintegral_zero, add_zero]

/-- An integral on a band where the cube is uniformly bounded below. -/
lemma lower {a l b q : ℝ} (ha : 0 ≤ a) (hq : 0 < q) (hl : 0 < l) (hb : l ≤ b)
    (h : ∀ t ∈ Ioc l b, ofReal a ≤ cube u A t) :
    ofReal (a ^ (q / 3) * Real.log (b / l)) ≤ mass u A q := by
  rw [← band ha (by positivity) hl hb, mass_eq]
  calc
    _ ≤ ∫⁻ t in Ioc l b, integrand u A q t := by
      refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
      unfold flat integrand
      gcongr; exact h t ht
    _ ≤ _ := lintegral_mono_set (fun _ hx => hl.trans hx.1)

/-- If bounded speed, cube bounded, and cube cheap at low levels. -/
lemma upper {q m b R : ℝ} (hq : 0 < q) (hm : 0 ≤ m) (hR : 0 < R) (hb : 1 / R ≤ b)
    (speed : ∀ᵐ x ∂volume, x ∈ A → ‖u x‖ ≤ b)
    (weak : ∀ t : ℝ, 0 < t → cube u A t ≤ ofReal m)
    (small : ∀ t : ℝ, 0 < t → cube u A t ≤ ofReal (m * R * t)) :
    mass u A q ≤ ofReal (m ^ (q / 3) * (3 / q + Real.log (b * R))) := by
  have hp : 0 < q / 3 := by positivity
  have hl : 0 < 1 / R := by positivity
  have hL := Real.log_nonneg ((div_le_iff₀ hR).mp hb)
  rw [truncate hq (hl.le.trans hb) speed, ← Ioc_union_Ioc_eq_Ioc hl.le hb,
      lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl),
      mul_add, ENNReal.ofReal_add (by positivity) (by positivity)]
  apply add_le_add
  · calc
      _ ≤ ∫⁻ t in Ioc 0 (1 / R), ramp (m * R) (q / 3) t := by
        refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
        unfold integrand ramp
        gcongr; exact small t ht.1
      _ = _ := by
        rw [below (by positivity) hp hl.le, show m * R * (1 / R) = m by field_simp,
            div_eq_mul_inv _ (q / 3), inv_div]
  · rw [show b * R = b / (1 / R) by field_simp, ← band hm hp hl hb]
    refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
    unfold integrand flat
    gcongr; exact weak t (hl.trans ht.1)

/-! ## Passage to uniform limits (ancient snapshots)

Continuity of the level integral for uniform convergence on bounded balls,
and scale invariance. As in §23 (after low and high frequency arguments,
which are not needed here).
-/

def tails (u : R3 → R3) (A : Set R3) (t : ℝ) : ℝ≥0∞ :=
  volume {x | x ∈ A ∧ t < ‖u x‖}

lemma tails_anti (u : R3 → R3) (A : Set R3) : Antitone (tails u A) :=
  fun _ _ h => measure_mono fun _ hx => ⟨hx.1, lt_of_le_of_lt h hx.2⟩

lemma integrand_meas (u : R3 → R3) (A : Set R3) (q : ℝ) : Measurable (integrand u A q) := by
  change Measurable (fun t => (ofReal (t ^ 3) * tails u A t) ^ _ / _)
  have hm := (tails_anti u A).measurable
  fun_prop

section

variable {w : ℕ → R3 → R3}

lemma tails_le {v : R3 → R3} {a b : ℝ} (h : ∀ x, dist (v x) (u x) < b - a) :
    tails u A b ≤ tails v A a := by
  apply measure_mono
  intro x hx
  refine ⟨hx.1, ?_⟩
  linarith [hx.2, h x, dist_eq_norm_sub (v x) (u x), norm_le_norm_add_norm_sub (v x) (u x)]

lemma integrand_tendsto (hw : TendstoUniformly w u atTop) {t : ℝ} (ht : 0 < t)
    (hc : ContinuousAt (tails u A) t) (q : ℝ) :
    Tendsto (fun n => integrand (w n) A q t) atTop (𝓝 (integrand u A q t)) := by
  have hl : Tendsto (fun n => tails (w n) A t) atTop (𝓝 (tails u A t)) := by
    rw [Metric.tendstoUniformly_iff] at hw
    refine tendsto_order.mpr ⟨fun a ha => ?_, fun b hb => ?_⟩
    · obtain ⟨r, hr, htr⟩ := (((tendsto_order.mp hc).1 a ha).filter_mono
          (nhdsWithin_le_nhds (s := Ioi t)) |>.and self_mem_nhdsWithin).exists
      filter_upwards [hw (r - t) (sub_pos.mpr htr)] with n hn
      exact hr.trans_le (tails_le fun x => (dist_comm ..).trans_lt (hn x))
    · obtain ⟨r, hr, hrt⟩ := (((tendsto_order.mp hc).2 b hb).filter_mono
          (nhdsWithin_le_nhds (s := Iio t)) |>.and self_mem_nhdsWithin).exists
      filter_upwards [hw (t - r) (sub_pos.mpr hrt)] with n hn
      exact (tails_le hn).trans_lt hr
  have hcube : Tendsto (fun n => cube (w n) A t) atTop (𝓝 (cube u A t)) :=
    ENNReal.Tendsto.mul tendsto_const_nhds (.inl (by positivity)) hl (.inr ENNReal.ofReal_ne_top)
  exact ENNReal.Tendsto.div (hcube.ennrpow_const _)
    (.inr (by positivity)) tendsto_const_nhds (.inl ENNReal.ofReal_ne_top)

/-- Uniform convergence gives convergence of Lorentz mass on bounded sets. -/
public lemma mass_tendsto (hw : TendstoUniformly w u atTop) (hu : Continuous u)
    (hA : Bornology.IsBounded A) {q : ℝ} (hq : 0 < q) :
    Tendsto (fun n => mass (w n) A q) atTop (𝓝 (mass u A q)) := by
  obtain ⟨c, hc⟩ := hA.isCompact_closure.exists_bound_of_continuousOn hu.continuousOn
  let b := |c| + 1
  have hb : 0 ≤ b := by unfold b; positivity
  have hbu (x) (hx : x ∈ A) : ‖u x‖ ≤ |c| :=
    (hc x (subset_closure hx)).trans (le_abs_self c)
  have hlim : Tendsto (fun n => ∫⁻ t in Ioc 0 b, integrand (w n) A q t)
      atTop (𝓝 (∫⁻ t in Ioc 0 b, integrand u A q t)) := by
    -- DCT on (0,b]: volume(A) bounds the tails.
    have hp : 0 < q / 3 := by positivity
    apply tendsto_lintegral_of_dominated_convergence (ramp (b ^ 2 * volume.real A) (q / 3))
      (fun n => integrand_meas _ _ _)
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht0 := ht.1
      unfold integrand ramp
      gcongr
      rw [show b ^ 2 * volume.real A * t = b ^ 2 * t * volume.real A by ring,
          ENNReal.ofReal_mul (by positivity), ofReal_measureReal hA.measure_lt_top.ne, cube,
          pow_succ t 2]
      exact mul_le_mul' (by gcongr; exact ht.2) (measure_mono fun _ h => h.1)
    · rw [below (by positivity) hp hb]
      exact ENNReal.ofReal_ne_top
    · have : ∀ᵐ t ∂volume.restrict (Ioc 0 b), ContinuousAt (tails u A) t :=
        (tails_anti u A).countable_not_continuousAt.measure_zero _
      filter_upwards [ae_restrict_mem measurableSet_Ioc, this] with t ht
      exact fun hc' => integrand_tendsto hw ht.1 hc' q
  have hi : ∀ᵐ x ∂volume, x ∈ A → ‖u x‖ ≤ b :=
    Eventually.of_forall fun x hx => (hbu x hx).trans (le_add_of_nonneg_right zero_le_one)
  rw [truncate hq hb hi]
  apply hlim.congr'
  filter_upwards [Metric.tendstoUniformly_iff.mp hw 1 zero_lt_one] with n hn
  refine (truncate hq hb (Eventually.of_forall fun x hx => ?_)).symm
  calc ‖w n x‖
      ≤ ‖u x‖ + ‖u x - w n x‖ := norm_le_norm_add_norm_sub _ _
    _ ≤ _ := add_le_add (hbu x hx) ((dist_eq_norm_sub ..).symm.trans_le (hn x).le)

end

lemma lintegral_scale {r : ℝ} (hr : 0 < r) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ t in Ioi 0, f t = ∫⁻ t in Ioi 0, ofReal r * f (r * t) := by
  have hm : Measurable (r * ·) := by fun_prop
  have hs : (r * ·) ⁻¹' Ioi 0 = Ioi 0 := by ext; exact mul_pos_iff_of_pos_left hr
  have h : Measure.map (r * ·) (volume.restrict (Ioi 0)) =
      ofReal r⁻¹ • volume.restrict (Ioi 0) := by
    simpa [hs, Real.map_volume_mul_left hr.ne', abs_of_pos hr, Measure.restrict_smul] using
      (Measure.restrict_map (μ := volume) hm (measurableSet_Ioi (a := 0))).symm
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_map hf hm, h,
      lintegral_smul_measure, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul hr.le,
      mul_inv_cancel₀ hr.ne', ENNReal.ofReal_one, one_mul]

/-- Scaling of Lorentz mass. -/
public lemma mass_zoom {r : ℝ} (hr : 0 < r) (u : R3 → R3) (z : R3) (R q : ℝ) :
    mass (fun x => r • u (z + r • x)) (Metric.ball 0 R) q =
      mass u (Metric.ball z (r * R)) q := by
  rw [mass_eq, lintegral_scale hr (integrand_meas ..), mass_eq]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
  have h : cube (fun x => r • u (z + r • x)) (Metric.ball 0 R) (r * t) =
      cube u (Metric.ball z (r * R)) t := by
    have hs : {x | x ∈ Metric.ball 0 R ∧ r * t < ‖r • u (z + r • x)‖} =
        (r • ·) ⁻¹' ((z + ·) ⁻¹' {x | x ∈ Metric.ball z (r * R) ∧ t < ‖u x‖}) := by
      ext
      simp [Metric.mem_ball, dist_eq_norm_sub, norm_smul, abs_of_pos hr, hr]
    rw [cube, hs, Measure.addHaar_preimage_smul _ hr.ne', measure_preimage_add,
        abs_of_pos (by positivity), show Module.finrank ℝ R3 = 3 by simp [R3, V],
        ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        show (r * t) ^ 3 * (r ^ 3)⁻¹ = t ^ 3 by field_simp, cube]
  rw [integrand, h, integrand, div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos (mul_pos hr ht),
      mul_left_comm, ← ENNReal.ofReal_mul hr.le, show r * (r * t)⁻¹ = t⁻¹ by field_simp,
      ENNReal.ofReal_inv_of_pos ht, div_eq_mul_inv _ (ofReal t)]

/-- Log growth excludes L³. -/
public lemma not_mem (C : Bounds) {r : ℝ} (hr : 0 < r)
    (h : ∀ R, C.K * r ≤ R → C.logGrowth u (Metric.ball 0 R) r R) :
    ¬ MemLp u 3 volume := by
  intro hm
  have hfin : ∫⁻ x, ‖u x‖ₑ ^ 3 < ⊤ := by
    simpa using (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)
      hm.aestronglyMeasurable).mp hm.eLpNorm_lt_top
  have hl : Tendsto (fun R => ofReal (C.lo 3 * Real.log (R / r))) atTop (𝓝 ⊤) := by
    apply ENNReal.tendsto_ofReal_atTop.comp
    exact (Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const hr)).const_mul_atTop
      (C.lo_pos 3 (by norm_num))
  obtain ⟨R, hlR, hK⟩ := ((hl.eventually (lt_mem_nhds hfin)).and
    (eventually_ge_atTop (C.K * r))).exists
  apply hlR.not_ge
  calc _ ≤ mass u (Metric.ball 0 R) 3 := (h R hK 3 (by norm_num)).1
       _ ≤ ∫⁻ x in Metric.ball 0 R, ‖u x‖ₑ ^ 3 := by
          rw [mass_three hm.aestronglyMeasurable measurableSet_ball]
          exact le_mul_of_one_le_left bot_le (by norm_num)
       _ ≤ _ := setLIntegral_le_lintegral _ _

/-! ## Slice profiles and their level behavior

At radius R above core scale, `Bubble` gives a level-size lower bound
on the annulus εR to R, at level ε/(3R). Take R ranging over a long
log-scale interval.
-/

variable {ε r₀ : ℝ} {z : R3}

def Bubble (u : R3 → R3) (z : R3) (ε R : ℝ) : Prop :=
  ∃ y, dist y z ∈ Icc (2 * ε * R) (R / 2) ∧
    ∀ᵐ x ∂volume, x ∈ Metric.ball y (ε * R) → ε / R ≤ ‖u x‖

/-- A velocity slice with core radius r₀ (zero on the terminal trace). -/
structure Profile (B ε : ℝ) (u : R3 → R3) (z : R3) (r₀ : ℝ) : Prop where
  big : 1 ≤ B
  pos : 0 < ε
  weak : WeakThree u B
  meas : AEStronglyMeasurable u volume
  edge : ∀ᵐ x ∂volume, ∀ r ∈ Ioc (0 : ℝ) 1, r ≤ max r₀ (dist x z) → ‖u x‖ ≤ B / r
  peak : ∀ R ∈ Ioc (0 : ℝ) 1, r₀ ≤ ε * R → Bubble u z ε R

namespace Profile

variable (p : Profile B ε u z r₀)

def M (B : ℝ) : ℝ := V₀ + 2 * B ^ 3

lemma max_cost (hB : 1 ≤ B) : B ^ 3 ≤ M B := by
  have := pow_nonneg (show 0 ≤ B by linarith) 3
  unfold M
  linarith [V₀_pos]

include p

lemma local_cost {R : ℝ} (hR : 0 < R) (hA : A ⊆ Metric.ball z R) :
    cost u A ≤ ofReal (M B * R) := by
  have hB := p.big
  have hv := V₀_pos
  apply (lintegral_mono_set hA).trans
  apply (p.weak.energy p.meas (Metric.ball z R) (inv_pos.mpr hR)).trans
  rw [vol z hR, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), M]
  rw [div_inv_eq_mul, add_mul, show R⁻¹ ^ 2 * (R ^ 3 * V₀) = V₀ * R by field_simp]

lemma weak_bound (A : Set R3) (t : ℝ) (ht : 0 < t) : cube u A t ≤ ofReal (M B) := by
  have h : volume {x | x ∈ A ∧ t < ‖u x‖} ≤ ofReal ((B / t) ^ 3) :=
    (measure_mono (fun _ h => h.2)).trans (p.weak.tail t ht)
  apply (mul_le_mul_right h (ofReal (t ^ 3))).trans
  rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow, mul_div_cancel₀ B ht.ne']
  exact ENNReal.ofReal_le_ofReal (max_cost p.big)

end Profile

/-- Uniform lower bound for a level-size cube from a bubble; stable under
uniform perturbation, which lets us estimate L² distances from below too. -/
def d (ε : ℝ) : ℝ := (ε ^ 2 / 3) ^ 3 * V₀

lemma d_pos (hε : 0 < ε) : 0 < d ε := by
  unfold d
  have := V₀_pos
  positivity

lemma Bubble.lower {R : ℝ} (b : Bubble u z ε R) (hε : 0 < ε) (hR : 0 < R)
    (hA : annulus z (ε * R) R ⊆ A) {v : R3 → R3}
    (close : ∀ᵐ x ∂volume, ‖u x‖ ≤ ‖v x‖ + ε / R / 2) :
    ofReal (d ε) ≤ cube v A (ε / R / 3) := by
  obtain ⟨y, ⟨hy, hy'⟩, hlo⟩ := b
  let t := ε / R / 3
  have h : volume (Metric.ball y (ε * R)) ≤ volume {x | x ∈ A ∧ t < ‖v x‖} := by
    apply measure_mono_ae
    filter_upwards [close, hlo] with x hx hx' inball
    refine ⟨hA ⟨?_, ?_⟩, ?_⟩
    · change dist x y < _ at inball
      linarith [dist_triangle_left y z x]
    · change dist x y < _ at inball
      linarith [dist_triangle x y z]
    · dsimp [t]
      linarith [hx' inball, div_pos hε hR]
  rw [vol y (by positivity)] at h
  change _ ≤ ofReal (t ^ 3) * _
  apply le_trans _ (mul_le_mul_right h (ofReal (t ^ 3)))
  rw [← ENNReal.ofReal_mul (by dsimp [t]; positivity), ← mul_assoc, ← mul_pow,
      show t * (ε * R) = ε ^ 2 / 3 by dsimp [t]; field_simp, d]

def κ (ε : ℝ) := d ε * (3 / ε)

lemma κ_pos (hε : 0 < ε) : 0 < κ ε := mul_pos (d_pos hε) (by positivity)

lemma Bubble.cost_lower {R : ℝ} (b : Bubble u z ε R) (hε : 0 < ε) (hR : 0 < R)
    (hA : annulus z (ε * R) R ⊆ A) (hm : MeasurableSet A)
    {v : R3 → R3} (hv : AEStronglyMeasurable v volume)
    (close : ∀ᵐ x ∂volume, ‖u x‖ ≤ ‖v x‖ + ε / R / 2) :
    ofReal (κ ε * R) ≤ cost v A := by
  unfold κ
  have ht : 0 < ε / R / 3 := by positivity
  have hd := d_pos hε
  apply (ENNReal.mul_le_mul_iff_left (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top).mp
  rw [← ENNReal.ofReal_mul (by positivity),
      show d ε * (3 / ε) * R * (ε / R / 3) = d ε by field_simp]
  exact (b.lower hε hR hA close).trans (charge hv hm ht)

namespace Profile

lemma lower_band (p : Profile B ε u z r₀) {ρ R : ℝ} (hρ : 0 < ρ) (hR : R ∈ Ioc (0 : ℝ) 1)
    (hcore : r₀ ≤ ρ) (hA : annulus z ρ R ⊆ A) :
    ∀ t ∈ Ioc (ε / R / 3) (ε ^ 2 / ρ / 3), ofReal (d ε) ≤ cube u A t := by
  rintro t ⟨ht, ht'⟩
  obtain ⟨hR0, hR1⟩ := hR
  have hε := p.pos
  have ht0 : 0 < t := lt_trans (by positivity) ht
  let r := ε / t / 3
  have hr : 0 < r := by dsimp [r]; positivity
  have hrR : r ≤ R := by
    dsimp [r]
    field_simp at ht ⊢
    linarith
  have hscale : ρ ≤ ε * r := by
    dsimp [r]
    field_simp at ht' ⊢
    linarith
  have b := p.peak r ⟨hr, hrR.trans hR1⟩ (hcore.trans hscale)
  have hsize : annulus z (ε * r) r ⊆ A :=
    fun _ hx => hA ⟨hscale.trans_lt hx.1, hx.2.trans_le hrR⟩
  rw [show t = ε / r / 3 by dsimp [r]; field_simp]
  exact b.lower hε hr hsize (Eventually.of_forall fun _ => le_add_of_nonneg_right (by positivity))

/-- Constants for the log estimate. Threshold chosen so the upper and lower
level-band lengths are at most twice / at least half the target log. -/
def bounds (hB : 1 ≤ B) (hε : 0 < ε) : Bounds where
  K := max B (max (Real.exp 1) ((1 / ε) ^ 2))
  lo q := d ε ^ (q / 3) / 2
  hi q := M B ^ (q / 3) * 5
  gt_one := (Real.one_lt_exp_iff.mpr (by norm_num)).trans_le
    ((le_max_left _ _).trans (le_max_right _ _))
  lo_pos _ _ := div_pos (Real.rpow_pos_of_pos (d_pos hε) _) zero_lt_two
  hi_pos _ _ := by
    have hM : 0 < M B := (lt_of_lt_of_le (by positivity) (max_cost hB))
    positivity

lemma lengths (hB : 1 ≤ B) (hε : 0 < ε) (X : ℝ) (hX : (bounds hB hε).K ≤ X) :
    1 ≤ Real.log X ∧
    1 ≤ B * X ∧ Real.log (B * X) ≤ 2 * Real.log X ∧
    1 ≤ ε * X ∧ Real.log X ≤ 2 * Real.log (ε * X) := by
  change max B (max (Real.exp 1) ((1 / ε) ^ 2)) ≤ X at hX
  rw [max_le_iff, max_le_iff] at hX
  obtain ⟨h1, h2, h3⟩ := hX
  have hX1 := hB.trans h1
  have hl : 1 ≤ Real.log X := by
    simpa using Real.log_le_log (Real.exp_pos _) h2
  refine ⟨hl, one_le_mul_of_one_le_of_one_le hB hX1, ?_, ?_⟩
  · rw [Real.log_mul (by positivity) (by positivity), two_mul]
    exact add_le_add_left (Real.log_le_log (by positivity) h1) _
  have he := Real.log_le_log (by positivity) h3
  rw [Real.log_pow, one_div, Real.log_inv] at he
  norm_num at he
  rw [← Real.log_nonneg_iff (by positivity : 0 < ε * X),
      Real.log_mul (by positivity) (by positivity)]
  constructor <;> linarith

lemma logs (p : Profile B ε u z r₀) {ρ R : ℝ} (hρ : 0 < ρ)
    (hthreshold : (bounds p.big p.pos).K * ρ ≤ R) (hR : R ≤ 1)
    (hcore : r₀ ≤ ρ) (hann : annulus z ρ R ⊆ A)
    (hm : MeasurableSet A) (hedge : ∀ x ∈ A, ρ ≤ max r₀ (dist x z))
    (hcost : cost u A ≤ ofReal (M B * R)) :
    (bounds p.big p.pos).logGrowth u A ρ R := by
  have hB := p.big
  have hε := p.pos
  have hM : 0 < M B := lt_of_lt_of_le (by positivity) (max_cost hB)
  have hρR : ρ ≤ R := (le_mul_of_one_le_left hρ.le (bounds p.big p.pos).gt_one.le).trans hthreshold
  have hR0 := hρ.trans_le hρR
  obtain ⟨hL, hB1, hB2, hε1, hε2⟩ := lengths hB hε _ ((le_div_iff₀ hρ).mpr hthreshold)
  intro q hq
  constructor
  · have hb : ε / R / 3 ≤ ε ^ 2 / ρ / 3 := by
      field_simp at hε1 ⊢
      linarith
    have hd := d_pos hε
    apply le_trans _ (TerminalTrace.lower hd.le (by positivity) (by positivity) hb
      (p.lower_band hρ ⟨hR0, hR⟩ hcore hann))
    apply ENNReal.ofReal_le_ofReal
    change d ε ^ (q / 3) / 2 * _ ≤ _
    rw [show (ε ^ 2 / ρ / 3) / (ε / R / 3) = ε * (R / ρ) by field_simp,
        div_mul_eq_mul_div, mul_div_assoc]
    gcongr; linarith
  · have hb : 1 / R ≤ B / ρ := by
      field_simp at hB1 ⊢
      linarith
    have small (t : ℝ) (ht : 0 < t) : cube u A t ≤ ofReal (M B * R * t) := by
      rw [ENNReal.ofReal_mul (by positivity)]
      exact (charge p.meas hm ht).trans (mul_le_mul_left hcost _)
    have high : ∀ᵐ x ∂volume, x ∈ A → ‖u x‖ ≤ B / ρ :=
      p.edge.mono fun x hx hx' => hx ρ ⟨hρ, hρR.trans hR⟩ (hedge x hx')
    apply (upper (by positivity) hM.le hR0 hb high (p.weak_bound A) small).trans
    apply ENNReal.ofReal_le_ofReal
    change _ ≤ M B ^ (q / 3) * 5 * _
    rw [show B / ρ * R = B * (R / ρ) by field_simp, mul_assoc]
    have : 3 / q ≤ 3 := div_le_self (by norm_num) hq
    gcongr; linarith

end Profile

/-! ## Before the terminal time -/

lemma slices (ν B : ℝ) (hν : 0 < ν) (hB : 0 < B) :
    ∃ C ε : ℝ, 1 ≤ C ∧ B ≤ C ∧ 0 < ε ∧ ∀ s : Sample ν B, ∀ t ∈ Ico 0 s.T,
      Profile C ε (s.vel t) s.z (√(s.T - t)) := by
  obtain ⟨W, _, hw⟩ := Sample.weak ν B hν hB
  obtain ⟨ε, hε, hpeak⟩ := Peak.bubbles ν B hν hB
  let C := max 1 (max W (2 * B))
  have h1 : 1 ≤ C := le_max_left ..
  have hC : 2 * B ≤ C := (le_max_right ..).trans (le_max_right ..)
  refine ⟨C, ε, h1, by linarith, hε, fun s t ht => ?_⟩
  refine ⟨h1, hε, (hw s t ht).mono ((le_max_left ..).trans (le_max_right ..)),
    (Lp.aestronglyMeasurable _).congr (Sample.ae s t), ?_, ?_⟩
  · refine Eventually.of_forall fun x r hr hrx => ?_
    rcases hr with ⟨hr0, hr1⟩
    calc
      _ ≤ _ := Sample.speed hν s ht x
      _ ≤ B * (1 + 1 / r) := by
        gcongr
        rw [dist_eq_norm_sub] at hrx
        exact hrx.trans (max_le (le_add_of_nonneg_right (norm_nonneg _))
          (le_add_of_nonneg_left (Real.sqrt_nonneg _)))
      _ ≤ (2 * B) / r := by field_simp; linarith
      _ ≤ _ := by gcongr
  · intro R hR h
    obtain ⟨y, hy, hy'⟩ := hpeak s t ht R hR h
    exact ⟨y, hy, Eventually.of_forall hy'⟩

public theorem critical : LogResult := by
  intro ν B hν hB
  obtain ⟨C, ε, hC, hBC, hε, hs⟩ := slices ν B hν hB
  let L := Profile.bounds hC hε
  refine ⟨L, fun s t ht => ?_⟩
  have p := hs s t ht
  have hr : 0 < √(s.T - t) := Real.sqrt_pos.mpr (sub_pos.mpr ht.2)
  refine ⟨p.weak.mono (le_max_left ..), ?_, ?_⟩
  · intro R hk hR
    have hR0 := lt_of_lt_of_le (mul_pos (zero_lt_one.trans L.gt_one) hr) hk
    exact p.logs hr hk hR le_rfl (fun _ hx => hx.2) measurableSet_ball
      (fun _ _ => le_max_left ..) (p.local_cost hR0 fun _ hx => hx)
  · intro hk
    apply p.logs hr hk le_rfl le_rfl (subset_univ _) MeasurableSet.univ (fun _ _ => le_max_left ..)
    rw [full_cost _ _ (Sample.ae s t), mul_one]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ C ^ 2 := by gcongr; exact (Sample.energy hν s ht).trans hBC
      _ ≤ C ^ 3 := by gcongr; norm_num
      _ ≤ _ := Profile.max_cost hC

/-! ## At the terminal time

Transfer slice properties by L² convergence. Then log estimate exactly as
above; energy estimates and convergence lower bound as in `th:trace` except
we use individual bubbles directly.
-/

section

variable {w : ℕ → R3 → R3}

lemma Bubble.limit {R : ℝ} (b : ∀ᶠ n in atTop, Bubble (w n) z ε R)
    (hl : ∀ᵐ x ∂volume, Tendsto (fun n => w n x) atTop (𝓝 (u x))) :
    Bubble u z ε R := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp b
  choose y hy hy' using fun n => hN (n + N) (by omega)
  obtain ⟨a, _, φ, hm, hφ⟩ := (isCompact_closedBall z (R / 2)).tendsto_subseq
    (x := y) (fun n => (hy n).2)
  refine ⟨a, isClosed_Icc.mem_of_tendsto (hφ.dist tendsto_const_nhds)
    (Eventually.of_forall fun n => hy (φ n)), ?_⟩
  filter_upwards [ae_all_iff.mpr hy', hl] with x hx hx' hxmem
  apply ge_of_tendsto (hx'.norm.comp ((tendsto_add_atTop_nat N).comp hm.tendsto_atTop))
  filter_upwards [(tendsto_const_nhds.dist hφ).eventually
    (gt_mem_nhds (show dist x a < _ from hxmem))] with n hn
  exact hx (φ n) hn

lemma Profile.limit {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (hw : ∀ᶠ n in atTop, Profile B ε (w n) z (r n))
    (hl : ∀ᵐ x ∂volume, Tendsto (fun n => w n x) atTop (𝓝 (u x)))
    (hm : AEStronglyMeasurable u volume) :
    Profile B ε u z 0 := by
  obtain ⟨_, h⟩ := hw.exists
  refine ⟨h.big, h.pos, WeakThree.ae_limit (hw.mono fun _ hi => hi.weak) hl,
    hm, ?_, fun R hR _ => Bubble.limit ?_ hl⟩
  · obtain ⟨N, hN⟩ := eventually_atTop.mp hw
    filter_upwards [ae_all_iff.mpr (fun n => (hN (n + N) (by omega)).edge), hl]
      with x hx hx' r hr0 hrx
    apply le_of_tendsto (hx'.norm.comp (tendsto_add_atTop_nat N))
    rw [max_eq_right dist_nonneg] at hrx
    exact Eventually.of_forall fun n => hx n r hr0 (hrx.trans (le_max_right ..))
  · filter_upwards [hw, hr.eventually (gt_mem_nhds (mul_pos h.pos hR.1))] with n hn hn'
    exact hn.peak R hR hn'.le

end

variable {ν : ℝ}

lemma terminal_profile (s : Sample ν B) {C : ℝ}
    (hs : ∀ t ∈ Ico 0 s.T, Profile C ε (s.vel t) s.z (√(s.T - t)))
    {v : Leb 2 R3} (hv : Tendsto s.l2 (𝓝[<] s.T) (𝓝 v)) :
    Profile C ε v s.z 0 := by
  obtain ⟨t, ht, ht'⟩ := ((tendstoInMeasure_of_tendsto_Lp hv).congr
    (Sample.ae s) .rfl).exists_seq_tendsto_ae'
  have hrad : Tendsto (fun n => √(s.T - t n)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := s.T)).sub (tendsto_nhds_of_tendsto_nhdsWithin ht) |>.sqrt
  exact Profile.limit hrad ((ht.eventually (Ico_mem_nhdsLT s.env.time_pos)).mono fun _ => hs _)
    ht' (Lp.aestronglyMeasurable v)

lemma terminal_energy {v : Leb 2 R3} (p : Profile B ε v z 0)
    {R : ℝ} (hR : R ∈ Ioc (0 : ℝ) 1) :
    (∫ x in Metric.ball z R, ‖v x‖ ^ 2) ∈ Icc (κ ε * R) (Profile.M B * R) := by
  have hlow := (p.peak R hR (mul_pos p.pos hR.1).le).cost_lower p.pos hR.1
    (A := Metric.ball z R) (fun _ hx => hx.2) measurableSet_ball p.meas
    (Eventually.of_forall fun _ =>
      le_add_of_nonneg_right (half_pos (div_pos p.pos hR.1)).le)
  have hhigh := p.local_cost hR.1 (A := Metric.ball z R) (fun _ hx => hx)
  have heq : ofReal (∫ x in Metric.ball z R, ‖v x‖ ^ 2) = cost v (Metric.ball z R) := by
    have hi : Integrable (fun x => ‖v x‖ ^ 2) volume :=
      MemLp.integrable_norm_pow (by simpa using Lp.memLp v) (by decide)
    rw [ofReal_integral_eq_lintegral_ofReal hi.integrableOn
      (Eventually.of_forall fun _ => sq_nonneg _)]
    exact lintegral_congr fun x => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hM := Profile.max_cost p.big
  have := p.big
  constructor
  · apply (ENNReal.ofReal_le_ofReal_iff (integral_nonneg (fun _ => sq_nonneg _))).mp
    exact heq.symm ▸ hlow
  · apply (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (le_trans (by positivity) hM) hR.1.le)).mp
    exact heq.symm ▸ hhigh

-- Bubble at radius α√h versus speed bound B²/√h.
lemma terminal_gap {w v : Leb 2 R3} {h α : ℝ} (hh : h ∈ Ioc (0 : ℝ) B)
    (p : Profile B ε u z (√h)) (hw : w =ᵐ[volume] u)
    (q : Profile B ε v z 0)
    (hα : 0 < α) (hα1 : α ≤ 1 / B) (hα2 : α ≤ ε / (2 * B ^ 2)) :
    √(κ ε * α) * h ^ (1 / 4 : ℝ) ≤ ‖w - v‖ := by
  have := p.big
  have hB : 0 < B := zero_lt_one.trans_le p.big
  have hs0 := Real.sqrt_pos.mpr hh.1
  have hs1 : √h ≤ B := Real.sqrt_le_iff.mpr ⟨hB.le, hh.2.trans (le_self_pow₀ p.big (by decide))⟩
  have hR : α * √h ∈ Ioc (0 : ℝ) 1 :=
    ⟨by positivity, le_trans (mul_le_mul_of_nonneg_left hs1 hα.le) ((le_div_iff₀ hB).mp hα1)⟩
  have hb := q.peak _ hR (mul_pos p.pos hR.1).le
  have hlow : ofReal (κ ε * (α * √h)) ≤ cost (w - v : Leb 2 R3) univ := by
    apply hb.cost_lower p.pos hR.1 (subset_univ _) MeasurableSet.univ
      (Lp.aestronglyMeasurable _)
    filter_upwards [p.edge, hw, Lp.coeFn_sub w v] with x hx hw' hsub
    rw [hsub, Pi.sub_apply]
    apply (norm_le_norm_sub_add _ (w x)).trans
    rw [norm_sub_rev]
    gcongr
    rw [hw']
    apply (hx (√h / B) ⟨by positivity, (div_le_one hB).mpr hs1⟩
      ((div_le_self hs0.le p.big).trans (le_max_left ..))).trans
    field_simp at hα2 ⊢
    linarith
  rw [full_cost _ _ .rfl, ENNReal.ofReal_le_ofReal_iff (sq_nonneg _), ← mul_assoc] at hlow
  have hroot : h ^ (1 / 4 : ℝ) = Real.sqrt (√h) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hh.1.le]
    norm_num
  rw [hroot, ← Real.sqrt_mul (mul_pos (κ_pos p.pos) hα).le]
  exact Real.sqrt_le_iff.mpr ⟨norm_nonneg _, hlow⟩

public theorem terminalTrace : TraceResult := by
  intro ν B hν hB
  obtain ⟨C, ε, hC, hb, hε, hs⟩ := slices ν B hν hB
  obtain ⟨F, hF, hf⟩ := Trace.upperTrace ν B hν hB
  let α := min (1 / C) (ε / (2 * C ^ 2))
  have hα : 0 < α := by unfold α; positivity
  have := κ_pos hε
  refine ⟨min (κ ε) (√(κ ε * α)), by positivity,
    max (Profile.M C) F, by positivity,
    Profile.bounds hC hε, fun s => ?_⟩
  obtain ⟨v, hv, hlim, hgap⟩ := hf s
  have q := terminal_profile s (hs s) hlim
  refine ⟨v, hv, fun t ht => ?_, fun R hR => ?_, fun r R hr hrR hR => ?_⟩
  · have hh : 0 < s.T - t := sub_pos.mpr ht.2
    have hhC := ((sub_le_self s.T ht.1).trans s.env.upper).trans hb
    constructor
    · apply le_trans _ (terminal_gap ⟨hh, hhC⟩
        (hs s t ht) (Sample.ae s t) q hα (min_le_left ..) (min_le_right ..))
      gcongr; exact min_le_right ..
    · apply (hgap t ht).trans
      gcongr; exact le_max_right ..
  · exact Icc_subset_Icc
      (mul_le_mul_of_nonneg_right (min_le_left ..) hR.1.le)
      (mul_le_mul_of_nonneg_right (le_max_left ..) hR.1.le)
      (terminal_energy q hR)
  · have hR0 : 0 < R :=
      (mul_pos (zero_lt_one.trans (Profile.bounds hC hε).gt_one) hr).trans_le hrR
    refine q.logs hr hrR hR hr.le (fun _ hx => hx) ?_
      (fun _ hx => hx.1.le.trans (le_max_right ..))
      (q.local_cost hR0 (fun _ hx => hx.2))
    exact (measurableSet_lt measurable_const (measurable_id.dist measurable_const)).inter
      measurableSet_ball

end TerminalTrace

end

end OAI.MathematicalPhysics.NavierStokes
