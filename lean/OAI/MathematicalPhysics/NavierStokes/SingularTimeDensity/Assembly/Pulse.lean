module

public import OAI.MathematicalPhysics.NavierStokes.SingularTimeDensity.Event
import OAI.MathematicalPhysics.NavierStokes.SingularTimeDensity.Band
import OAI.MathematicalPhysics.NavierStokes.LerayHopf.Scale


open OAI.Analysis.Fourier.WeightedSobolev OAI.Analysis.HeatKernel OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace SingularTimeDensity.Assembly

open Set Filter _root_.MeasureTheory LerayHopf
open scoped FastVector FastLp FastSob Topology ContDiff

/-!
## Space-time bookkeeping

Scales for window tests. `Fits k D r`: spatial scale r compatible with
frequency cut k, within a factor (controlled by D). Useful for low-high
payments.
-/

structure Fits (k : ℕ) (D r : ℝ) : Prop where
  pos : 0 < r
  hi : Real.sqrt r * gain k ≤ D
  lo : (Real.sqrt r * gain k)⁻¹ ≤ D

/-- After zoom at radius 2^-k the n-th time window starts at
order one, if the indices are synced. -/
lemma timing {k n : ℕ} {p : ℤ} {a : ℝ} (ha : a ∈ band p)
    (hn : (n : ℤ) ∈ Icc (2 * k + p) (2 * k + p + 1)) :
    a / ((2 ^ k)⁻¹) ^ 2 * (2 ^ n)⁻¹ ∈ Icc 0.5 2 := by
  have ne : (2 : ℝ) ≠ 0 := by norm_num
  let j : ℤ := (k : ℤ) * 2 + -(n : ℤ)
  rw [inv_pow, div_inv_eq_mul, mul_assoc,
    show ((2 : ℝ) ^ k) ^ 2 * (2 ^ n)⁻¹ = 2 ^ j by
      unfold j
      rw [zpow_add₀ ne, zpow_mul, zpow_neg, zpow_ofNat,
          zpow_natCast, zpow_natCast]]
  have hj : 0 ≤ (2 : ℝ) ^ j := by positivity
  obtain ⟨h1, h2⟩ := hn
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_right ha.1 hj)
    rw [← zpow_add₀ ne, show (0.5 : ℝ) = 2 ^ (-1 : ℤ) by norm_num]
    exact zpow_right_mono₀ (by norm_num) (by omega)
  · apply le_trans (mul_le_mul_of_nonneg_right ha.2.le hj)
    rw [← zpow_add₀ ne]
    exact (zpow_right_mono₀ (by norm_num)
      (show p + 1 + j ≤ 1 by omega)).trans_eq (zpow_one _)

theorem Fits.test_zero {p n : ℕ} {ν : ℝ} (hv : ν ∈ band p) (hle : p ≤ n) :
    ∃ r, Fits ((n - p) / 2) 1 r ∧ ν / r ^ 2 * (2 ^ n)⁻¹ ∈ Icc 0.5 2 := by
  let k := (n - p) / 2
  have eq : Real.sqrt ((2 ^ k)⁻¹) * gain k = 1 := by
    rw [Real.sqrt_inv]
    exact inv_mul_cancel₀ (gain_pos k).ne'
  refine ⟨(2 ^ k)⁻¹, ⟨by positivity, eq.le, by rw [eq, inv_one]⟩, ?_⟩
  exact timing hv ⟨by omega, by omega⟩

/-- Desired time alignment. -/
def Target (T a : ℝ) (n : ℕ) (r : ℝ) : Prop :=
  r ^ 2 * T * 2 ^ n = 1.5 * a

def adjust (T b : ℝ) := Real.sqrt (1.5 * b / T)

/-- Tune radius by an order-one factor to aim at the center. -/
theorem target {T : ℝ} (hT : 0 < T) {a : ℝ} {p : ℤ} (ha : a ∈ band p) {k n : ℕ}
    (hn : (n : ℤ) = 2 * k + p) :
    ∃ q ∈ Icc (adjust T 0.5) (adjust T 2), Target T a n (q / 2 ^ k) := by
  let b := a / ((2 ^ k)⁻¹) ^ 2 * (2 ^ n)⁻¹
  have hb : b ∈ Icc 0.5 2 := timing ha ⟨hn.ge, by omega⟩
  have pos : 0 < b := (by norm_num : (0 : ℝ) < 0.5).trans_le hb.1
  have hm : Monotone (adjust T) := by intro x y h; unfold adjust; gcongr
  refine ⟨adjust T b, ⟨hm hb.1, hm hb.2⟩, ?_⟩
  rw [Target, div_pow, adjust, Real.sq_sqrt (by positivity)]
  unfold b
  field_simp

/-- Pick compatible spatial radii across the schedule. All constants,
including the spacing needed to keep r ≤ ρ, are set *before* booking
the schedule. -/
theorem Fits.test_template {T ρ : ℝ} (hT : 0 < T) (hr : 0 < ρ) :
    ∃ D > 0, ∃ m : ℕ, ∀ M ≥ m, ∀ s : Schedule, s.Valid M →
      ∃ r, Tendsto r atTop (𝓝 (0 : ℝ)) ∧ (∀ j, Fits (s.k j) D (r j)) ∧
        (∀ j, r j ≤ ρ) ∧ (∀ j, Target T (s.a j) (s.d j) (r j)) := by
  let lo := adjust T 0.5
  let hi := adjust T 2
  have lo_pos : 0 < lo := by unfold lo adjust; positivity
  have hlim : Tendsto (fun k : ℕ => hi / 2 ^ k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  obtain ⟨m, hm⟩ := eventually_atTop.mp
    (hlim.eventually (ge_mem_nhds hr))
  refine ⟨max (Real.sqrt lo)⁻¹ (Real.sqrt hi), by positivity, m, ?_⟩
  intro M hM s hs
  choose q hq target using fun j => target hT (hs.band j) (hs.sync j)
  let r (j) := q j / 2 ^ s.k j
  have rpos (j) : 0 < r j := div_pos (lo_pos.trans_le (hq j).1) (by positivity)
  have ru (j) : r j ≤ hi / 2 ^ s.k j :=
    div_le_div_of_nonneg_right (hq j).2 (by positivity)
  have rs (j) : r j ≤ ρ :=
    (ru j).trans (hm _ (hM.trans (hs.large j)))
  refine ⟨r, ?_, ?_, rs, target⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hlim.comp hs.mono.tendsto_atTop) (fun j => (rpos j).le) ru
  intro j
  have eq : Real.sqrt (r j) * gain (s.k j) = Real.sqrt (q j) := by
    rw [gain, ← Real.sqrt_mul (rpos j).le]
    unfold r
    rw [div_mul_cancel₀ _ (by positivity)]
  refine ⟨rpos j, ?_, ?_⟩
  · rw [eq]
    exact le_max_of_le_right (Real.sqrt_le_sqrt (hq j).2)
  · rw [eq]
    exact le_max_of_le_left
      (inv_anti₀ (Real.sqrt_pos.2 lo_pos) (Real.sqrt_le_sqrt (hq j).1))

/-!
## Paying for pulses

At cut k the residual L² norm and low-part gradient norm, scaled
respectively by multiplication and division by gain, are comparable
(factor D) to these two norms after zoom multiplied by viscosity.
Used in both directions: estimating fees and passing tests.

For passing a singular-window test at viscosity ν, take a copy of
the seed f, scaled out by the inverse zoom with a label viscosity a ≈ ν.
This pulse zooms (with ν) to (a/ν)f; we add the small mismatch
(a/ν - 1)f to the residual. Lemma `pass`.
-/

lemma stretch {k D r} (h : Fits k D r) {x y} (hy : 0 ≤ y)
    (eq : x = Real.sqrt r * gain k * y) : x ≤ D * y ∧ y ≤ D * x := by
  have hp : 0 < Real.sqrt r * gain k := mul_pos (Real.sqrt_pos.mpr h.pos) (gain_pos _)
  subst x
  constructor
  · exact mul_le_mul_of_nonneg_right h.hi hy
  · rw [← mul_assoc]
    exact le_mul_of_one_le_left hy ((inv_le_iff_one_le_mul₀ hp).mp h.lo)

lemma energy {k D r} (h : Fits k D r) {ν : ℝ} (hv : 0 < ν) (g : H0) :
    gain k * ‖g‖ ≤ D * (ν * ‖zoom ν r g‖) ∧
      ν * ‖zoom ν r g‖ ≤ D * (gain k * ‖g‖) :=
  stretch h (by positivity) (by rw [norm_zoom hv h.pos g, mul_comm _ (gain k), mul_assoc])

lemma gradient {k D r} (h : Fits k D r) {ν : ℝ} (hv : 0 < ν) (l : H1) :
    ν * gradNorm (zoom ν r l) ≤ D * (gradNorm l / gain k) ∧
      gradNorm l / gain k ≤ D * (ν * gradNorm (zoom ν r l)) := by
  have hk := gain_pos k
  have hr := h.pos
  refine stretch h (div_nonneg (gradNorm_nonneg _) hk.le) ?_
  rw [zoom, rescale_def, gradNorm_smul, abs_of_pos (div_pos hr hv), gradNorm_dilate hr]
  field_simp
  rw [Real.sq_sqrt hr.le, mul_comm]

lemma block {l : H1} {k p} (he : gain k * ‖toH0 l‖ ≤ p)
    (hg : gradNorm l / gain k ≤ p) : Block l k (p + p) := by
  have hk : 1 ≤ gain k := Real.one_le_sqrt.mpr (one_le_pow₀ (by norm_num))
  have e : ‖toH0 l‖ ≤ p := (le_mul_of_one_le_left (norm_nonneg _) hk).trans he
  have hp := (norm_nonneg _).trans e
  refine ⟨?_, he.trans (le_add_of_nonneg_right hp)⟩
  rw [mul_add]
  apply le_trans _ (add_le_add (e.trans (le_mul_of_one_le_left hp hk))
    ((div_le_iff₀' (gain_pos k)).mp hg))
  apply le_of_sq_le_sq _ (add_nonneg (norm_nonneg _) (gradNorm_nonneg _))
  rw [add_sq, norm_H1_sq, gradNorm_sq]
  exact add_le_add (le_add_of_nonneg_right (mul_nonneg (by positivity) (gradNorm_nonneg _))) le_rfl

/-- Each such pulse is a block with fee proportional to label viscosity. -/
theorem pulse_price (f : H3) {D : ℝ} (hD : 0 < D) :
    ∃ C > 0, ∀ {a r k}, 0 < a → Fits k D r → Block (toH1 (pulse a r f)) k (C * a) := by
  let P := 1 + ‖toH1 f‖
  have bound : ‖toH1 f‖ ≤ P := le_add_of_nonneg_left zero_le_one
  refine ⟨D * P + D * P, by unfold P; positivity, ?_⟩
  intro a r k ha fit
  have z : zoom a r (toH1 (pulse a r f)) = toH1 f :=
    toH0_injective (by rw [zoom_toH0 a fit.pos, toH0_toH1, toH0_toH1, zoom_pulse fit.pos,
      div_self ha.ne', one_smul])
  rw [add_mul, mul_assoc, mul_comm P]
  apply block
  · apply (energy fit ha _).1.trans
    rw [← zoom_toH0 a fit.pos, z]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ((norm_toH0_le _).trans bound) ha.le) hD.le
  · apply (gradient fit ha _).2.trans
    rw [z]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ((gradNorm_le _).trans bound) ha.le) hD.le

/-- Low-high bill normalized at a compatible scale. -/
theorem transfer {g : H0} {k b} (bill : Bill g k b)
    {D r} (h : Fits k D r) {ν : ℝ} (hv : 0 < ν) {ε} (he : D * b / ν ≤ ε) :
    Cheap (zoom ν r g) ε := by
  obtain ⟨f, hf, ht⟩ := bill
  have hD : 0 ≤ D := (mul_nonneg (Real.sqrt_nonneg _) (gain_pos k).le).trans h.hi
  have permit {x y : ℝ} (a : ν * x ≤ D * y) (c : y ≤ b) : x ≤ ε :=
    ((le_div_iff₀' hv).mpr (a.trans (mul_le_mul_of_nonneg_left c hD))).trans he
  refine ⟨zoom ν r f, permit (gradient h hv _).1
    ((div_le_iff₀' (gain_pos _)).mpr ((gradNorm_le _).trans hf)), ?_⟩
  rw [zoom_toH0 _ h.pos, ← map_sub]
  exact permit (energy h hv _).2 ht

theorem pass (f : H3)
    {D ε : ℝ} (hD : 0 < D) (he : 0 < ε) :
    ∃ η > 0, ∃ θ > 0, ∀ {g k a r ν T n}, Fits k D r → 0 < ν →
      |a / ν - 1| < θ → Bill (g - toH0 (toH1 (pulse a r f))) k (η * a) → Target T a n r →
        Cheap (zoom ν r g - toH0 f) ε ∧ r ^ 2 / ν * T * 2 ^ n ∈ Icc 1.4 1.6 := by
  obtain ⟨η, hη, hsmall⟩ := exists_between (div_pos he hD)
  let cost x := D * (η * x) + ‖(x - 1) • toH0 f‖
  have ok : cost 1 < ε := by simpa [cost] using (lt_div_iff₀' hD).mp hsmall
  have cont : Continuous cost := by unfold cost; fun_prop
  have nt : ∀ᶠ x in 𝓝 (1 : ℝ), 1.5 * x ∈ Icc 1.4 1.6 :=
    (tendsto_id.const_mul _).eventually (Icc_mem_nhds (by norm_num) (by norm_num))
  obtain ⟨θ, hθ, ball⟩ := Metric.mem_nhds_iff.mp
    (nt.and (cont.continuousAt.eventually (ge_mem_nhds ok)))
  refine ⟨η, hη, θ, hθ, ?_⟩
  intro g k a r ν T n fit hv h bill aim
  rw [← Real.dist_eq] at h
  obtain ⟨close, ok'⟩ := ball (Metric.mem_ball.mpr h)
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, aim, mul_div_assoc]
  refine ⟨?_, close⟩
  obtain ⟨l, hlow, hhigh⟩ := transfer bill fit hv
    (show _ ≤ D * (η * (a / ν)) by rw [← mul_div_assoc, ← mul_div_assoc])
  rw [map_sub, toH0_toH1, zoom_pulse fit.pos] at hhigh
  refine ⟨l, (le_add_of_le_of_nonneg hlow (norm_nonneg _)).trans ok', ?_⟩
  have id : zoom ν r g - toH0 f - toH0 l =
      zoom ν r g - (a / ν) • toH0 f - toH0 l + (a / ν - 1) • toH0 f := by
    rw [sub_smul, one_smul]
    abel
  rw [id]
  exact (norm_add_le ..).trans ((add_le_add hhigh le_rfl).trans ok')

/-!
## Taking the sum in physical space

Use absolute L² convergence to also sum a.e.; away from zero
it is even locally finite. Pass moments of the pulses to the limit
using the uniform support (test against continuous functions).
-/

lemma probe {p : R3 → ℝ} (hp : Continuous p)
    {K : Set R3} (hK : IsCompact K) :
    ∃ L : H0 →L[ℝ] R3, ∀ (u : H0) (v : R3 → R3),
      v =ᵐ[volume] u → Function.support v ⊆ K →
        Integrable (fun x => p x • v x) ∧ ∫ x, p x • v x = L u := by
  have h : MemLp (K.indicator p) 2 volume := by
    rw [memLp_indicator_iff_restrict hK.measurableSet,
      memLp_two_iff_integrable_sq hp.aestronglyMeasurable]
    exact (hp.pow 2).continuousOn.integrableOn_compact hK
  let L := (ContinuousLinearMap.lsmul ℝ ℝ (E := R3)).lpPairing volume 2 2 (h.toLp _)
  refine ⟨L.comp HartleySpace.toL2, fun u v hv hs => ?_⟩
  have e : (fun x => p x • v x) =ᵐ[volume] fun x => h.toLp _ x • u.toL2 x := by
    filter_upwards [h.coeFn_toLp, u.toL2_ae, hv] with x hp hu hv
    rw [hp, hu, ← hv]
    by_cases hx : v x = 0
    · rw [hx, smul_zero, smul_zero]
    · rw [Set.indicator_of_mem (hs hx)]
  unfold L
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.lpPairing_eq_integral]
  refine ⟨?_, integral_congr_ae e⟩
  have h1 := (Lp.memLp (h.toLp _)).smul (r := 1) (Lp.memLp u.toL2)
  exact (memLp_one_iff_integrable.mp h1).congr e.symm

theorem localized_sum {u : ℕ → H0} (hs : Summable fun i => ‖u i‖)
    {v : ℕ → R3 → R3} (hv : ∀ j, v j =ᵐ[volume] u j) (hc : ∀ j, ContDiff ℝ ∞ (v j))
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (hscale : ∀ j, Function.support (v j) ⊆ Metric.closedBall 0 (r j))
    {R} (hR : ∀ j, r j ≤ R) {m} (hm : ∀ j, HasVanishingMoments m (v j)) :
    ∃ w : R3 → R3, w =ᵐ[volume] (∑' i, u i : H0) ∧ ContDiffOn ℝ ∞ w ({0}ᶜ) ∧
      Function.support w ⊆ Metric.closedBall 0 R ∧ HasVanishingMoments m w := by
  let w x := ∑' j, v j x
  have ae := ((series_ae hs HartleySpace.toL2 (fun i => (u i).toL2_ae.trans (hv i).symm)).symm.trans
    (HartleySpace.toL2_ae _))
  have sp j : Function.support (v j) ⊆ Metric.closedBall 0 R :=
    (hscale j).trans (Metric.closedBall_subset_closedBall (hR j))
  have wsp : Function.support w ⊆ Metric.closedBall 0 R := by
    intro x hx
    by_contra hn
    have van (j) : v j x = 0 := by_contra fun ne => hn (sp j ne)
    exact hx (by simp [w, van])
  refine ⟨w, ae, ?_, wsp, ?_⟩
  · intro x hx
    obtain ⟨ε, hε, lt⟩ := exists_between (norm_pos_iff.mpr hx)
    obtain ⟨n, hn⟩ := eventually_atTop.mp (hr.eventually (ge_mem_nhds hε))
    have hp : ContDiff ℝ ∞ (fun y => ∑ j ∈ Finset.range n, v j y) := .sum fun j _ => hc j
    refine (hp.contDiffAt.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds lt)] with y hy
    refine tsum_eq_sum fun j hj => ?_
    by_contra ne
    exact hy.not_ge ((mem_closedBall_zero_iff.mp (hscale j ne)).trans (hn _ (by simpa using hj)))
  intro α hα
  have monomial : Continuous fun x : R3 => ∏ i, x i ^ α i := by fun_prop
  obtain ⟨L, hL⟩ := probe monomial (isCompact_closedBall 0 R)
  obtain ⟨hint, e⟩ := hL _ w ae wsp
  have van (j) : L (u j) = 0 := by rw [← (hL _ _ (hv j) (sp j)).2, (hm j α hα).2]
  exact ⟨hint, e.trans (by rw [L.map_tsum hs.of_norm]; simp [van])⟩

theorem moments_dilate {f : R3 → R3} {m} (hm : HasVanishingMoments m f)
    (a : ℝ) {s : ℝ} (hs : s ≠ 0) :
    HasVanishingMoments m (fun x => a • f (s • x)) := by
  intro α hα
  let h (x : R3) := (∏ i, x i ^ α i) • f x
  let c := ∏ i, s ^ α i
  have ne : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ hs
  have eq (x : R3) :
      (∏ i, x i ^ α i) • a • f (s • x) = (a / c) • h (s • x) := by
    simp only [h, PiLp.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, smul_smul]
    rw [← mul_assoc, div_mul_cancel₀ _ ne, mul_comm a]
  simp_rw [eq]
  obtain ⟨hi, hv⟩ := hm α hα
  refine ⟨(hi.comp_smul hs).smul (a / c), ?_⟩
  rw [integral_smul, Measure.integral_comp_smul]
  unfold h
  rw [hv]
  simp

theorem bonus {f : H3} (hf : ViscosityControl.TestCenter f)
    {m} (hm : HasVanishingMoments m f) {R : ℝ} (hR : 0 < R) :
    ∃ ρ > 0, ∀ a r : ℕ → ℝ, (∀ j, 0 < r j) → (∀ j, r j ≤ ρ) →
      Tendsto r atTop (𝓝 0) → let u j := toH0 (toH1 (pulse (a j) (r j) f))
      let g := ∑' j, u j
      Summable (fun i => ‖u i‖) →
        BelowHalf g → Solenoidal g ∧ Bonuses g m R := by
  obtain ⟨b, hb⟩ := hf.compact.isBounded.subset_closedBall 0
  let B := max 1 b
  have bp : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  refine ⟨R / B, by positivity, ?_⟩
  intro a r rp rb rt u g hs hg
  have e j : (u j : R3 → R3) = pulse (a j) (r j) f := by
    unfold u
    rw [toH0_coe, toH1_coe]
  constructor
  · have sol j : HartleySpace.leray (u j) = u j := by
      rw [← HartleySpace.solenoidal_iff, e]
      exact SobolevSolution.solenoidal_rescale _ (inv_pos.mpr (rp j)) _ hf.solenoidal
    rw [HartleySpace.solenoidal_iff]
    unfold g
    rw [HartleySpace.leray.map_tsum hs.of_norm]
    exact tsum_congr sol
  let v j (x : R3) := (a j / r j) • f ((r j)⁻¹ • x)
  refine ⟨hg, localized_sum hs (v := v) ?_ ?_ (r := fun j => r j * B)
    (by simpa using rt.mul_const B) ?_ (fun j => (le_div_iff₀ bp).mp (rb j)) ?_⟩
  · intro j
    rw [e]
    refine Eventually.of_forall fun x => ?_
    rw [pulse, SobolevSolution.rescale_apply (by decide) _ (inv_pos.mpr (rp j)), add_zero]
  · intro j
    have := hf.smooth
    unfold v
    fun_prop
  · intro j x hx
    have ne : f ((r j)⁻¹ • x) ≠ 0 := fun hn => hx (by simp [v, hn])
    have h := mem_closedBall_zero_iff.mp (hb (subset_tsupport _ ne))
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr (rp j)).le] at h
    exact mem_closedBall_zero_iff.mpr
      ((inv_mul_le_iff₀ (rp j)).mp (h.trans (le_max_right ..)))
  · intro j
    exact moments_dilate hm _ (inv_pos.mpr (rp j)).ne'

/-! ## Assembly -/

theorem fraction_monotone {A B : Set ℕ} (h : A ⊆ B) (N : ℕ) : fraction A N ≤ fraction B N := by
  classical
  unfold fraction
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [Nat.cast_le]
  exact Finset.card_le_card (Finset.monotone_filter_right _ (fun _ _ hi => h hi))

theorem downgrade {δ : ℝ} (hd : 0 ≤ δ) {L U} (h : ∃ g, Realizes g δ L U) :
    PossibleBounds δ L U := by
  obtain ⟨g, hg, xg, c, hc, hit⟩ := h
  refine ⟨g, hg, xg, c, hc, fun ν hv => ?_⟩
  obtain ⟨p, hp, hp'⟩ := exists_nat_pow_near hv (by norm_num : (1 : ℝ) < 2)
  have mem : ν ∈ band p := by
    constructor
    · rwa [zpow_natCast]
    · rwa [← Int.natCast_succ, zpow_natCast]
  have uni := hit univ univ_mem
  have mono := fraction_monotone (Windows.compulsory_possible hg hd (zero_lt_one.trans_le hv))
  exact ⟨fun z hz => (uni.floor p ν mem z hz).mono fun N hN => (hN ν mem).trans (mono N),
    fun z hz => (uni.visits p ν mem z hz).mono fun N hN => (hN ν mem).trans (mono N)⟩

theorem necessity : ∃ ε > 0, ∀ {δ}, δ ≤ ε →
    ∀ {L U}, PossibleBounds δ L U → Costs L U := by
  obtain ⟨ε, he, test⟩ := Windows.miss
  refine ⟨ε, he, ?_⟩
  rintro δ hd L U ⟨g, -, xg, c, hc, h⟩
  obtain ⟨b, hb, paid⟩ := Spectrum.paid xg
  refine Timetable.count hc h (hb.smul_sq ε⁻¹) ?_
  intro p ν hv n hn hle
  obtain ⟨r, fit, time⟩ := Fits.test_zero hv hle
  have hp := band_pos hv
  by_contra! low
  exact test hd hp fit.pos (transfer (paid _) fit hp ((div_le_iff₀ hp).mpr (by
    rw [one_mul]
    exact (inv_mul_le_iff₀ he).mp low.le))) time hn

variable [StableCascade.EventTheory] [StableCascade.StableSingularityTheorem]

theorem sufficiency (m : ℕ) : ∃ ε > 0, ∀ {δ}, δ ≤ ε →
    ∀ {L U},
      Costs L U → ∀ R > 0, ∃ g, Realizes g δ L U ∧ Bonuses g m R := by
  obtain ⟨f, hf, hm, T, hT, ε, he, C, _, win⟩ := Windows.template m
  refine ⟨ε, he, ?_⟩
  intro δ hd L U h R hR
  obtain ⟨ρ, hr, summed⟩ := bonus hf hm hR
  obtain ⟨D, hD, m₀, scales⟩ := Fits.test_template hT hr
  obtain ⟨B, hB, block⟩ := pulse_price f hD
  obtain ⟨η, hη, θ, hθ, cheap⟩ := pass f hD he
  obtain ⟨m₁, mismatch⟩ := Sparse.mismatch hB hη
  -- Book the schedule, now that all margins are known.
  obtain ⟨s, hs, c, hc, covers⟩ := Timetable.allocate h (max m₀ m₁) hθ
  obtain ⟨r, rt, fit, rs, target⟩ := scales _ (le_max_left ..) s hs
  let u j := toH1 (pulse (s.a j) (r j) f)
  let g := ∑' j, toH0 (u j)
  have bl j : Block (u j) (s.k j) (B * s.a j) :=
    block (band_pos (hs.band j)) (fit j)
  obtain ⟨sum, paid⟩ := Sparse.paid_sum hs.mono (hs.charge.smul_sq B) bl
  have xg := Spectrum.paid_inX paid
  have rp j := (fit j).pos
  obtain ⟨hg, bonuses⟩ := summed s.a r rp rs rt sum (Spectrum.regular xg)
  refine ⟨g, ⟨hg, xg, c, hc, fun O hO => covers _ ?_⟩, bonuses⟩
  -- Late windows are compulsory near the origin.
  have shrink : Tendsto (fun j => C * r j) atTop (𝓝 0) := by simpa using rt.const_mul C
  obtain ⟨d, dp, sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hO
  filter_upwards [shrink.eventually (ge_mem_nhds dp)] with j hj
  intro ν hv match_
  obtain ⟨low, time⟩ := cheap (fit j) hv match_
    (mismatch _ (le_max_right ..) s hs u bl j) (target j)
  exact win hd hv (rp j) low ((Metric.closedBall_subset_closedBall hj).trans sub) time

public theorem finish : Sharp := by
  intro m
  obtain ⟨a, ha, nec⟩ := necessity
  obtain ⟨b, hb, ok⟩ := sufficiency m
  refine ⟨min a b, lt_min ha hb, ?_⟩
  -- Our budget formulation works even for negative targets.
  rintro δ ⟨hd, hd'⟩ L U _ _
  obtain ⟨ha', hb'⟩ := le_min_iff.mp hd'
  have realize (h : Costs L U) : ∃ g, Realizes g δ L U := by
    obtain ⟨g, hg, _⟩ := ok hb' h 1 zero_lt_one
    exact ⟨g, hg⟩
  have need := nec (L := L) (U := U) ha'
  exact ⟨⟨need, fun h => downgrade hd (realize h)⟩,
    ⟨realize, fun h => need (downgrade hd h)⟩,
    ok hb'⟩

end SingularTimeDensity.Assembly

end

end OAI.MathematicalPhysics.NavierStokes
