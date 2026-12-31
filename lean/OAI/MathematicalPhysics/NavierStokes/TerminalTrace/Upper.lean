module

public import OAI.MathematicalPhysics.NavierStokes.TerminalTrace.Statement
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import OAI.Analysis.VectorCalculus.Solenoidal
import OAI.MathematicalPhysics.NavierStokes.LerayHopf.Forms

/-!
# Speed bounds and trace: the upper estimate

Paper IV, theorem `th:trace`, first part of proof. We use the Duhamel argument
there, but subtract at two regular times instead of first constructing the
terminal integral.

* First, level bounds and weak-3 by energy and envelope.
* Then a Duhamel increment lemma in Banach spaces (`duhamel_modulus`).
  Compare two output times t ≤ u. The size of the integrand at s < u
  and that of its increment at s < t are charged respectively to

      C (u-s)^(-3/4),    C ((t-s)^(-3/4) - (u-s)^(-3/4)),

  so both costs in comparing integrals (the recent piece, and the
  increment on the common part) are O((u-t)^(1/4)).
* Verify these bounds for Stokes applied to flux of size O((u-s)^(-1/4)).
  For the increment, replace the minimum in the paper by a difference of
  inverse square roots. We get the needed operator difference estimate
  directly using the Lipschitz estimate for heat at positive times.
* `increment` drops the strong mild identity into Sobolev order zero,
  obtaining the 1/4 modulus, given the flux size bound.
* `tensor_cost`: that bound via weak-3 and peak speed (the speed upper
  bound), integrating to control the fourth power.
* Conclude by completeness and closedness of the solenoidal condition.
-/

open OAI.Analysis OAI.Analysis.Fourier.WeightedSobolev HeatKernel
open LorentzSpace VectorCalculus
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace TerminalTrace

open _root_.MeasureTheory Filter Set
open scoped ENNReal Real Topology FastVector FastLp FastSob
open ENNReal (ofReal)

@[expose] public section

variable {u : R3 → R3} {A : Set R3}

-- Use the cube of the level size.
def cube (u : R3 → R3) (A : Set R3) (t : ℝ) : ℝ≥0∞ :=
  ofReal (t ^ 3) * volume {x | x ∈ A ∧ t < ‖u x‖}

/-! ## Energy and speed tails -/

def cost (u : R3 → R3) (A : Set R3) : ℝ≥0∞ := ∫⁻ x in A, ‖u x‖ₑ ^ 2

lemma charge (hu : AEStronglyMeasurable u volume) (hA : MeasurableSet A)
    {t : ℝ} (ht : 0 < t) :
    cube u A t ≤ cost u A * ofReal t := by
  have h : ofReal (t ^ 2) * volume {x | x ∈ A ∧ t < ‖u x‖} ≤ cost u A := by
    apply le_trans _ (mul_meas_ge_le_lintegral₀
      (hu.restrict.enorm.pow_const (2 : ℕ)) (ofReal (t ^ 2)))
    apply mul_le_mul_right
    rw [Measure.restrict_apply' hA]
    apply measure_mono
    rintro x ⟨hx, hx'⟩
    refine ⟨?_, hx⟩
    change ofReal (t ^ 2) ≤ _
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    gcongr
  rw [cube, pow_succ, ENNReal.ofReal_mul (by positivity), mul_right_comm]
  gcongr

def V₀ : ℝ := volume.real (Metric.ball (0 : R3) 1)

lemma V₀_pos : 0 < V₀ :=
  ENNReal.toReal_pos (Metric.measure_ball_pos volume _ zero_lt_one).ne' (by finiteness)

lemma vol (z : R3) {r : ℝ} (hr : 0 < r) :
    volume (Metric.ball z r) = ofReal (r ^ 3 * V₀) := by
  rw [Measure.addHaar_ball_of_pos _ z hr, V₀, ENNReal.ofReal_mul (by positivity),
      ofReal_measureReal (by finiteness)]
  simp [R3, V]

/-! ## Energy and weak L³ on samples -/

lemma full_cost (u : R3 → R3) (v : Leb 2 R3) (h : v =ᵐ[volume] u) :
    cost u univ = ofReal (‖v‖ ^ 2) := by
  rw [cost, Measure.restrict_univ, ENNReal.ofReal_pow (by positivity), ofReal_norm, Lp.enorm_def,
      eLpNorm_congr_ae h]
  simpa using (eLpNorm_nnreal_pow_eq_lintegral (p := 2) (μ := volume) (f := u)
    (by norm_num) ((Lp.aestronglyMeasurable v).congr h)).symm

end

lemma weak_of_decay (B : ℝ) (hB : 0 < B) :
    ∃ K > (0 : ℝ), ∀ u : R3 → R3, AEStronglyMeasurable u volume →
      cost u univ ≤ ofReal (B ^ 2) →
      ∀ z : R3, (∀ x r, 0 < r → r ≤ dist x z → ‖u x‖ ≤ B * (1 + 1 / r)) →
        WeakThree u K := by
  -- Small levels: energy. High levels: ball of radius 2B/t.
  let K := max 1 (max (B ^ 2 * (2 * B)) ((2 * B) ^ 3 * V₀))
  have h1 : 1 ≤ K := le_max_left ..
  refine ⟨K, by positivity, fun u hu hcost z h => ⟨by positivity, fun t ht => ?_⟩⟩
  rw [div_pow, ENNReal.ofReal_div_of_pos (by positivity),
      ENNReal.le_div_iff_mul_le (.inl (by positivity)) (.inl ENNReal.ofReal_ne_top),
      mul_comm]
  apply le_trans _ (ENNReal.ofReal_le_ofReal (show K ≤ K ^ 3 from le_self_pow₀ h1 (by decide)))
  rcases le_total t (2 * B) with ht' | ht'
  · have hl := charge hu MeasurableSet.univ ht
    simp only [cube, mem_univ, true_and] at hl
    apply hl.trans
    apply (mul_le_mul' hcost (ENNReal.ofReal_le_ofReal ht')).trans
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal ((le_max_left ..).trans (le_max_right ..))
  · have hv : {x | t < ‖u x‖} ⊆ Metric.ball z (2 * B / t) := by
      intro x (hx : t < ‖u x‖)
      by_contra hx'
      have hs := h x (2 * B / t) (by positivity) (not_lt.mp hx')
      rw [show B * (1 + 1 / (2 * B / t)) = B + t / 2 by field_simp] at hs
      linarith
    apply (mul_le_mul_right (measure_mono hv) _).trans
    rw [vol z (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← mul_assoc, ← mul_pow, mul_div_cancel₀ (2 * B) ht.ne']
    exact ENNReal.ofReal_le_ofReal ((le_max_right ..).trans (le_max_right ..))

public theorem Sample.ae {ν B : ℝ} (s : Sample ν B) (t : ℝ) : s.l2 t =ᵐ[volume] s.vel t :=
  HartleySpace.toL2_ae _

public theorem Sample.energy {ν B : ℝ} (hν : 0 < ν) (s : Sample ν B) {t : ℝ} (ht : t ∈ Ico 0 s.T) :
    ‖s.l2 t‖ ≤ B := by
  apply (LerayHopf.kinetic_bound hν s.sol ht.1 (by simpa [s.life] using ht.2)).trans
  rw [HartleySpace.norm_toL2]
  exact (HartleySpace.norm_hartleyTransform_le _).trans s.norm_le

public theorem Sample.speed {ν B : ℝ} (hν : 0 < ν) (s : Sample ν B) {t : ℝ}
    (ht : t ∈ Ico 0 s.T) (x : R3) :
    ‖s.vel t x‖ ≤ B * (1 + 1 / (√(s.T - t) + ‖x - s.z‖)) := by
  obtain ⟨b, htb, hb⟩ := exists_between ht.2
  have hw : 2 ≤ (Weight.polynomial 3).order := by decide
  have hc : ContinuousWithinAt (SobolevSolution.solution ν 1 s.data) (Ioi t) t := by
    have hcl := (SobolevSolution.lwp ℝ hw hν 1).continuous
      (f := s.data) (T := b) (by
        change _ < SobolevSolution.lifespan ν 1 s.data
        simpa [s.life] using hb)
    apply (hcl t ⟨ht.1, htb.le⟩).mono_of_mem_nhdsWithin
    filter_upwards [Ioc_mem_nhdsGT htb] with _ hx using ⟨ht.1.trans hx.1.le, hx.2⟩
  have hcv : ContinuousWithinAt (fun t => s.vel t x) (Ioi t) t := by
    simp_rw [Sample.vel, ← HartleySpace.toBoundedContinuous_apply hw]
    let L := (BoundedContinuousFunction.evalCLM ℝ x).comp
      (HartleySpace.toBoundedContinuous (w := .polynomial 3) (E := R3))
    exact L.continuous.continuousAt.comp_continuousWithinAt hc
  have he : ContinuousAt (fun r => B * (1 + 1 / (√(s.T - r) + ‖x - s.z‖))) t := by
    have := sub_pos.mpr ht.2
    fun_prop (disch := positivity)
  apply le_of_tendsto_of_tendsto hcv.norm he.continuousWithinAt
  filter_upwards [Ioc_mem_nhdsGT htb] with r hr
  exact s.env.speed r ⟨ht.1.trans_lt hr.1, hr.2.trans_lt hb⟩ x

public theorem Sample.weak (ν B : ℝ) (hν : 0 < ν) (hB : 0 < B) :
    ∃ C > (0 : ℝ), ∀ s : Sample ν B, ∀ t ∈ Ico 0 s.T, WeakThree (s.vel t) C := by
  obtain ⟨K, hK, hk⟩ := weak_of_decay B hB
  refine ⟨K, hK, fun s t ht => hk _ ?_ ?_ s.z (fun x r hr hrx => ?_)⟩
  · exact (Lp.aestronglyMeasurable (s.l2 t)).congr (Sample.ae s t)
  · rw [full_cost _ _ (Sample.ae s t)]
    gcongr; exact Sample.energy hν s ht
  · apply (Sample.speed hν s ht x).trans
    gcongr
    rw [dist_eq_norm_sub] at hrx
    exact hrx.trans (le_add_of_nonneg_left (Real.sqrt_nonneg _))

end TerminalTrace

namespace TerminalTrace.Trace

open Set _root_.MeasureTheory Filter
open scoped Real Topology FastVector FastLp FastSob

/-! ## A Duhamel modulus -/

open intervalIntegral

private def major (C t s : ℝ) := C * (t - s) ^ (-3 / 4 : ℝ)

private lemma major_integral (C t a b : ℝ) :
    ∫ s in a..b, major C t s =
      4 * C * ((t - a) ^ (1 / 4 : ℝ) - (t - b) ^ (1 / 4 : ℝ)) := by
  unfold major
  rw [intervalIntegral.integral_const_mul, integral_comp_sub_left (fun x => x ^ (-3 / 4 : ℝ)),
    integral_rpow (Or.inl (by norm_num))]
  rw [show (-3 / 4 : ℝ) + 1 = 1 / 4 by norm_num]
  ring

private lemma major_integrable {C t a b : ℝ} :
    IntervalIntegrable (major C t) volume a b := by
  unfold major
  apply IntervalIntegrable.const_mul
  have h : IntervalIntegrable (fun x => x ^ (-3 / 4 : ℝ)) volume (t - a) (t - b) :=
    intervalIntegrable_rpow' (by norm_num)
  simpa only [sub_sub_cancel] using h.comp_sub_left t

private lemma duhamel_modulus {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C t u : ℝ} (hC : 0 ≤ C) (ht : 0 ≤ t) (htu : t ≤ u)
    {f g : ℝ → E}
    (hf : IntervalIntegrable f volume 0 t)
    (hg : IntervalIntegrable g volume 0 u)
    (hd : ∀ s ∈ Ioo 0 t, ‖g s - f s‖ ≤ major C t s - major C u s)
    (hr : ∀ s ∈ Ioo t u, ‖g s‖ ≤ major C u s) :
    ‖(∫ s in (0 : ℝ)..u, g s) - ∫ s in (0 : ℝ)..t, f s‖ ≤
      8 * C * (u - t) ^ (1 / 4 : ℝ) := by
  have hm : t ∈ uIcc 0 u := mem_uIcc_of_le ht htu
  have hlo := hg.mono_set (uIcc_subset_uIcc_left hm)
  have hhi := hg.mono_set (uIcc_subset_uIcc_right hm)
  rw [← integral_add_adjacent_intervals hlo hhi, add_sub_right_comm,
    ← intervalIntegral.integral_sub hlo hf]
  calc
    _ ≤ _ := norm_add_le _ _
    _ ≤ (∫ s in (0 : ℝ)..t, major C t s - major C u s) + ∫ s in t..u, major C u s := by
      refine add_le_add
        (norm_integral_le_of_norm_le ht ?_ (major_integrable.sub major_integrable))
        (norm_integral_le_of_norm_le htu ?_ major_integrable)
      · filter_upwards [volume.ae_ne t] with s h hs using hd s ⟨hs.1, hs.2.lt_of_ne h⟩
      · filter_upwards [volume.ae_ne u] with s h hs using hr s ⟨hs.1, hs.2.lt_of_ne h⟩
    _ ≤ _ := by
      have le := Real.rpow_le_rpow ht htu (show 0 ≤ (1 / 4 : ℝ) by norm_num)
      rw [intervalIntegral.integral_sub major_integrable major_integrable]
      simp only [major_integral, sub_self, sub_zero, Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0)]
      linear_combination 4 * C * le

/-! ## Stokes increments -/

/-- Replace the minimum of a Lipschitz and a trivial bound by a difference.
The latter makes subsequent integrations telescope. -/
private lemma min_bounds {t u d B : ℝ} (ht : 0 < t) (htu : t ≤ u) (hB : 0 ≤ B)
    (h₁ : d ≤ 2 * (√t)⁻¹ * B)
    (h₂ : d ≤ (u - t) / (t / 2) * ((√(t / 2))⁻¹ * B)) :
    d ≤ 12 * ((√t)⁻¹ - (√u)⁻¹) * B := by
  have hu := ht.trans_le htu
  have st : 0 < √t := by positivity
  have sub := sub_nonneg.mpr htu
  have lip : t * d ≤ 4 * (u - t) * (√t)⁻¹ * B := by
    refine (mul_le_mul_of_nonneg_left h₂ ht.le).trans ?_
    rw [Real.sqrt_div ht.le, inv_div, div_eq_mul_inv (√2)]
    have : √2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    calc
      _ ≤ t * ((u - t) / (t / 2) * ((2 * (√t)⁻¹) * B)) := by gcongr
      _ = _ := by field_simp; ring
  apply le_of_mul_le_mul_left _ hu
  calc
    _ ≤ 6 * (u - t) * (√t)⁻¹ * B := by linear_combination lip + (u - t) * h₁
    _ ≤ _ := ?_
  have : u - t ≤ 2 * (u - √u * √t) := by
    linear_combination sq_nonneg (√u - √t) + Real.sq_sqrt hu.le + Real.sq_sqrt ht.le
  have div : u * (√u)⁻¹ = √u := (div_eq_mul_inv ..).symm.trans Real.div_sqrt
  linear_combination
    6 * (√t)⁻¹ * B * this + 12 * B * div - 12 * B * √u * mul_inv_cancel₀ st.ne'

private def cost (ν B : ℝ) := 12 * (√ν)⁻¹ * B

private lemma major_eq {ν B t s : ℝ} (hν : 0 < ν) (hs : s < t) :
    major (cost ν B) t s =
      12 * (√(ν * (t - s)))⁻¹ * (B * (t - s) ^ (-1 / 4 : ℝ)) := by
  have h := sub_pos.mpr hs
  unfold major cost
  rw [Real.sqrt_mul hν.le, mul_inv, show (-3 / 4 : ℝ) = -(1 / 2) + -1 / 4 by norm_num,
    Real.rpow_add h, Real.rpow_neg h.le, ← Real.sqrt_eq_rpow]
  ring

-- Stokes pays both charges for flux bounded by B * (u-s)^(-1/4).
private lemma stokes_bounds {ν B u s : ℝ}
    (hν : 0 < ν) (hB : 0 ≤ B) (hs : s < u)
    {w : Weight} {F : HartleySpace w (Mat 3 3)} (hF : ‖F‖ ≤ B * (u - s) ^ (-1 / 4 : ℝ)) :
    ‖HartleySpace.stokes (ν * (u - s)) F‖ ≤ major (cost ν B) u s ∧
      ∀ t, s < t → t ≤ u →
        ‖HartleySpace.stokes (ν * (u - s)) F - HartleySpace.stokes (ν * (t - s)) F‖ ≤
          major (cost ν B) t s - major (cost ν B) u s := by
  constructor
  · have h := mul_pos hν (sub_pos.mpr hs)
    refine (HartleySpace.norm_stokes_le h F).trans ?_
    rw [major_eq hν hs]
    exact mul_le_mul (le_mul_of_one_le_left (by positivity) (by norm_num)) hF
      (norm_nonneg _) (by positivity)
  intro t hst htu

  -- Kernel increments: factor off half the short lag in both terms.
  have diff {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
      ‖HartleySpace.stokes b F - HartleySpace.stokes a F‖ ≤ 12 * ((√a)⁻¹ - (√b)⁻¹) * ‖F‖ := by
    have hb := ha.trans_le hab
    apply min_bounds ha hab (norm_nonneg _)
    · rw [mul_assoc, two_mul]
      exact (norm_sub_le ..).trans (add_le_add ((HartleySpace.norm_stokes_le hb F).trans (by gcongr))
        (HartleySpace.norm_stokes_le ha F))
    · have pos := half_pos ha
      have le : a / 2 ≤ b - a / 2 := le_sub_iff_add_le.mpr ((add_halves a).trans_le hab)
      have long := HartleySpace.stokes_add (pos.le.trans le) pos F
      have short := HartleySpace.stokes_add pos.le pos F
      rw [sub_add_cancel] at long
      rw [add_halves] at short
      rw [long, short]
      apply (HartleySpace.norm_heat_lipschitz pos le _).trans
      rw [sub_sub, add_halves]
      exact mul_le_mul_of_nonneg_left (HartleySpace.norm_stokes_le pos F)
        (div_nonneg (sub_nonneg.mpr hab) pos.le)

  -- Absorb the extra quarter power using (u-s)^(-1/4) ≤ (t-s)^(-1/4).
  have h := sub_pos.mpr hst
  have ht := mul_pos hν h
  have hu : ν * (t - s) ≤ ν * (u - s) := by gcongr
  refine (diff ht hu).trans ?_
  rw [major_eq hν hst, major_eq hν hs]
  have hgap : 0 ≤ (√(ν * (t - s)))⁻¹ - (√(ν * (u - s)))⁻¹ :=
    sub_nonneg.mpr (by gcongr)
  refine (mul_le_mul_of_nonneg_left hF (mul_nonneg (by norm_num) hgap)).trans ?_
  rw [mul_sub, sub_mul]
  gcongr 3
  exact Real.rpow_le_rpow_of_nonpos h (by gcongr) (by norm_num)

/-! ## Free increments -/

local notation "D" => HartleySpace.toWeight (Weight.polynomial 0)

private lemma free_sub {ν t u : ℝ} (hν : 0 < ν) (ht : 0 ≤ t) (htu : t ≤ u)
    (f : Sobolev 3 R3) :
    ‖D (SobolevSolution.free ν f u) - D (SobolevSolution.free ν f t)‖ ≤ √(ν * (u - t)) * ‖f‖ := by
  let a := ν * (u - t)
  let g := HartleySpace.heat (ν * t) f
  have ha : 0 ≤ a := mul_nonneg hν.le (sub_nonneg.mpr htu)
  have hb : 0 ≤ ν * t := mul_nonneg hν.le ht
  have eq : SobolevSolution.free ν f u = HartleySpace.heat a g := by
    unfold SobolevSolution.free
    rw [show ν * u = a + ν * t by unfold a; ring, HartleySpace.heat_add ha hb]
  let v := Weight.polynomial 2
  have w : Weight.polynomial 0 ≤ v := Weight.polynomial_mono (by decide)
  have w' : v ≤ Weight.polynomial 3 := Weight.polynomial_mono (by decide)
  rw [eq]
  change ‖D (HartleySpace.heat a g) - D g‖ ≤ _
  rw [← HartleySpace.toWeight_toWeight w w'
    (HartleySpace.heat a g), ← HartleySpace.toWeight_toWeight w w' g, ← map_sub]
  refine (HartleySpace.norm_toWeight_le w _).trans ?_
  have h := HartleySpace.heatTo_add (s := 0) le_rfl ha (fun _ => w') (fun _ => le_rfl) g
  rw [zero_add, HartleySpace.heatTo_zero w'] at h
  rw [← h]
  exact (HartleySpace.norm_heatTo_sub_le v ha g).trans
    (mul_le_mul_of_nonneg_left (HartleySpace.norm_heat_le hb f) (Real.sqrt_nonneg _))

/-! ## Dropping the mild formula to order zero -/

private def tensor (u : Sobolev 3 R3) := D (HartleySpace.outer u u)

private def coefficient (ν B K : ℝ) :=
  √ν * B ^ (1 / 4 : ℝ) * B + 8 * cost ν K

private lemma increment
    {ν B K t u : ℝ} (hν : 0 < ν) (hK : 0 ≤ K)
    (ht : 0 ≤ t) (htu : t ≤ u) (hu : u ≤ B)
    {f : Sobolev 3 R3} (hf : ‖f‖ ≤ B)
    {v : ℝ → Sobolev 3 R3} (hv : Volterra.Formula u v (SobolevSolution.free ν f)
      (fun x s => SobolevSolution.kernel ν x s (SobolevSolution.flux 1 0 s (v s))))
    (hs : ∀ s ∈ Ioo 0 u, ‖tensor (v s)‖ ≤ K * (u - s) ^ (-1 / 4 : ℝ)) :
    ‖D (v u) - D (v t)‖ ≤ coefficient ν B K * (u - t) ^ (1 / 4 : ℝ) := by
  -- Transfer the mild formula to H⁰.
  have hl : Volterra.Formula u (fun t => D (v t)) (fun t => D (SobolevSolution.free ν f t))
      (fun x s => -HartleySpace.stokes (ν * (x - s)) (tensor (v s))) := by
    have w : Weight.polynomial 0 ≤ Weight.polynomial 3 := Weight.polynomial_mono (by decide)
    refine (hv.map D).congr (fun _ _ => rfl) (fun x _ s h => ?_)
    rw [tensor, SobolevSolution.kernel_flux_zero, one_smul, map_neg,
      HartleySpace.stokes_toWeight w (mul_pos hν (sub_pos.mpr h.2))]
  have h₀ : t ∈ Icc 0 u := ⟨ht, htu⟩
  have h₁ : u ∈ Icc 0 u := ⟨ht.trans htu, le_rfl⟩
  rw [hl.eqn h₁, hl.eqn h₀, add_sub_add_comm, coefficient, add_mul]
  apply (norm_add_le ..).trans
  apply add_le_add
  · -- Free cost.
    refine (free_sub hν ht htu f).trans ?_
    have p : 0 ≤ (1 / 4 : ℝ) := by norm_num
    have sub := sub_nonneg.mpr htu
    rw [Real.sqrt_mul hν.le, Real.sqrt_eq_rpow (u - t),
      show (1 / 2 : ℝ) = 1 / 4 + 1 / 4 by norm_num,
      Real.rpow_add_of_nonneg sub p p, ← mul_assoc,
      mul_right_comm _ ((u - t) ^ (1 / 4 : ℝ))]
    have hb := (sub_le_self u ht).trans hu
    have hB := sub.trans hb
    gcongr
  · -- Duhamel cost.
    have hc : 0 ≤ cost ν K := by unfold cost; positivity
    refine duhamel_modulus hc ht htu (hl.integrable h₀) (hl.integrable h₁) ?_ ?_
    · intro s h
      have hsu := h.2.trans_le htu
      rw [← neg_sub', norm_neg]
      exact (stokes_bounds hν hK hsu (hs s ⟨h.1, hsu⟩)).2 _ h.2 htu
    · intro s h
      rw [norm_neg]
      exact (stokes_bounds hν hK h.2 (hs s ⟨ht.trans_lt h.1, h.2⟩)).1

private lemma terminal {E : Type*} [MetricSpace E] [CompleteSpace E]
    {T C : ℝ} (hT : 0 < T) {u : ℝ → E}
    (h : ∀ t ∈ Ico 0 T, ∀ s ∈ Ioo t T,
      dist (u t) (u s) ≤ C * (T - t) ^ (1 / 4 : ℝ)) :
    ∃ v, Tendsto u (𝓝[<] T) (𝓝 v) ∧ ∀ t ∈ Ico 0 T, dist (u t) v ≤ C * (T - t) ^ (1 / 4 : ℝ) := by
  have hc : Cauchy (map u (𝓝[<] T)) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε => ?_⟩
    have hm : Tendsto (fun t => C * (T - t) ^ (1 / 4 : ℝ)) (𝓝[<] T) (𝓝 0) := by
      have l : Continuous (fun t => C * (T - t) ^ (1 / 4 : ℝ)) := by
        fun_prop (disch := positivity)
      simpa only [sub_self, Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0), mul_zero]
        using (l.tendsto T).mono_left (nhdsWithin_le_nhds (s := Iio T))
    obtain ⟨t, ht, he⟩ := ((eventually_mem_set.mpr (Ico_mem_nhdsLT hT)).and
      (hm.eventually (gt_mem_nhds (half_pos hε)))).exists
    refine ⟨Metric.ball (u t) (ε / 2), ?_, fun x hx y hy =>
      (dist_triangle_right x y (u t)).trans_lt
        ((add_lt_add hx hy).trans_eq (add_halves ε))⟩
    exact mem_map.mpr (mem_of_superset (Ioo_mem_nhdsLT ht.2) fun s hs =>
      (dist_comm ..).trans_lt ((h t ht s hs).trans_lt he))
  have hl : Tendsto u (𝓝[<] T) (𝓝 _) := hc.le_nhds_lim
  refine ⟨_, hl, fun t ht => le_of_tendsto (tendsto_const_nhds.dist hl) ?_⟩
  filter_upwards [Ioo_mem_nhdsLT ht.2] using h t ht

/-! ## Tensor cost -/

-- No Hilbert norm on the tensor target needed.
private lemma sob_cost (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ {f : Sobolev 0 E} {A : ℝ}, 0 ≤ A →
      (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ)) ≤ ENNReal.ofReal A →
      ‖f‖ ≤ R * √A := by
  refine ⟨‖hartley (E := E)‖, norm_nonneg _, ?_⟩
  intro f A hA h
  rw [← HartleySpace.norm_coeff, HartleySpace.coeff_H0, ← HartleySpace.hartley_toL2]
  refine (hartley.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_norm, Lp.enorm_def,
    eLpNorm_congr_ae (HartleySpace.toL2_ae f),
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
      f.memLp.aestronglyMeasurable, ENNReal.toReal_ofNat,
    Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg hA (by positivity)]
  exact ENNReal.rpow_le_rpow h (by positivity)

private lemma tensor_cost {ν B : ℝ}
    (hν : 0 < ν) (hB : 0 < B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (S : Sample ν B) (u : ℝ), u < S.T → ∀ s ∈ Ioo 0 u,
      ‖tensor (SobolevSolution.solution ν 1 S.data s)‖ ≤ K * (u - s) ^ (-1 / 4 : ℝ) := by
  obtain ⟨L, hL, weak⟩ := Sample.weak ν B hν hB
  let b := B * (√B + 1)
  let K := 4 * L ^ 3 * b
  have hb : 0 < b := by unfold b; positivity
  have hK : 0 < K := by unfold K; positivity
  obtain ⟨R, hR, hart⟩ := sob_cost (Mat 3 3)
  refine ⟨R * √K, by positivity, ?_⟩
  intro S u hu s hs
  have h : s ∈ Ioo 0 S.T := ⟨hs.1, hs.2.trans hu⟩
  have w := weak S s (Ioo_subset_Ico_self h)
  have hsub := sub_pos.mpr hs.2
  have sup (x : R3) : ‖S.vel s x‖ ≤ b / √(u - s) := by
    apply (S.env.speed s h x).trans
    unfold b
    rw [mul_div_assoc, add_div]
    have le : √(u - s) ≤ √B := Real.sqrt_le_sqrt ((sub_le_self _ hs.1.le).trans
      (hu.le.trans S.env.upper))
    refine mul_le_mul_of_nonneg_left (add_le_add ((one_le_div (by positivity)).mpr le) ?_) hB.le
    gcongr
    exact le_add_of_le_of_nonneg (Real.sqrt_le_sqrt (by gcongr)) (norm_nonneg _)
  have sm : Continuous (S.vel s) :=
    HartleySpace.continuous (by decide : 2 ≤ (Weight.polynomial 3).order) _
  have low := w.low sm.aestronglyMeasurable (p := 4) (by norm_num) (by positivity)
    (Eventually.of_forall sup)
  rw [show (4 : ℝ) - 3 = 1 by norm_num, div_one, Real.rpow_one, ← mul_div_assoc] at low
  have target : R * √K * (u - s) ^ (-1 / 4 : ℝ) = R * √(K / √(u - s)) := by
    rw [Real.sqrt_div hK.le, Real.sqrt_eq_rpow (√(u - s)), Real.sqrt_eq_rpow (u - s),
      ← Real.rpow_mul hsub.le, div_eq_mul_inv (√K), ← Real.rpow_neg hsub.le,
      show -(1 / 2 * (1 / 2) : ℝ) = -1 / 4 by norm_num, mul_assoc]
  rw [target]
  refine hart (by positivity) (le_trans ?_ low)
  refine lintegral_mono fun x => ?_
  unfold tensor Sample.vel
  rw [HartleySpace.coe_toWeight (Weight.polynomial_mono (by decide : 0 ≤ 3)),
    HartleySpace.outer_apply (by decide : 2 ≤ (Weight.polynomial 3).order),
    show (4 : ℝ) = 2 * 2 by norm_num, ENNReal.rpow_mul]
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  rw [← ofReal_norm, ← ofReal_norm, ENNReal.rpow_two, pow_two,
    ← ENNReal.ofReal_mul (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (norm_outer_le _ _)

/-! ## Upper trace -/

/-- Strong trace with upper bound on the rate. -/
public theorem upperTrace
    (ν B : ℝ) (hν : 0 < ν) (hB : 0 < B) :
    ∃ C > (0 : ℝ), ∀ s : Sample ν B,
      ∃ v : Leb 2 R3, Solenoidal v ∧ Tendsto s.l2 (𝓝[<] s.T) (𝓝 v) ∧
        ∀ t ∈ Ico 0 s.T,
          ‖s.l2 t - v‖ ≤ C * (s.T - t) ^ (1 / 4 : ℝ) := by
  obtain ⟨K, hK, tensor_bound⟩ := tensor_cost hν hB
  have hC : 0 < coefficient ν B K := by unfold coefficient cost; positivity
  refine ⟨_, hC, ?_⟩
  intro S
  have life {t : ℝ} (ht : t < S.T) : t < SobolevSolution.lifespan ν 1 S.data :=
    S.life.symm ▸ EReal.coe_lt_coe_iff.mpr ht
  have lwp := SobolevSolution.lwp ℝ (w := Weight.polynomial 3) (by decide) hν 1
  let v t := D (SobolevSolution.solution ν 1 S.data t)
  have step (t) (ht : t ∈ Ico 0 S.T) (u) (hu : u ∈ Ioo t S.T) :
      dist (v t) (v u) ≤ coefficient ν B K * (S.T - t) ^ (1 / 4 : ℝ) := by
    rw [dist_comm, dist_eq_norm]
    refine (increment hν hK ht.1 hu.1.le (hu.2.le.trans S.env.upper)
      S.norm_le (lwp.formula (life hu.2)) (tensor_bound S u hu.2)).trans ?_
    have := sub_pos.mpr hu.1
    have := hu.2
    gcongr
  obtain ⟨z, hz, he⟩ := terminal S.env.time_pos step
  have w : Weight.polynomial 0 ≤ Weight.polynomial 3 := Weight.polynomial_mono (by decide)
  have sol : Solenoidal z := by
    apply (HartleySpace.isClosed_solenoidal ℝ (Weight.polynomial 0)).mem_of_tendsto hz
    filter_upwards [Ioo_mem_nhdsLT S.env.time_pos] with t ht
    unfold v
    rw [HartleySpace.coe_toWeight w]
    exact lwp.solenoidal S.sol ht.1.le (life ht.2)
  have eq : S.l2 = fun t => (v t).toL2 := funext fun _ => (HartleySpace.toL2_toWeight w _).symm
  rw [eq]
  refine ⟨z.toL2, sol.congr (HartleySpace.toL2_ae z).symm,
    (HartleySpace.toL2.continuous.tendsto z).comp hz, ?_⟩
  intro t ht
  rw [← map_sub, HartleySpace.toL2_norm, ← dist_eq_norm]
  exact he t ht

end TerminalTrace.Trace

end

end OAI.MathematicalPhysics.NavierStokes
