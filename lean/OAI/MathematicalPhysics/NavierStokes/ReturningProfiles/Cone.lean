module

public import OAI.Analysis.HeatKernel.Definition
public import OAI.Analysis.VectorCalculus.Matrix
import OAI.Analysis.HeatKernel.Kernel
import OAI.Analysis.Volterra.Duhamel


open OAI.Analysis
open VectorCalculus
open scoped NormEstimates

open Set Filter _root_.MeasureTheory
open scoped Real

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Cone

open scoped Analysis.VectorCalculus.FastVector Analysis.NormEstimates.FastNormed
noncomputable section

/-- Type I with small zoom tails (formulated so we can absorb the tail radius into B). -/
@[expose] public def Tail (z : R3) (ε B l : ℝ) (v : R3 → R3) : Prop :=
  ∀ y, l * ‖v y‖ ≤ B ∧ (l * ‖v y‖ ≤ ε ∨ ‖y - z‖ * ‖v y‖ ≤ B)

/-- Tail and pointwise Duhamel equation on the terminal interval. -/
public structure Control (z : R3) (T τ ε B : ℝ) (u : ℝ → R3 → R3) : Prop where
  tail : ∀ t ∈ Ioo (T - τ) T, Tail z ε B √(T - t) (u t)
  restart : ∀ t < T, ∀ h > 0, T - τ < t - h → ∀ x,
    u t x = HeatKernel.heat h (u (t - h)) x -
      ∫ r in Ioo 0 h, HeatKernel.stokes (h - r) (fun y => outer (u (t - h + r) y) (u (t - h + r) y)) x

/-!
## Two weighted estimates

Use the weight `d(x) = min(1, |x−z|)`. In the Stokes estimate, a type I speed bound
regularizes the inverse weight at the kernel scale; then the weight transfers
through Stokes convolution by a two-center inequality on the integrand.
-/

section Weight
open Analysis.HeatKernel.KernelOperators

def d (z x : R3) := min 1 ‖x - z‖

lemma d_nonneg (z x) : 0 ≤ d z x := le_min zero_le_one (norm_nonneg _)

def major (C t : ℝ) (x : R3) : ℝ := C / (√t + ‖x‖) ^ 4

variable {C t : ℝ} {z : R3}

lemma major_nonneg (hC : 0 < C) (x : R3) : 0 ≤ major C t x := by
  unfold major; positivity

lemma mass (hC : 0 < C) (ht : 0 < t) :
    Integrable (major C t) ∧ ∫ x, major C t x ≤ C * decayCost 3 4 1 * t ^ (-1 / 2 : ℝ) := by
  have he : Envelope t 1 4 (major C t) C := ⟨ht, hC.le, fun x => by
    rw [Real.norm_of_nonneg (major_nonneg hC _)]
    rw [show ((3 : ℕ) : ℝ) + 1 = 4 by norm_num]
    rw [critical_factor ht, Real.rpow_ofNat]
    exact le_rfl⟩
  simpa only [Real.norm_of_nonneg (major_nonneg hC _), Real.rpow_zero, one_mul,
    sub_zero, zero_sub] using he.integral_moment (le_refl 0) (by norm_num)
      (by unfold major; fun_prop (disch := intro; positivity))

/-- Transfer a weight across the factor `v^2`: off-center we lose
`(d(x) / (√t + d(y)))^2` but gain fourth-power decay by switching
centers in the majorant. -/
lemma transfer {v B : ℝ} {x y : R3} (ht : 0 < t) (hC : 0 < C) (hv : 0 ≤ v)
    (h : (√t + d z y) * v ≤ B) :
    (d z x * v) ^ 2 * major C t (x - y) ≤
      (2 * B) ^ 2 * (major C t (x - y) + major C t (y - z)) := by
  have nx := d_nonneg z x
  rcases le_or_gt (d z x) (2 * d z y) with near | far
  · have hb : d z x * v ≤ 2 * B := calc
      _ ≤ (2 * (√t + d z y)) * v := by gcongr; linarith [Real.sqrt_nonneg t]
      _ ≤ _ := by rw [mul_assoc]; gcongr
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) hb 2)
      (le_add_of_nonneg_right (major_nonneg hC _)) (major_nonneg hC _) (sq_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (major_nonneg hC _)) (sq_nonneg _))
  have dxone : d z x ≤ 1 := min_le_left ..
  have dy : d z y = ‖y - z‖ := min_eq_right (le_of_not_gt (by
    intro high
    rw [show d z y = 1 from min_eq_left high.le] at far
    linarith only [dxone, far]))
  rw [dy] at far h
  have dx : d z x ≤ ‖x - y‖ + ‖y - z‖ :=
    (min_le_right ..).trans (norm_sub_le_norm_sub_add_norm_sub ..)
  have hr : 0 < √t := by positivity
  set S := √t + ‖x - y‖
  set R := √t + ‖y - z‖
  calc
    _ ≤ (2 * S * v) ^ 2 * major C t (x - y) := by
      have := major_nonneg (t := t) hC (x - y)
      gcongr; unfold S; linarith only [dx, hr, far]
    _ = (2 * v) ^ 2 * C / S ^ 2 := by
      change _ * (C / S ^ 4) = _
      field_simp
    _ ≤ (2 * v) ^ 2 * C / R ^ 2 := by gcongr; unfold R S; linarith only [dx, far]
    _ = (2 * (R * v)) ^ 2 * major C t (y - z) := by
      change _ = _ * (C / R ^ 4)
      field_simp
    _ ≤ _ := by have := major_nonneg (t := t) hC (y - z); gcongr

lemma norm_weight_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → R3} {g : α → ℝ} {a : ℝ}
    (ha : 0 ≤ a) (hg : Integrable g μ) (h : ∀ᵐ y ∂μ, a * ‖f y‖ ≤ g y) :
    a * ‖∫ y, f y ∂μ‖ ≤ ∫ y, g y ∂μ := by
  let hh := fun y => a • f y
  simpa only [hh, integral_smul, norm_smul, Real.norm_of_nonneg ha] using
    (norm_integral_le_of_norm_le (f := hh) hg (by simpa [hh, norm_smul, abs_of_nonneg ha] using h))

lemma stokes_weight :
    ∃ K > (0 : ℝ), ∀ {t : ℝ}, 0 < t → ∀ {z : R3} {B : ℝ} {v : R3 → R3},
      (∀ y, (√t + d z y) * ‖v y‖ ≤ B) → ∀ x : R3,
      d z x ^ 2 * ‖HeatKernel.stokes t (fun y => outer (v y) (v y)) x‖ ≤ K * B ^ 2 * t ^ (-1 / 2 : ℝ) := by
  obtain ⟨C, hC, ker⟩ := norm_iteratedPartialDeriv_oseen_le (𝕜 := ℝ) [] 1
  refine ⟨8 * (C * decayCost 3 4 1), mul_pos (by norm_num) (mul_pos hC (decayCost_pos ..)),
    fun {t} ht {z B v} hv x => ?_⟩
  obtain ⟨hi, hm⟩ := mass hC ht
  have hs := hi.comp_sub_left (x - z)
  unfold HeatKernel.stokes
  refine (norm_weight_integral (sq_nonneg _) ((hi.add hs).const_mul ((2 * B) ^ 2))
    (Eventually.of_forall fun y => ?_)).trans ?_ <;> simp only [Pi.add_apply]
  · have ko : ‖HeatKernel.oseen t y‖ ≤ major C t y := by simpa [major] using ker ht (sector_ofReal ht.le) y
    refine (mul_le_mul_of_nonneg_left ((HeatKernel.oseen t y).le_of_opNorm_le ko _) (sq_nonneg _)).trans ?_
    rw [norm_outer, ← sq, mul_left_comm, ← mul_pow, mul_comm]
    simpa only [sub_sub_cancel, sub_right_comm x y z] using
      transfer (x := x) ht hC (norm_nonneg _) (hv (x - y))
  · rw [integral_const_mul, integral_add hi hs, integral_sub_left_eq_self]
    exact (mul_le_mul_of_nonneg_left (add_le_add hm hm) (sq_nonneg _)).trans_eq (by ring)

public lemma Tail.mono {ε B l l' : ℝ} {v : R3 → R3}
    (h : Tail z ε B l v) (hl : l' ≤ l) : Tail z ε B l' v := by
  intro y
  have hs := mul_le_mul_of_nonneg_right hl (norm_nonneg (v y))
  exact ⟨hs.trans (h y).1, (h y).2.imp_left hs.trans⟩

lemma heat_tail :
    ∃ K > (0 : ℝ), ∀ {t : ℝ}, 0 < t → ∀ {z : R3} {ε B : ℝ} {v : R3 → R3},
      0 < ε → 0 < B → Tail z ε B √t v → ∀ x : R3,
      d z x * ‖HeatKernel.heat t v x‖ ≤ d z x * ε / √t + K * B := by
  obtain ⟨K, hK, mom⟩ := integral_norm_iteratedPartialDeriv_gaussianKernel_le (𝕜 := ℝ) (d := 3) [] zero_le_one 1
  refine ⟨1 + K, by positivity, fun {t} ht {z ε B v} he hB hv x => ?_⟩
  obtain ⟨hi, hm⟩ : Integrable (fun y : R3 => ‖y‖ * HeatKernel.gaussianKernel t y) ∧
      ∫ y : R3, ‖y‖ * HeatKernel.gaussianKernel t y ≤ K * √t := by
    simpa [-one_div, abs_of_nonneg (gaussianKernel_nonneg _ _), ← Real.sqrt_eq_rpow] using
      mom (z := t) ht (sector_ofReal ht.le)
  rw [HeatKernel.heat, ite_eq_right ht.ne']
  have h0 := (integrable_gaussianKernel (d := 3) (z := t) ht).const_mul (d z x * ε / √t + B)
  have h1 := hi.const_mul (B / √t)
  have hx := d_nonneg z x
  refine (norm_weight_integral hx (h0.add h1) (Eventually.of_forall fun y => ?_)).trans ?_ <;>
    simp only [Pi.add_apply]
  · change _ * ‖HeatKernel.gaussianKernel t y • v (x - y)‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (gaussianKernel_nonneg _ _), mul_left_comm, mul_comm (HeatKernel.gaussianKernel t y),
      ← mul_assoc _ ‖y‖, ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (gaussianKernel_nonneg _ _)
    rcases hv (x - y) with ⟨hs, lo | loc⟩
    · exact (mul_le_mul_of_nonneg_left ((le_div_iff₀' (by positivity)).mpr lo) hx).trans (by
        rw [← mul_div_assoc, add_assoc]; exact le_add_of_nonneg_right (by positivity))
    · have dd : d z x ≤ ‖x - y - z‖ + ‖y‖ :=
        (min_le_right ..).trans (by simpa [sub_right_comm x y z] using norm_add_le (x - y - z) y)
      refine (mul_le_mul_of_nonneg_right dd (norm_nonneg _)).trans ?_
      rw [add_mul, mul_comm ‖y‖]
      exact add_le_add (loc.trans (le_add_of_nonneg_left (by positivity)))
        (mul_le_mul_of_nonneg_right ((le_div_iff₀' (by positivity)).mpr hs) (norm_nonneg _))
  · rw [integral_add h0 h1, integral_const_mul, integral_const_mul, integral_gaussianKernel ht, mul_one]
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hm (by positivity))).trans_eq
      (by field_simp; ring)

end Weight

/-! ## Bounding weighted speeds -/

def weighted (z : R3) (T : ℝ) (u : ℝ → R3 → R3) (t : ℝ) (x : R3) :=
  (√(T - t) + d z x) * ‖u t x‖

lemma nonlinear :
    ∃ C > (0 : ℝ), ∀ {z : R3} {T τ ε B : ℝ} {u}, Control z T τ ε B u →
      ∀ {t M}, t < T → (∀ s ∈ Ioc (T - τ) t, ∀ y, weighted z T u s y ≤ M) →
      ∀ {h}, 0 < h → T - τ < t - h → ∀ x,
        d z x ^ 2 * ‖u t x - HeatKernel.heat h (u (t - h)) x‖ ≤ C * M ^ 2 * √h := by
  obtain ⟨K, hK, st⟩ := stokes_weight
  refine ⟨2 * K, by positivity, fun {z T τ ε B u} hu {t M} ht hm {h} hh hs x => ?_⟩
  rw [hu.restart t ht h hh hs, sub_right_comm, sub_self, zero_sub, norm_neg]
  have p : -1 < (-1 / 2 : ℝ) := by norm_num
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le hh.le).mp
    (Volterra.majorant_integrable p (K * M ^ 2) 0 h h)
  refine (norm_weight_integral (sq_nonneg _) hi ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    apply st (sub_pos.mpr hr.2)
    intro y
    refine le_trans ?_ (hm (t - h + r) ⟨by linarith [hr.1], by linarith [hr.2]⟩ y)
    unfold weighted
    gcongr 3; linarith
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hh.le,
      Volterra.integral_majorant p, sub_zero, neg_div, Volterra.cost_neg_half]
    ring

lemma crude {z : R3} {T τ ε B : ℝ} {u} (hu : Control z T τ ε B u)
    {t : ℝ} (ht : t ∈ Ioo (T - τ) T) (x : R3) {r : ℝ} (hr : 0 < r) (hs : r ≤ √(T - t)) :
    weighted z T u t x ≤ B + B / r := by
  rw [weighted, add_mul]
  exact add_le_add (hu.tail t ht x).1
    ((mul_le_of_le_one_left (norm_nonneg _) (min_le_left ..)).trans
      ((le_div_iff₀' hr).mpr ((hu.tail t ht).mono hs x).1))

-- If M dominates the previous weighted speeds (and a fixed threshold),
-- the current weighted speed is ≤ M/2 + A.
lemma improve :
    ∃ ε > 0, ∀ τ > 0, ∀ B > 0, ∃ A > (0 : ℝ),
      ∀ {z : R3} {T : ℝ} {u}, Control z T τ ε B u →
      ∀ {t M}, t ∈ Ioo (T - τ) T → A ≤ M →
        (∀ s ∈ Ioc (T - τ) t, ∀ y, weighted z T u s y ≤ M) →
      ∀ x, weighted z T u t x ≤ M / 2 + A := by
  obtain ⟨C, hC, nonlin⟩ := nonlinear
  obtain ⟨K, hK, lin⟩ := heat_tail
  let δ := 1 / (4 * C)
  have hd : 0 < δ := by unfold δ; positivity
  have he : 0 < δ / 4 := by positivity
  refine ⟨_, he, fun τ htau B hB => ?_⟩
  let r := √(τ / 2)
  have hr : 0 < r := by unfold r; positivity
  let A := B + K * B + B / r + δ / r
  have hA : 0 < A := by unfold A; positivity
  refine ⟨A, hA, fun {z T u} hu {t M} ht hM hm x => ?_⟩
  have mp := hA.trans_le hM
  rcases le_or_gt (τ / 2) (T - t) with early | late
  · refine (crude hu ht x hr (Real.sqrt_le_sqrt early)).trans ?_
    unfold A
    linarith only [mp, mul_pos hK hB, div_pos hd hr]
  suffices d z x * ‖u t x‖ ≤ M / 4 + K * B + M / 4 by
    rw [weighted, add_mul]
    unfold A
    linarith only [this, (hu.tail t ht x).1, div_pos hB hr, div_pos hd hr]
  rcases (d_nonneg z x).eq_or_lt with hx | hx
  · rw [← hx, zero_mul]
    positivity
  -- Look back for a fraction of the diffusion time corresponding to
  -- speed M/d(x); A was chosen to make this available.
  let h := (δ * d z x / M) ^ 2
  have hh : 0 < h := by unfold h; positivity
  have sq : √h = δ * d z x / M := Real.sqrt_sq (by positivity)
  have hs : t - h ∈ Ioo (T - τ) T := by
    refine ⟨?_, (sub_lt_self _ hh).trans ht.2⟩
    have : √h ≤ r := by
      rw [sq, div_le_iff₀ mp]
      refine (mul_le_of_le_one_right hd.le (min_le_left ..)).trans ((div_le_iff₀' hr).mp ?_)
      exact (le_add_of_nonneg_left (by positivity)).trans hM
    linarith only [late, (Real.sqrt_le_sqrt_iff (half_pos htau).le).mp this]
  let w := HeatKernel.heat h (u (t - h)) x
  calc
    _ ≤ d z x * (‖w‖ + ‖u t x - w‖) :=
      mul_le_mul_of_nonneg_left (by simpa using norm_add_le w (u t x - w)) hx.le
    _ ≤ _ := by
      rw [mul_add]
      refine add_le_add ?_ ?_
      · refine (lin hh he hB ((hu.tail _ hs).mono
          (Real.sqrt_le_sqrt (by linarith only [ht.2]))) x).trans_eq ?_
        rw [sq]; field_simp
      · rw [← mul_le_mul_iff_right₀ hx, ← mul_assoc, ← pow_two]
        refine (nonlin hu ht.2 hm hh hs.1 x).trans_eq ?_
        rw [sq]; unfold δ; field_simp

/-- Tail estimates imply the cone bound. -/
public theorem bound :
    ∃ ε > 0, ∀ τ > 0, ∀ B > 0, ∃ C > (0 : ℝ),
      ∀ {z : R3} {T : ℝ} {u}, Control z T τ ε B u →
      ∀ t ∈ Ioo (T - τ) T, ∀ x, ‖u t x‖ ≤ C * (1 + 1 / (√(T - t) + ‖x - z‖)) := by
  obtain ⟨ε, he, step⟩ := improve
  refine ⟨ε, he, fun τ htau B hB => ?_⟩
  obtain ⟨A, hA, imp⟩ := step τ htau B hB
  refine ⟨2 * A, by positivity, fun {z T u} hu t ht x => ?_⟩
  have hp := Real.sqrt_pos.mpr (sub_pos.mpr ht.2)
  suffices H : weighted z T u t x ≤ 2 * A by
    unfold weighted d at H
    rw [mul_add, mul_one, mul_one_div]
    rcases min_choice 1 ‖x - z‖ with e | e <;> rw [e] at H
    · exact ((le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_left hp.le)).trans H).trans
        (le_add_of_nonneg_right (by positivity))
    · exact ((le_div_iff₀' (by positivity)).mpr H).trans (le_add_of_nonneg_left (by positivity))
  -- Supremum until current time, including threshold.
  let W := insert A {c | ∃ s ∈ Ioc (T - τ) t, ∃ y, c = weighted z T u s y}
  have a : A ∈ W := mem_insert ..
  have b : BddAbove W := BddAbove.insert A (by
    refine ⟨B + B / √(T - t), ?_⟩
    rintro _ ⟨s, hs, y, rfl⟩
    exact crude hu ⟨hs.1, hs.2.trans_lt ht.2⟩ y hp
      (Real.sqrt_le_sqrt (sub_le_sub_left hs.2 T)))
  have m := le_csSup b a
  have drop : sSup W ≤ sSup W / 2 + A := by
    apply csSup_le ⟨_, a⟩
    rintro _ (rfl | ⟨s, hs, y, rfl⟩)
    · linarith only [m, hA]
    · exact imp hu ⟨hs.1, hs.2.trans_lt ht.2⟩ m
        (fun r hr v => le_csSup b (Or.inr ⟨r, ⟨hr.1, hr.2.trans hs.2⟩, v, rfl⟩)) y
  exact (le_csSup b (Or.inr ⟨t, ⟨ht.1, le_rfl⟩, x, rfl⟩)).trans (by linarith only [drop])

end
end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Cone
