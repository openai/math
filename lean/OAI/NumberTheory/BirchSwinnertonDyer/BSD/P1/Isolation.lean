module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.DivArray
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Demod
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Cesaro
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Irr.Fourier
import Mathlib.Analysis.Convex.Integral
import OAI.NumberTheory.BirchSwinnertonDyer.Bounds


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1

open Common Filter MeasureTheory
open scoped Topology Matrix.Norms.Frobenius NNReal

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

/-- Orbit type, with pre-weight amplitudes a. -/
@[expose] public def Radial (Z : ℝ → Gal(K/ℚ) → DivArray K) (a : DivIndex K → ℂ) : Prop :=
  ∀ t g i, Z t g i =
    (Complex.exp (Complex.I*i.2*t) * (i.weight * a i)) • i.1.matrix (g⁻¹)

namespace Radial

omit [IsGalois ℚ K] in
local instance : CompleteSpace (DivArray K) :=
  inferInstanceAs (CompleteSpace (DivArray.Model K))

variable (Z : ℝ → Gal(K/ℚ) → DivArray K) {a : DivIndex K → ℂ}
  (j : DivIndex K)

private def step (t : ℝ) : DivArray K :=
  (Nat.card Gal(K/ℚ) : ℂ)⁻¹ • ∑ g, demod j.1 j.2 t g • Z t g

private def avg (T : ℝ) := T⁻¹ • ∫ t in (0:ℝ)..T, step Z j t

variable {Z}
variable (c : ∀ g, Continuous (fun t => Z t g))

omit [IsGalois ℚ K] in
include c in
private lemma cont : Continuous (step Z j) := by
  unfold step demod; fun_prop

private def shot (a : DivIndex K → ℂ) (i : DivIndex K) : i.1.Mat :=
  ((i.weight * a i) / i.1.d : ℂ) • 1

open scoped Classical in
private lemma step_apply (h : Radial Z a) (i : DivIndex K) (t : ℝ) :
    step Z j t i =
      Complex.exp (Complex.I * (i.2-j.2 : ℝ) * t) •
        if i.1 = j.1 then shot a i else 0 := by
  have hs : (if i.1 = j.1 then shot a i else 0) =
      (i.weight * a i : ℂ) • i.1.fourier j.1.char := by
    rw [Irr.fourier_char]
    split
    · simp [shot, smul_smul, div_eq_mul_inv]
    · simp
  rw [step, DivArray.csmul_apply, DivArray.sum_apply, hs, Irr.fourier_apply,
    smul_smul, smul_comm _ (Nat.card Gal(K/ℚ) : ℂ)⁻¹]
  congr 1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [DivArray.csmul_apply, h, smul_smul, smul_smul, demod]
  rw [show Complex.I * ↑(i.2-j.2) * t =
    -Complex.I*j.2*t + Complex.I*i.2*t by push_cast; ring, Complex.exp_add]
  congr 1
  ring

open scoped Classical in
include c in
private lemma avg_apply (h : Radial Z a) (i : DivIndex K) (T : ℝ) :
    avg Z j T i =
      (T⁻¹ • ∫ t in (0:ℝ)..T, Complex.exp (Complex.I * (i.2-j.2 : ℝ) * t)) •
        if i.1 = j.1 then shot a i else 0 := by
  rw [avg, DivArray.smul_apply, smul_assoc]
  congr 1
  change (DivArray.evalCLM i) (∫ t in (0:ℝ)..T, step Z j t) = _
  refine ((DivArray.evalCLM i).intervalIntegral_comp_comm (μ := volume)
    ((cont j c).intervalIntegrable 0 T)).symm.trans ?_
  rw [← intervalIntegral.integral_smul_const]
  exact intervalIntegral.integral_congr fun t _ => step_apply j h i t

private lemma phase_bound (w : ℝ) {T : ℝ} (hT : 0 < T) :
    ‖T⁻¹ • ∫ t in (0:ℝ)..T, Complex.exp (Complex.I*w*t)‖ ≤ 1 := by
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hT.le, inv_mul_le_iff₀ hT]
  simpa [abs_of_pos hT] using intervalIntegral.norm_integral_le_of_norm_le_const
    (C := 1) (a := 0) (b := T) (f := fun t => Complex.exp (Complex.I*w*t))
    (fun t _ => by simp [Complex.norm_exp])

private lemma shot_bound (h : Radial Z a) (i : DivIndex K) :
    ‖shot a i‖ ≤ ‖Z 0 1 i‖ := by
  have hd : (1:ℝ) ≤ i.1.d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne i.1.d)
  rw [h]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, inv_one, map_one,
    shot, norm_smul, norm_div, Complex.norm_natCast]
  gcongr; exact div_le_self (norm_nonneg _) hd

open scoped Classical in
include c in
private lemma isolate (h : Radial Z a) :
    ∃ X : DivArray K, (∀ i, X i = if i = j then shot a i else 0) ∧
      Tendsto (avg Z j) atTop (𝓝 X) := by
  refine DivArray.exists_limit (Z 0 1).hasSum_norm.summable ?_ (fun i => ?_)
  · filter_upwards [eventually_gt_atTop 0] with T hT i
    rw [avg_apply j c h]
    split
    · rw [norm_smul]
      refine pow_le_pow_left₀ (by positivity) ?_ _
      exact (mul_le_of_le_one_left (norm_nonneg _) (phase_bound _ hT)).trans (shot_bound h i)
    · simp
  · simp_rw [avg_apply j c h]
    convert! (tendsto_avg_exp (i.2-j.2)).smul_const (if i.1 = j.1 then shot a i else 0) using 2
    by_cases he : i.1 = j.1 <;> simp [Prod.ext_iff, he, sub_eq_zero, apply_ite (· • shot a i)]

include c in
private lemma trivial (h : Radial Z a) (hz : DivIndex.weight (K := K) (1,0) = 0) :
    Tendsto (avg Z (1,0)) atTop (𝓝 0) := by
  obtain ⟨X,hX,ht⟩ := isolate (1,0) c h
  rwa [show X = 0 from DivArray.ext fun i => by
    rw [hX, DivArray.zero_apply]; split
    · rename_i e; subst i; simp [shot,hz]
    · rfl] at ht

private def pair : DivIndex K := (star j.1, -j.2)

variable (Z) in
private abbrev cone := Submodule.span ℝ≥0 (Set.range (Function.uncurry Z))

omit [IsGalois ℚ K] in
private lemma cone_smul {v : DivArray K} (hv : v ∈ cone Z) {a : ℝ} (ha : 0 ≤ a) :
    a • v ∈ cone Z :=
  (cone Z).smul_mem (⟨a, ha⟩ : ℝ≥0) hv

omit [IsGalois ℚ K] in
private lemma combo (t : ℝ) :
    (j.1.d : ℝ) • step Z (1,0) t +
      (1/2 : ℝ) • (step Z j t + step Z (pair j) t) ∈ cone Z := by
  have deq : (Nat.card Gal(K/ℚ) : ℂ)⁻¹ = ↑((Nat.card Gal(K/ℚ) : ℝ)⁻¹) := by push_cast; rfl
  simp only [step, pair, demod_star, demod_one, one_smul, deq, Complex.coe_smul]
  rw [← smul_add, smul_comm _ (Nat.card Gal(K/ℚ) : ℝ)⁻¹,
    smul_comm (1/2 : ℝ), ← smul_add]
  refine cone_smul ?_ (by positivity)
  rw [← Finset.sum_add_distrib, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine (cone Z).sum_mem fun g _ => ?_
  rw [← add_smul, Complex.add_conj, Complex.coe_smul, smul_smul, ← add_smul]
  refine cone_smul (Submodule.subset_span ⟨⟨t,g⟩,rfl⟩) ?_
  have le := (abs_le.mp ((Complex.abs_re_le_norm _).trans (norm_demod j.1 j.2 t g))).1
  linarith

omit [IsGalois ℚ K] in
include c in
private lemma combo_avg {T : ℝ} (hT : 0 < T) :
    (j.1.d : ℝ) • avg Z (1,0) T + (1/2 : ℝ) • (avg Z j T + avg Z (pair j) T) ∈
      closure (cone Z : Set (DivArray K)) := by
  have cv : Convex ℝ (cone Z : Set (DivArray K)) :=
    fun _ hv _ hw _ _ ha hb _ => (cone Z).add_mem (cone_smul hv ha) (cone_smul hw hb)
  have i (k) := (cont k c).intervalIntegrable (μ := volume) 0 T
  have i₁ : IntervalIntegrable (fun t => (j.1.d : ℝ) • step Z (1,0) t) volume 0 T :=
    (continuous_const.smul (cont (1,0) c)).intervalIntegrable ..
  have i₂ : IntervalIntegrable
      (fun t => (1/2 : ℝ) • (step Z j t + step Z (pair j) t)) volume 0 T :=
    (continuous_const.smul ((cont j c).add (cont _ c))).intervalIntegrable ..
  let f := fun t => (j.1.d : ℝ) • step Z (1,0) t +
    (1/2 : ℝ) • (step Z j t + step Z (pair j) t)
  have h : (⨍ t in (0:ℝ)..T, f t) ∈ closure (cone Z : Set (DivArray K)) := by
    rw [Set.uIoc_of_le hT.le]
    exact cv.set_average_mem_closure (by simp [hT]) (by simp) (.of_forall (combo j)) (i₁.add i₂).1
  rw [interval_average_eq, sub_zero] at h
  dsimp only [f] at h
  rwa [intervalIntegral.integral_add i₁ i₂, intervalIntegral.integral_smul,
    intervalIntegral.integral_smul, intervalIntegral.integral_add (i _) (i _), smul_add,
    smul_comm _ (j.1.d : ℝ), smul_comm _ (1/2 : ℝ), smul_add T⁻¹] at h

private lemma shot_value (a : DivIndex K → ℂ) (i : DivIndex K) :
    i.parity * ‖shot a i‖ ^ 2 = i.coeff * ‖a i‖^2 / (2 * i.1.d) := by
  have k : ‖(1 : i.1.Mat)‖ = √(i.1.d) := by
    simpa only [map_one] using norm_matrix i.1 (1 : Gal(K/ℚ))
  rw [shot, norm_smul, norm_div, norm_mul, Complex.norm_natCast, k, Complex.norm_real,
    mul_pow, Real.sq_sqrt (by positivity), div_pow, mul_pow, Real.norm_eq_abs, sq_abs,
    i.weight_sq]
  have hd : (i.1.d : ℝ) ≠ 0 := NeZero.ne _
  calc
    _ = (i.parity * |i.coeff|) * ‖a i‖^2 / (2 * i.1.d) := by field_simp
    _ = _ := by rw [i.parity_abs]

open scoped Classical in
/-- Evaluate on the test limit. If the two coordinates coincide, the
contributions add before taking the square. -/
private lemma q_value (X Y : DivArray K)
    (hx : ∀ i, X i = if i = j then shot a i else 0)
    (hy : ∀ i, Y i = if i = pair j then shot a i else 0)
    (ha : ‖a (pair j)‖ = ‖a j‖) :
    DivArray.q ((1/2 : ℝ) • (X + Y)) =
      j.coeff * ‖a j‖^2 / (4 * j.1.d) * (if j = pair j then 2 else 1) := by
  rw [DivArray.q_smul]
  by_cases he : j = pair j
  · have hq : DivArray.q X = j.parity * ‖shot a j‖^2 :=
      X.hasSum_q.unique ((hasSum_ite_eq j _).congr_fun fun i => by
        rw [hx]; split; · subst i; rfl
        simp)
    have hxy : X = Y := DivArray.ext fun i => by rw [hx, hy, ← he]
    rw [_root_.ite_eq_left he, ← hxy, ← two_smul ℝ, DivArray.q_smul, hq, shot_value]
    ring
  · have hq : DivArray.q (X + Y) = j.parity * ‖shot a j‖^2 +
        (pair j).parity * ‖shot a (pair j)‖^2 := by
      refine (X + Y).hasSum_q.unique
        (((hasSum_ite_eq j _).add (hasSum_ite_eq (pair j) _)).congr_fun fun i => ?_)
      rw [DivArray.add_apply, hx, hy]
      by_cases h : i = j
      · subst i; simp [he]
      by_cases h' : i = pair j
      · subst i; simp [h]
      simp [h,h']
    have hc : (pair j).coeff = j.coeff := by simp [pair, DivIndex.coeff, signedOrder_star]
    have hd : (pair j).1.d = j.1.d := by simp [pair]
    rw [_root_.ite_eq_right he, hq, shot_value, shot_value, hc, hd, ha]
    ring

include c in
/-- Nonnegative character test. -/
public theorem signed_coeff_nonneg (h : Radial Z a)
    (hz : DivIndex.weight (K := K) (1,0) = 0)
    (hpos : closure (Submodule.span ℝ≥0 (Set.range (Function.uncurry Z)) : Set (DivArray K)) ⊆
      {Y | 0 ≤ DivArray.q Y})
    (ha : ‖a (star j.1, -j.2)‖ = ‖a j‖)
    (hj : a j ≠ 0) : 0 ≤ j.coeff := by
  obtain ⟨X,hX,hx⟩ := isolate j c h
  obtain ⟨Y,hY,hy⟩ := isolate (pair j) c h
  have ht := ((trivial c h hz).const_smul (j.1.d : ℝ)).add
    ((hx.add hy).const_smul (1/2 : ℝ))
  rw [smul_zero, zero_add] at ht
  have hq : 0 ≤ DivArray.q ((1/2 : ℝ) • (X + Y)) :=
    hpos (isClosed_closure.mem_of_tendsto ht
      ((eventually_gt_atTop 0).mono fun T hT => combo_avg j c hT))
  by_contra! hn
  rw [q_value j X Y hX hY ha] at hq
  have hd : 0 < (j.1.d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
  exact hq.not_gt (mul_neg_of_neg_of_pos
    (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hn (by positivity)) (by positivity))
    (by split <;> norm_num))

end Radial
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
