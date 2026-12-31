module

public import OAI.AlgebraicGeometry.Langlands.Stability.Slope
import Mathlib.Analysis.SpecificLimits.Basic

/-! Invert strong-slope polynomial on a disk. -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Stability

open IntermediateField Module

open Polynomial Filter Topology

variable {F : Type} [NormedField F] [IsUltrametricDist F]
    {r : ℝ}

lemma pow_gap {x y : F} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) (n : ℕ) :
    ‖x^(n+1) - y^(n+1)‖ ≤ r^n * ‖x - y‖ := by
  have hr := (norm_nonneg _).trans hx
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ x (n+1),pow_succ y (n+1)]
    apply ntri (y := y^(n+1)*x)
    · rw [← sub_mul,norm_mul,pow_succ r,mul_right_comm (r^n)]
      exact mul_le_mul ih hx (norm_nonneg _) (by positivity)
    · rw [← mul_sub,norm_mul,norm_pow]
      gcongr

variable {K : Type} [NormedField K] [NormedAlgebra K F]

lemma gap {f : K[X]} {b : ℝ} (hb : 0 ≤ b)
    (w : ∀ i, ‖f.coeff (i+1)‖ * r^i ≤ b)
    {x y : F} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖aeval x f - aeval y f‖ ≤ b * ‖x-y‖ := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range,← Finset.sum_sub_distrib]
  apply nsum_le (by positivity)
  intro i _
  cases i with
  | zero =>
    simp only [pow_zero,sub_self,norm_zero]; positivity
  | succ i =>
    rw [← smul_sub,norm_smul]
    apply (mul_le_mul_of_nonneg_left (pow_gap hx hy i) (norm_nonneg _)).trans
    rw [← mul_assoc]
    gcongr
    exact w i

lemma Strong.remainder (hr : 0 ≤ r) {f : K[X]} (hf : Strong r f) :
    ∃ b, 0 ≤ b ∧ b < ‖f.coeff 1‖ ∧ ∀ i,
      ‖(f-C (f.coeff 1)*X).coeff (i+1)‖ * r^i ≤ b := by
  let g := f-C (f.coeff 1)*X
  let w i := ‖g.coeff (i+1)‖ * r^i
  obtain ⟨i,-,t⟩ := Finset.exists_max_image (Finset.range (g.natDegree+1)) w
    ⟨0,Finset.mem_range.mpr (by omega)⟩
  have h : 0 ≤ w i := mul_nonneg (norm_nonneg _) (by positivity)
  refine ⟨w i,h,?_,fun j => ?_⟩
  · have pos := lt_of_le_of_lt (by positivity) (hf 1 le_rfl)
    cases i with
    | zero => simpa [w,g] using pos
    | succ i => simpa [w,g,coeff_X] using hf (i+1) (by omega)
  · change ‖g.coeff _‖ * _ ≤ _
    by_cases lt : j < g.natDegree+1
    · exact t j (Finset.mem_range.mpr lt)
    rw [coeff_eq_zero_of_natDegree_lt (by omega),norm_zero,zero_mul]
    exact h

omit [IsUltrametricDist F] in
lemma eval_mem {A : IntermediateField K F} {x : F} (hx : x ∈ A) (f : K[X]) :
    aeval x f ∈ A := by
  rw [aeval_eq_sum_range]
  exact sum_mem fun i _ => A.toSubalgebra.smul_mem (pow_mem hx i) (f.coeff i)

lemma Strong.lift {f : K[X]} (hf : Strong r f) {x : F} (hx : ‖x‖ ≤ r)
    {A : IntermediateField K F} (closed : IsClosed (A : Set F)) (hy : aeval x f ∈ A) :
    x ∈ A := by
  have hr := (norm_nonneg _).trans hx
  let a := f.coeff 1
  let g := f-C a*X
  obtain ⟨b,hb,h,bd⟩ := hf.remainder hr
  have p : 0 < ‖a‖ := hb.trans_lt h
  let q := b / ‖a‖
  have hq : 0 ≤ q := div_nonneg hb p.le
  have hq' : q < 1 := (div_lt_one p).mpr h
  have approx (n : ℕ) : ∃ z ∈ A, ‖x-z‖ ≤ q^n * r := by
    induction n with
    | zero => exact ⟨0,A.zero_mem, by simpa⟩
    | succ n ih =>
      obtain ⟨z,hz,e⟩ := ih
      have t : ‖z‖ ≤ r := by
        rw [← sub_sub_cancel x z]
        exact nsub hx (e.trans (mul_le_of_le_one_left hr (pow_le_one₀ hq hq'.le)))
      let y := aeval x f - aeval z g
      refine ⟨a⁻¹ • y,A.toSubalgebra.smul_mem (A.sub_mem hy (eval_mem hz _)) _,?_⟩
      rw [← mul_le_mul_iff_right₀ p,← norm_smul, smul_sub, smul_inv_smul₀ (norm_pos_iff.mp p)]
      have eq : a • x - y = aeval z g - aeval x g := by
        unfold y
        have : aeval x g = aeval x f - a • x := by simp [g,Algebra.smul_def]
        rw [this]
        abel
      rw [eq,norm_sub_rev]
      have qa : ‖a‖ * q = b := mul_div_cancel₀ _ p.ne'
      rw [pow_succ',mul_assoc q,← mul_assoc, qa]
      exact (gap hb bd hx t).trans (mul_le_mul_of_nonneg_left e hb)
  apply closed.closure_subset
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨n,hn⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').mul_const r).eventually
    (gt_mem_nhds (by rwa [zero_mul]))).exists (p := fun n => q^n * r < ε)
  obtain ⟨z,hz,e⟩ := approx n
  exact ⟨z,hz,by rw [dist_eq_norm]; exact e.trans_lt hn⟩

end OAI.AlgebraicGeometry.Langlands.Stability
