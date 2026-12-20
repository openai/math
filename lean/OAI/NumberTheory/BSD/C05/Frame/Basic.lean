module
public import OAI.NumberTheory.BSD.C05.Frame.Bench
public import OAI.NumberTheory.BSD.C05.Gauss.Cov
public import OAI.NumberTheory.BSD.C05.Gauss.FrameLaw

/-!
# Basic bench API

Includes positivity of tests and quadraticity of errors in each parameter.
Also continuity and Slow API.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.GFrame
open scoped BSD.GFrame.Studio.Fast

open Paints

lemma Quad.av_base {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    {q : Pair ι → U} (hq : Quad q) :
    av (base ι) q = ∑ i : ι ⊕ ι, q (stdPair i) := by
  obtain ⟨Q, rfl⟩ := hq
  exact av_base_eq_sum Q

section
open MeasureTheory

variable {ι : Type*} [Fintype ι] {Ω : Type*}

section
variable [PseudoMetricSpace Ω] {w f g : Ω → ι → ℝ}

@[fun_prop] lemma slow_wdot (hw : Slow w) (hf : Slow f) (hg : Slow g) :
    Slow fun x => wdot (w x) (f x) (g x) :=
  Slow.sum fun i _ => ((hw.eval i).mul (hf.eval i)).mul (hg.eval i)

@[fun_prop] lemma slow_wnorm (hw : Slow w) (hf : Slow f) :
    Slow fun x => wnorm (w x) (f x) :=
  (slow_wdot hw hf hf).sqrt

end

variable [MeasurableSpace Ω] (μ : Measure Ω) (w : ι → ℝ)

lemma av_wdot_const (f : Ω → ι → ℝ) (v : ι → ℝ) :
    av μ (fun x => wdot w (f x) v) = wdot w (av μ f) v :=
  av_lm₂ μ (wdotBilin w) f v

lemma av_const_wdot (v : ι → ℝ) (f : Ω → ι → ℝ) :
    av μ (fun x => wdot w v (f x)) = wdot w v (av μ f) :=
  av_lm μ (wdotBilin w v) f

variable {μ w} [PseudoMetricSpace Ω] [Tame μ] {f : Ω → ι → ℝ}

lemma wnorm_av_le (hw : 0 ≤ w) (hf : Slow f := by fun_prop) :
    wnorm w (av μ f) ≤ av μ (fun x => wnorm w (f x)) := by
  simp only [← norm_wEuclidean hw, ← av_lm]
  exact norm_av_le ((Slow.lm _).comp hf)

lemma wnorm_av_sq_le [IsProbabilityMeasure μ] (hw : 0 ≤ w) (hf : Slow f := by fun_prop) :
    wnorm w (av μ f) ^ 2 ≤ av μ (fun x => wnorm w (f x) ^ 2) := by
  simp only [← norm_wEuclidean hw, ← av_lm]
  exact norm_av_sq_le ((Slow.lm _).comp hf)

end

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F]

lemma Quad.slow {q : E → F} (hq : Quad q) : Slow q := by
  obtain ⟨Q, rfl⟩ := hq
  exact Slow.quad Q

variable (E)

@[fun_prop] lemma QGrid.slow_coeff (i) : Slow (QGrid.coeff E i) := by
  rcases i with ⟨i,j,_|_⟩ <;> unfold QGrid.coeff <;> fun_prop

end

namespace Bench

variable (B : Bench)

lemma κ_pos (b) : 0 < B.κ b := B.P.k_pos _
lemma κ_le (b) : B.κ b ≤ 1 := B.P.k_le _
lemma κ_true : B.κ true = 1 := B.true_one

lemma quad_test (b) : Quad (B.test b) :=
  (Quad.bilin (B.P.mixB (B.block b)) (B.Z b) (B.Z b)).congr fun _ =>
    B.P.mix_self ..

lemma test_nonneg (b z) : 0 ≤ B.test b z := B.P.probe_nonneg _ _

lemma trace_eq_sum [DecidableEq B.ι] (b) :
    B.trace b = ∑ i : B.ι ⊕ B.ι, B.test b (stdPair i) :=
  (B.quad_test b).av_base

lemma trace_nonneg (b) : 0 ≤ B.trace b := by
  classical
  rw [B.trace_eq_sum]
  exact Finset.sum_nonneg fun _ _ => B.test_nonneg _ _

lemma K_nonneg : 0 ≤ B.K :=
  add_nonneg (B.trace_nonneg _) (B.trace_nonneg _)

lemma lower_trace (b v) :
    wdot B.w (av (base B.ι) (B.r b)) v ≤ B.toStudio.D (B.p v) (B.trace b) := by
  classical
  rw [(B.quad_r b).av_base, wdot_sum_left, B.trace_eq_sum, map_sum]
  exact Finset.sum_le_sum fun _ _ => B.lower ..

lemma lower_K (v) :
    wdot B.w (av (base B.ι) (B.r false)) v +
      wdot B.w (av (base B.ι) (B.r true)) v ≤ B.toStudio.D (B.p v) B.K := by
  rw [K, map_add]
  exact add_le_add (B.lower_trace ..) (B.lower_trace ..)

lemma c_scale (a b : ℝ) (z : Pair B.ι) :
    B.c (a • z.1, b • z.2) = (a*b) • B.c z := by
  simp [c, smul_smul, mul_comm]

lemma quad_c : Quad B.c :=
  Quad.bilin B.cxy (LinearMap.fst ℝ _ (B.ι → ℝ)) (LinearMap.snd ℝ (B.ι → ℝ) _)

lemma av_c : av (base B.ι) B.c = 0 := by
  classical
  rw [B.quad_c.av_base]
  simp only [c, stdPair, Fintype.sum_sum_type, map_zero, Finset.sum_const_zero,
    LinearMap.zero_apply, add_zero]

lemma quad_errR (b) : Quad (B.errR b) :=
  (B.quad_r b).sub B.quad_c

/-- Polar charge as a bilinear map. -/
def cpB : Pair B.ι →ₗ[ℝ] Pair B.ι →ₗ[ℝ] (B.Lane → ℝ) :=
  let D := B.cxy.compl₁₂ (LinearMap.fst ..) (LinearMap.snd ..)
  (2 : ℝ)⁻¹ • (D + D.flip)

lemma cpB_apply (z u) : B.cpB z u = B.cp z u := rfl

lemma cp_comm (z u) : B.cp z u = B.cp u z := by
  rw [cp, cp, add_comm]

lemma cp_self (z) : B.cp z z = B.c z := by
  rw [cp, c, ← two_smul ℝ, inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]

lemma quad_errE_left (b b' u) :
    Quad (fun z => B.errE b b' z u) := by
  simp only [errE, wnorm_sq B.w_nonneg]
  exact ((B.quad_test b).map (B.e.left (B.test b' u)).toLinearMap).sub
    ((B.quad_c.map ((wdotBilin B.w).flip (B.c u))).sub
      ((Quad.bilin (wdotBilin B.w) (B.cpB.flip u) (B.cpB.flip u)).const_mul (B.k b b')))

lemma quad_errE_right (b b' z) :
    Quad (fun u => B.errE b b' z u) := by
  simp only [errE, wnorm_sq B.w_nonneg]
  exact ((B.quad_test b').map (B.e.right (B.test b z)).toLinearMap).sub
    ((B.quad_c.map (wdotBilin B.w (B.c z))).sub
      ((Quad.bilin (wdotBilin B.w) (B.cpB z) (B.cpB z)).const_mul (B.k b b')))

lemma wnorm_le (v) : wnorm B.w v ≤ ‖v‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [wnorm_sq_eq_sum B.w_nonneg]
  calc
    _ ≤ ∑ i, B.w i * ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left ((sq_le_sq.mpr <| by
        simpa using norm_le_pi_norm v i)) (B.w_nonneg i)
    _ = _ := by rw [← Finset.sum_mul, B.w_sum, one_mul]

lemma lipschitzWith_p : LipschitzWith 1 B.p :=
  LipschitzWith.of_dist_le_mul fun v w => (B.dist_p_le v w).trans
    ((B.wnorm_le _).trans (by simp [dist_eq_norm]))

@[fun_prop] lemma continuous_p : Continuous B.p := B.lipschitzWith_p.continuous

@[fun_prop] lemma continuous_c : Continuous B.c := B.quad_c.continuous

@[fun_prop] lemma continuous_r (b) : Continuous (B.r b) := (B.quad_r b).continuous

@[fun_prop] lemma continuous_test (b) : Continuous (B.test b) := (B.quad_test b).continuous

@[fun_prop] lemma continuous_errR (b) : Continuous (B.errR b) := (B.quad_errR b).continuous

section
variable {X : Type*} [TopologicalSpace X] {z u : X → Pair B.ι}

@[fun_prop]
lemma continuous_cp (hz : Continuous z) (hu : Continuous u) :
    Continuous fun x => B.cp (z x) (u x) :=
  continuous_lm₂ B.cpB hz hu

@[fun_prop]
lemma continuous_errE (b b') (hz : Continuous z) (hu : Continuous u) :
    Continuous fun x => B.errE b b' (z x) (u x) := by
  unfold errE
  fun_prop

end

@[fun_prop] lemma slow_p : Slow B.p := Slow.of_lipschitz B.lipschitzWith_p

@[fun_prop] lemma slow_c : Slow B.c := B.quad_c.slow

@[fun_prop] lemma slow_r (b) : Slow (B.r b) := (B.quad_r b).slow

@[fun_prop] lemma slow_test (b) : Slow (B.test b) := (B.quad_test b).slow

@[fun_prop] lemma slow_errR (b) : Slow (B.errR b) := (B.quad_errR b).slow

variable {X : Type*} [PseudoMetricSpace X] {z u : X → Pair B.ι}

@[fun_prop] lemma slow_cp (hz : Slow z) (hu : Slow u) :
    Slow fun x => B.cp (z x) (u x) :=
  Slow.bilin B.cpB hz hu

@[fun_prop] lemma slow_errE (b b') (hz : Slow z) (hu : Slow u) :
    Slow fun x => B.errE b b' (z x) (u x) := by
  unfold errE
  fun_prop

lemma moment_one : B.moment 1 = B.energy := by
  unfold energy
  simp only [wnorm_sq_eq_sum B.w_nonneg]
  rfl

lemma moment_eq (k) :
    B.moment k = ∑ i, B.w i * av (base B.ι) (fun z => B.c z i ^ (2*k)) := by
  simp only [moment, av_sum, av_const_mul]

lemma energy_eq :
    B.energy = ∑ i, B.w i * av (base B.ι) (fun z => B.c z i ^ 2) :=
  B.moment_one.symm.trans (B.moment_eq _)

lemma moment_nonneg (k) : 0 ≤ B.moment k := by
  rw [B.moment_eq]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (B.w_nonneg i)
    (av_nonneg (fun _ => (even_two_mul _).pow_nonneg _) ((B.slow_c.eval i).pow _))

lemma energy_nonneg : 0 ≤ B.energy :=
  B.moment_one ▸ B.moment_nonneg 1

lemma moment_le (k) {R : ℝ} (h : ∀ i, av (base B.ι) (fun z => B.c z i ^ (2*k)) ≤ R) :
    B.moment k ≤ R := by
  rw [B.moment_eq]
  calc
    _ ≤ ∑ i, B.w i * R :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (B.w_nonneg i)
    _ = R := by rw [← Finset.sum_mul, B.w_sum, one_mul]

lemma energy_le {R : ℝ} (h : ∀ i, av (base B.ι) (fun z => B.c z i ^ 2) ≤ R) :
    B.energy ≤ R :=
  B.moment_one ▸ B.moment_le 1 h

lemma energy_sq_le : B.energy ^ 2 ≤ B.moment 2 := by
  rw [B.energy_eq, B.moment_eq]
  refine (even_two.convexOn_pow.map_sum_le (fun i _ => B.w_nonneg i) B.w_sum
    (p := fun i => av (base B.ι) (fun z => B.c z i ^ 2)) (fun _ _ => trivial)).trans ?_
  simp only [smul_eq_mul, pow_mul]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (sq_av_le ((B.slow_c.eval i).pow _)) (B.w_nonneg i)

lemma lower_K_est {δ : ℝ} (h : ∀ b, av (base B.ι) (fun z => wnorm B.w (B.errR b z) ^ 2) ≤ δ)
    (v) :
    -(2 * √δ) * wnorm B.w v ≤ B.toStudio.D (B.p v) B.K := by
  have bound b : -√δ * wnorm B.w v ≤ wdot B.w (av (base B.ι) (B.r b)) v := by
    have e : av (base B.ι) (B.errR b) = av (base B.ι) (B.r b) := by
      unfold errR
      rw [av_sub, B.av_c, sub_zero]
    rw [← e, neg_mul]
    refine neg_le.mp ((neg_le_abs _).trans ((abs_wdot_le B.w_nonneg _ _).trans
      (mul_le_mul_of_nonneg_right ?_ (wnorm_nonneg ..))))
    exact Real.le_sqrt_of_sq_le ((wnorm_av_sq_le B.w_nonneg (B.slow_errR b)).trans (h b))
  rw [two_mul, neg_add, add_mul]
  exact (add_le_add (bound _) (bound _)).trans (B.lower_K v)

end Bench

open MeasureTheory

lemma run_diag_single {ι : Type*} {m} (F : Frame ι m) (i : Fin m) :
    run F (Pi.single i 1, Pi.single i 1) = F i := by
  simp only [run_def, Pi.single_apply, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Prod.mk.eta]

variable {B : ℕ → Bench}
open Filter
open scoped Topology

lemma Approx.errR_base (h : Approx B) (b) :
    Tendsto (fun n => av (base (B n).ι) (fun z =>
      wnorm (B n).w ((B n).errR b z) ^ 2)) atTop (𝓝 0) := by
  refine (h.errR b 1 (Pi.single 0 1, Pi.single 0 1)).congr fun n => ?_
  simp only [run_diag_single]
  exact av_comp (measurePreserving_eval (fun _ : Fin 1 => base (B n).ι) 0)
    (fun z => wnorm (B n).w ((B n).errR b z) ^ 2)

lemma Approx.errE_base (h : Approx B) (b b') :
    Tendsto (fun n => av ((base (B n).ι).prod (base (B n).ι))
      (fun z => |(B n).errE b b' z.1 z.2|)) atTop (𝓝 0) := by
  refine (h.errE b b' 2 (Pi.single 0 1, Pi.single 0 1)
    (Pi.single 1 1, Pi.single 1 1)).congr fun n => ?_
  simp only [run_diag_single]
  exact av_comp (measurePreserving_finTwoArrow (base (B n).ι))
    (fun z => |(B n).errE b b' z.1 z.2|)

end OAI.NumberTheory.BSD.GFrame
