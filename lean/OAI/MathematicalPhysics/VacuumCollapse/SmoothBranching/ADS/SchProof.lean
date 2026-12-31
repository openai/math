module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonSchAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonSchSTFT
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Rapid decrease toolkit

Provider for `SchAPI`.

* Product estimates (including weighted variants), iteration and change of variables.
* Convergence from pointwise convergence and seminorm bounds.
* Sums, pointwise integration, interchange.
* Operators in one variable at a time with joint bounds.
* Smooth dependence on parameters and recognition criteria for it.
* Square-integral estimates, integration by parts.
* Fourier via transfer from Euclidean space.
* Density via cutoffs and partial mollification for tensor-test extensionality.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.SchProof

set_option autoImplicit false

noncomputable section

section

open MeasureTheory Filter
open scoped ContDiff FastInstances FastInstances.Normed Topology

variable {E F G H I : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup I] [NormedSpace ℝ I]

variable {i n : ℕ}

public theorem nat_le_inf (i : ℕ) : (i : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

/-! ### Product estimates -/

section

variable (B : F →L[ℝ] G →L[ℝ] H) {f : E → F} {g : E → G}

/-- Leibniz with a weight. We allow the two factors to be controlled jointly. -/
public theorem bilin_weight {s : Set E} (hs : IsOpen s)
    (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s)
    {x} (hx : x ∈ s) {W D : ℝ} (hW : 0 ≤ W) (hi : i ≤ n)
    (h : ∀ j ≤ n, ∀ k ≤ n, W * ‖iteratedFDeriv ℝ j f x‖ *
      ‖iteratedFDeriv ℝ k g x‖ ≤ D) :
    W * ‖iteratedFDeriv ℝ i (fun z ↦ B (f z) (g z)) x‖ ≤ 2 ^ n * ‖B‖ * D := by
  have hD : 0 ≤ D := le_trans (by positivity) (h i hi i hi)
  have h0 := B.norm_iteratedFDerivWithin_le_of_bilinear hf hg hs.uniqueDiffOn hx (nat_le_inf i)
  rw [iteratedFDerivWithin_of_isOpen _ hs hx] at h0
  refine (mul_le_mul_of_nonneg_left h0 hW).trans ?_
  rw [mul_left_comm, mul_comm (2 ^ n), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi) hD)
  have e : ∑ j ∈ Finset.range (i+1), (i.choose j : ℝ) = 2 ^ i := by
    exact_mod_cast Nat.sum_range_choose i
  rw [← e, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  rw [iteratedFDerivWithin_of_isOpen _ hs hx, iteratedFDerivWithin_of_isOpen _ hs hx,
    ← mul_assoc, mul_left_comm W, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (h j ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hi) _ ((Nat.sub_le ..).trans hi))
    (Nat.cast_nonneg _)

theorem bilin_smooth (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun x ↦ B (f x) (g x)) :=
  (B.contDiff.comp hf).clm_apply hg

theorem bilin_bound (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) {C D : ℝ}
    (h : ∀ j ≤ n, ∀ k ≤ n, ∀ x, (1 + ‖x‖)^n * ‖iteratedFDeriv ℝ j f x‖ *
      ‖iteratedFDeriv ℝ k g x‖ ≤ C * D) :
    SpBound n (fun x ↦ B (f x) (g x)) (2 ^ n * ‖B‖ * C * D) := by
  rw [mul_assoc]
  exact fun i hi x ↦ bilin_weight B isOpen_univ hf.contDiffOn hg.contDiffOn
    (Set.mem_univ x) (by positivity) hi (fun _ hj _ hk ↦ h _ hj _ hk _)

theorem bilin_temp (hf : ContDiff ℝ ∞ f) (hg : Rapid g) {C : ℝ} {k : ℕ}
    (h : ∀ j ≤ n, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ C * (1 + ‖x‖)^k) :
    SpBound n (fun x ↦ B (f x) (g x)) (2 ^ n * ‖B‖ * C * spn (n+k) g) := by
  refine bilin_bound B hf hg.smooth (fun j hj i hi x ↦ ?_)
  have hC : 0 ≤ C := by
    simpa only [norm_zero, add_zero, one_pow, mul_one] using
      (norm_nonneg _).trans (h _ hj 0)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h _ hj x) (by positivity))
    (norm_nonneg _)).trans ?_
  rw [mul_left_comm _ C, mul_assoc C, ← pow_add]
  exact mul_le_mul_of_nonneg_left (hg.bound _ i (hi.trans (Nat.le_add_right ..)) x) hC

theorem bilin_spn (hf : Rapid f) (hg : Rapid g) (n) :
    spn n (fun x ↦ B (f x) (g x)) ≤ 2 ^ n * ‖B‖ * spn n f * spn n g :=
  (bilin_bound B hf.smooth hg.smooth (fun _ hj _ hk x ↦ mul_le_mul
    (hf.bound _ _ hj x) (hg.norm_iter_le hk x) (norm_nonneg _) (spn_nonneg ..))).spn_le

end

theorem rapOp_of_spBound {T : (E → F) → G → H}
    (hs : ∀ ⦃f⦄, Rapid f → ContDiff ℝ ∞ (T f))
    (ha : ∀ ⦃f g⦄, Rapid f → Rapid g → T (f + g) = T f + T g)
    (hm : ∀ (r : ℝ) ⦃f⦄, Rapid f → T (r • f) = r • T f)
    (hb : ∀ n, ∃ m C, ∀ ⦃f⦄, Rapid f → SpBound n (T f) (C * spn m f)) : RapOp T := by
  refine .of_bound (fun _ hf ↦ ⟨hs hf, fun n ↦ ?_⟩) ha hm (fun n ↦ ?_)
  · obtain ⟨m,C,h⟩ := hb n
    exact ⟨_, h hf⟩
  · obtain ⟨m,C,h⟩ := hb n
    exact ⟨m,C,fun _ hf ↦ (h hf).spn_le⟩

theorem bilin_left (B : F →L[ℝ] G →L[ℝ] H) {f : E → F} (hf : f.HasTemperateGrowth) :
    RapOp fun (g : E → G) x ↦ B (f x) (g x) := by
  refine rapOp_of_spBound (fun _ hg ↦ bilin_smooth B hf.1 hg.smooth)
    (fun _ _ _ _ ↦ funext fun _ ↦ map_add ..)
    (fun _ _ _ ↦ funext fun _ ↦ map_smul ..)
    (fun n ↦ ?_)
  obtain ⟨k,C,_,h⟩ := hf.norm_iteratedFDeriv_le_uniform n
  exact ⟨n+k, _, fun _ hg ↦ bilin_temp B hf.1 hg h⟩

variable {𝕜 : Type} [RCLike 𝕜]

theorem mul_temp_spn {f g : E → 𝕜} (hf : ContDiff ℝ ∞ f) (hg : Rapid g)
    {C : ℝ} {k : ℕ} (h : ∀ j ≤ n, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ C * (1 + ‖x‖)^k) :
    spn n (fun x ↦ f x * g x) ≤ 2 ^ n * C * spn (n+k) g := by
  simpa only [ContinuousLinearMap.opNorm_mul, mul_one] using!
    (bilin_temp (ContinuousLinearMap.mul ℝ 𝕜) hf hg h).spn_le

/-! ### Linear substitutions and tensor products -/

public theorem norm_iter_comp_right {f : F → G} (hf : ContDiff ℝ ∞ f)
    (L : E →L[ℝ] F) (x : E) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (fun y ↦ f (L y)) x‖ ≤ ‖iteratedFDeriv ℝ i f (L x)‖ * ‖L‖^i := by
  change ‖iteratedFDeriv ℝ i (f ∘ L) x‖ ≤ _
  rw [L.iteratedFDeriv_comp_right hf _ (nat_le_inf i)]
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    (iteratedFDeriv ℝ i f (L x)).norm_compContinuousLinearMap_le (fun _ ↦ L)

public theorem norm_iter_comp_le {f : F → G} (hf : ContDiff ℝ ∞ f)
    (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1) (x : E) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (fun y ↦ f (L y)) x‖ ≤ ‖iteratedFDeriv ℝ i f (L x)‖ :=
  (norm_iter_comp_right hf L x i).trans
    (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL))

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
public theorem weight_prod (x : E × F) (n : ℕ) :
    (1 + ‖x‖)^n ≤ (1 + ‖x.1‖)^n * (1 + ‖x.2‖)^n := by
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ n
  rw [Prod.norm_def, add_max]
  exact max_le
    (le_mul_of_one_le_right (by positivity) (by simp))
    (le_mul_of_one_le_left (by positivity) (by simp))

section
open ContinuousLinearMap

variable (B : F →L[ℝ] H →L[ℝ] I) {f : E → F} {g : G → H}

theorem tensor_bound (hf : Rapid f) (hg : Rapid g) (n) :
    SpBound n (fun x : E × G ↦ B (f x.1) (g x.2)) (2 ^ n * ‖B‖ * spn n f * spn n g) := by
  refine bilin_bound B (hf.smooth.comp contDiff_fst) (hg.smooth.comp contDiff_snd)
    (fun i hi j hj x ↦ ?_)
  refine (mul_le_mul (mul_le_mul (weight_prod x n)
    (norm_iter_comp_le hf.smooth (fst ℝ E G) (norm_fst_le ..) x i) (norm_nonneg _) (by positivity))
    (norm_iter_comp_le hg.smooth (snd ℝ E G) (norm_snd_le ..) x j) (norm_nonneg _)
    (by positivity)).trans ?_
  rw [mul_right_comm _ ((1 + ‖x.2‖)^n), mul_assoc]
  exact mul_le_mul (hf.bound _ _ hi x.1) (hg.bound _ _ hj x.2) (by positivity) (spn_nonneg ..)

theorem rapid_tensor (hf : Rapid f) (hg : Rapid g) :
    Rapid (fun x : E × G ↦ B (f x.1) (g x.2)) :=
  ⟨bilin_smooth B (hf.smooth.comp contDiff_fst) (hg.smooth.comp contDiff_snd),
    fun n ↦ ⟨_, tensor_bound B hf hg n⟩⟩

end

/-! ### Phase factors -/

public theorem phase_iter (x : ℝ) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (fun t : ℝ ↦ Complex.exp (Complex.I * t)) x‖ ≤ 1 := by
  let L := Complex.I • Complex.ofRealCLM
  have hL : ‖L‖ ≤ 1 :=
    L.opNorm_le_bound zero_le_one fun r ↦ by
      change ‖Complex.I * r‖ ≤ _
      rw [norm_mul, Complex.norm_I, Complex.norm_real]
  refine (norm_iter_comp_le Complex.contDiff_exp L hL x i).trans
    ((norm_iter_cexp_le i (L x)).trans ?_)
  exact (Complex.norm_exp_I_mul_ofReal x).le

theorem phase_temp : (fun t : ℝ ↦ Complex.exp (Complex.I * t)).HasTemperateGrowth := by
  refine ⟨?_, fun i ↦ ⟨0,1,fun x ↦ by rw [pow_zero, mul_one]; exact phase_iter x i⟩⟩
  exact Complex.contDiff_exp.comp (Complex.I • Complex.ofRealCLM).contDiff

theorem modulate_spn {f : E → ℂ} (hf : Rapid f) (ℓ : E →L[ℝ] ℝ) (n) :
    spn n (fun x ↦ Complex.exp (Complex.I * ℓ x) * f x) ≤
      2 ^ n * max 1 ‖ℓ‖ ^ n * spn n f := by
  refine mul_temp_spn (k := 0) (phase_temp.1.comp ℓ.contDiff) hf (fun i hi x ↦ ?_)
  rw [pow_zero, mul_one]
  refine (norm_iter_comp_right phase_temp.1 ℓ x i).trans
    ((mul_le_of_le_one_left (by positivity) (phase_iter (ℓ x) i)).trans ?_)
  exact (pow_le_pow_left₀ (norm_nonneg _) (le_max_right ..) i).trans
    (pow_le_pow_right₀ (le_max_left ..) hi)

/-! ### Iteration -/

public theorem norm_iter_iter (f : E → F) (i j : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ j (iteratedFDeriv ℝ i f) x‖ = ‖iteratedFDeriv ℝ (j+i) f x‖ := by
  induction i generalizing j with
  | zero =>
    rw [iteratedFDeriv_zero_eq_comp, LinearIsometryEquiv.norm_iteratedFDeriv_comp_left,
      Nat.add_zero]
  | succ i ih =>
    rw [iteratedFDeriv_succ_eq_comp_left, LinearIsometryEquiv.norm_iteratedFDeriv_comp_left,
      norm_iteratedFDeriv_fderiv, ih, Nat.succ_add, ← Nat.add_assoc]

theorem iter_bound {f : E → F} (hf : Rapid f) (i n) :
    SpBound n (iteratedFDeriv ℝ i f) (spn (n+i) f) := by
  intro j hj x
  rw [norm_iter_iter]
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by simp) (Nat.le_add_right n i)) (norm_nonneg _)).trans
      (hf.bound _ _ (Nat.add_le_add_right hj i) x)

theorem iter_op (i : ℕ) : RapOp (fun f : E → F ↦ iteratedFDeriv ℝ i f) :=
  rapOp_of_spBound
    (fun _ hf ↦ hf.smooth.iteratedFDeriv_right (WithTop.coe_le_coe.mpr le_top))
    (fun _ _ hf hg ↦ iteratedFDeriv_add (hf.smooth_nat i) (hg.smooth_nat i))
    (fun _ _ hf ↦ funext fun _ ↦ iteratedFDeriv_const_smul_apply (hf.smooth_nat i).contDiffAt)
    (fun n ↦ ⟨n+i, 1, fun _ hf ↦ by rw [one_mul]; exact iter_bound hf i n⟩)

theorem mul_left {f : E → 𝕜} (hf : f.HasTemperateGrowth) :
    RapOp (fun (g : E → 𝕜) x ↦ f x * g x) :=
  bilin_left (ContinuousLinearMap.mul ℝ 𝕜) hf

open ContinuousLinearMap in
public theorem multiply : SchContract.Multiply where
  bilin hf hg B := (bilin_left B hf.hasTemperateGrowth).rapid hg
  spn_bilin hf hg B := bilin_spn B hf hg
  mul hf hg := (mul_left hf.hasTemperateGrowth).rapid hg
  spn_mul hf hg n := by
    simpa only [opNorm_mul, mul_one] using! bilin_spn (mul ℝ _) hf hg n
  tensor hf hg B := rapid_tensor B hf hg
  spn_tensor hf hg B n := (tensor_bound B hf hg n).spn_le
  tensor_mul hf hg := rapid_tensor (mul ℝ _) hf hg
  spn_tensor_mul hf hg n := by
    simpa only [opNorm_mul, mul_one] using! (tensor_bound (mul ℝ _) hf hg n).spn_le
  rapOp_bilin_left := bilin_left
  rapOp_mul_left := mul_left
  temp_mul hg hf := (mul_left hf).rapid hg
  mul_temp hf hg := by
    simpa only [mul_comm] using (mul_left hg).rapid hf
  spn_temp_bilin hg B _ hf _ _ _ h := (bilin_temp B hf hg h).spn_le
  spn_temp_mul hg hf := mul_temp_spn hf hg
  temp_exp_i hp := phase_temp.comp hp
  modulate hf ℓ := (mul_left (phase_temp.comp ℓ.hasTemperateGrowth)).rapid hf
  spn_modulate := modulate_spn
  iter hf i := (iter_op i).rapid hf
  spn_iter hf i n := (iter_bound hf i n).spn_le
  rapOp_iter := iter_op

/-! ### Composition -/

section
variable {f : E → F} {g : F → G}

/-- A weighted form of the iterated chain estimate. -/
public theorem comp_weight (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {x : E} {D W C : ℝ} (hD : 1 ≤ D) (hW : 0 < W) (hi : i ≤ n)
    (h : ∀ j, 1 ≤ j → j ≤ n → ‖iteratedFDeriv ℝ j f x‖ ≤ D)
    (h' : ∀ j ≤ n, (W * D^n) * ‖iteratedFDeriv ℝ j g (f x)‖ ≤ C) :
    W * ‖iteratedFDeriv ℝ i (fun y ↦ g (f y)) x‖ ≤ n.factorial * C := by
  have hD' : 0 < D := zero_lt_one.trans_le hD
  let c := C / (W * D^n)
  have hW' : 0 < W * D^n := by positivity
  have hc (j : ℕ) (hj : j ≤ i) : ‖iteratedFDeriv ℝ j g (f x)‖ ≤ c :=
    (le_div_iff₀' hW').mpr (h' _ (hj.trans hi))
  have hc' : 0 ≤ c := (norm_nonneg _).trans (hc i le_rfl)
  refine (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_comp_le hg hf (nat_le_inf i) x hc
    (fun _ hj hj' ↦ (h _ hj (hj'.trans hi)).trans (le_self_pow₀ hD (by omega)))) hW.le).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.factorial_le hi)) hc')
    (pow_le_pow_right₀ hD hi) (by positivity) (by positivity)) hW.le).trans ?_
  rw [mul_assoc, mul_left_comm W, mul_comm c, ← mul_assoc W]
  unfold c
  rw [mul_div_cancel₀ _ hW'.ne']

theorem comp_op (hf : f.HasTemperateGrowth)
    (h : ∃ (k : ℕ) (C : ℝ), ∀ x, ‖x‖ ≤ C * (1 + ‖f x‖) ^ k) :
    RapOp (fun (g : F → G) x ↦ g (f x)) := by
  refine rapOp_of_spBound (fun _ hg ↦ hg.smooth.comp hf.1)
    (fun _ _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun n ↦ ?_)
  obtain ⟨k,C,h⟩ := h
  obtain ⟨l,A,_,hA⟩ := hf.norm_iteratedFDeriv_le_uniform n
  let p := n + l*n
  let m := max n (k*p)
  let C' := 1 + |C|
  let A' := max 1 A
  have hC : 0 < C' := by unfold C'; positivity
  have hA' : 1 ≤ A' := le_max_left ..
  have hA0 : 0 < A' := zero_lt_one.trans_le hA'
  refine ⟨m,n.factorial * (A'^n * C'^p),fun g hg i hi x ↦ ?_⟩
  rw [mul_assoc]
  have hx : 1 ≤ 1 + ‖x‖ := by simp
  refine comp_weight hf.1 hg.smooth (one_le_mul_of_one_le_of_one_le hA' (one_le_pow₀ hx))
    (by positivity) hi
    (fun j _ hj ↦ (hA j hj x).trans
      (mul_le_mul_of_nonneg_right (le_max_right 1 A) (by positivity))) (fun j hj ↦ ?_)
  rw [mul_pow, mul_left_comm _ (A' ^ n), ← pow_mul, ← pow_add]
  have hw : 1 ≤ 1 + ‖f x‖ := by simp
  have he : 1 + ‖x‖ ≤ C' * (1 + ‖f x‖) ^ k := by
    unfold C'
    rw [add_mul, one_mul]
    exact add_le_add (one_le_pow₀ hw)
      ((h x).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)))
  have he' := pow_le_pow_left₀ (by positivity) he p
  rw [mul_pow, ← pow_mul] at he'
  have he'' := he'.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hw (le_max_right n _)) (by positivity))
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he'' (by positivity))
    (norm_nonneg _)).trans ?_
  rw [← mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hg.bound m j (hj.trans (le_max_left ..)) (f x)) (by positivity)

end

/-! ### Linear changes and isometries -/

section

variable {C : ℝ} {g : F → G}

theorem pre_bound (hg : Rapid g) (L : E →L[ℝ] F) (h : ∀ x, ‖x‖ ≤ C * ‖L x‖) (n) :
    SpBound n (fun x ↦ g (L x)) (max 1 C ^ n * max 1 ‖L‖ ^ n * spn n g) := by
  intro i hi x
  have h1 : 1 + ‖x‖ ≤ max 1 C * (1 + ‖L x‖) := by
    rw [mul_add, mul_one]
    exact add_le_add (le_max_left ..) ((h x).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _)))
  have h2 := (pow_le_pow_left₀ (norm_nonneg L) (le_max_right 1 _) i).trans
    (pow_le_pow_right₀ (le_max_left ..) hi)
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) h1 n)
    ((norm_iter_comp_right hg.smooth L x i).trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)))
    (norm_nonneg _) (by positivity)).trans ?_
  rw [mul_pow, mul_comm _ (max 1 ‖L‖ ^ n), mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_left (hg.bound n i hi (L x)) (by positivity)

public theorem pre_op (L : E →L[ℝ] F) (h : ∀ x, ‖x‖ ≤ C * ‖L x‖) :
    RapOp (fun (g : F → G) x ↦ g (L x)) :=
  rapOp_of_spBound (fun _ hg ↦ hg.smooth.comp L.contDiff)
    (fun _ _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (fun n ↦ ⟨n, _, fun _ hg ↦ pre_bound hg L h n⟩)

theorem equiv_bound (L : E ≃L[ℝ] F) (x) :
    ‖x‖ ≤ ‖L.symm.toContinuousLinearMap‖ * ‖L.toContinuousLinearMap x‖ :=
  (congrArg norm (L.symm_apply_apply x)).ge.trans (L.symm.toContinuousLinearMap.le_opNorm _)

theorem equiv_op (L : E ≃L[ℝ] F) : RapOp (fun (g : F → G) x ↦ g (L x)) :=
  pre_op _ (equiv_bound L)

public theorem inj_bound [FiniteDimensional ℝ E] {L : E →L[ℝ] F}
    (h : Function.Injective L) : ∃ C, 0 < C ∧ ∀ x, ‖x‖ ≤ C * ‖L x‖ := by
  let e := (LinearEquiv.ofInjective L.toLinearMap h).toContinuousLinearEquiv
  refine ⟨max 1 ‖e.symm.toContinuousLinearMap‖, by positivity, fun x ↦
    (equiv_bound e x).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg (L x))

theorem iso_rapid (hg : Rapid g) (L : E ≃ₗᵢ[ℝ] F) : Rapid (fun x ↦ g (L x)) :=
  (equiv_op L.toContinuousLinearEquiv).rapid hg

public theorem iso_spn (L : E ≃ₗᵢ[ℝ] F) (g : F → G) (n) :
    spn n (g ∘ L) = spn n g := by
  refine congrArg sInf (Set.ext fun D ↦ ?_)
  change SpBound n (g ∘ L) D ↔ SpBound n g D
  refine forall_congr' fun i ↦ forall_congr' fun _ ↦ ?_
  rw [L.surjective.forall (p := fun y ↦ _ * ‖iteratedFDeriv ℝ i g y‖ ≤ D)]
  exact forall_congr' fun x ↦ by
    rw [L.norm_iteratedFDeriv_comp_right, L.norm_map]

end

theorem translate_bound {f : E → F} (hf : Rapid f) (a : E) (n) :
    SpBound n (fun x ↦ f (x - a)) ((1 + ‖a‖)^n * spn n f) := by
  intro i hi x
  simp only [sub_eq_add_neg, iteratedFDeriv_comp_add_right]
  have h : ‖x‖ ≤ ‖a‖ + ‖x + -a‖ :=
    (congrArg norm ((add_assoc ..).symm.trans (add_neg_cancel_comm a x))).ge.trans (norm_add_le ..)
  have h' : 1 + ‖x‖ ≤ (1 + ‖a‖) * (1 + ‖x + -a‖) := by
    rw [mul_add, mul_one, add_assoc]
    refine add_le_add le_rfl (h.trans (add_le_add le_rfl ?_))
    exact le_mul_of_one_le_left (norm_nonneg _) (by simp)
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h' n)
    (norm_nonneg _)).trans ?_
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf.bound n i hi _) (by positivity)

theorem translate_op (a : E) : RapOp (fun (f : E → F) x ↦ f (x - a)) :=
  rapOp_of_spBound (fun _ hf ↦ hf.smooth.comp (contDiff_id.sub contDiff_const))
    (fun _ _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (fun n ↦ ⟨n, _, fun _ hf ↦ translate_bound hf a n⟩)

/-! ### Slice estimates -/

section

variable {f : E × F → G}

public theorem slice_iter (hf : ContDiff ℝ ∞ f) (x : E) (y : F) (i) :
    ‖iteratedFDeriv ℝ i (fun z ↦ f (x,z)) y‖ ≤ ‖iteratedFDeriv ℝ i f (x,y)‖ := by
  let L := ContinuousLinearMap.inr ℝ E F
  have e (z : F) : L z + (x,0) = (x,z) := Prod.ext (zero_add _) (add_zero _)
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun z ↦ by
    change ‖((0:E),z)‖ ≤ _
    rw [one_mul, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]
  have ht : ContDiff ℝ ∞ (fun p ↦ f (p + (x,0))) := hf.comp (contDiff_id.add contDiff_const)
  simpa only [iteratedFDeriv_comp_add_right, e] using norm_iter_comp_le ht L hL y i

public theorem slice_decay (hf : ContDiff ℝ ∞ f) (x : E) (n m) {C : ℝ}
    (h : ∀ i ≤ m, ∀ p, (1 + ‖p‖)^(n+m) * ‖iteratedFDeriv ℝ i f p‖ ≤ C) :
    SpBound m (fun y ↦ f (x,y)) (C / (1 + ‖x‖)^n) := by
  intro i hi y
  apply (le_div_iff₀' (by positivity)).mpr
  rw [← mul_assoc]
  refine (mul_le_mul ?_ (slice_iter hf x y i) (norm_nonneg _) (by positivity)).trans
    (h _ hi (x,y))
  rw [pow_add, Prod.norm_mk]
  exact mul_le_mul
    (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl (le_max_left ..)) _)
    (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl (le_max_right ..)) _)
    (by positivity) (by positivity)

theorem slice_bound_decay (hf : Rapid f) (x : E) (n m) :
    SpBound m (fun y ↦ f (x,y)) (spn (n+m) f / (1 + ‖x‖)^n) :=
  slice_decay hf.smooth x n m (fun _ hi ↦ hf.bound _ _ (hi.trans (Nat.le_add_left ..)))

theorem slice_bound (hf : Rapid f) (x : E) (n) :
    SpBound n (fun y ↦ f (x,y)) (spn n f) := by
  simpa only [zero_add, pow_zero, div_one] using slice_bound_decay hf x 0 n

theorem slice (hf : Rapid f) (x : E) : Rapid (fun y ↦ f (x,y)) :=
  ⟨hf.smooth.comp (contDiff_const.prodMk contDiff_id), fun n ↦ ⟨_, slice_bound hf x n⟩⟩

end

public theorem compose : SchContract.Compose where
  rapOp_comp := comp_op
  rapOp_compCLE := equiv_op
  rapOp_translate := translate_op
  comp_inj hg L h := by
    obtain ⟨C,_,h⟩ := inj_bound h
    exact (pre_op L h).rapid hg
  spn_pre hg L _ h n := (pre_bound hg L h n).spn_le
  compCLE hg L := (equiv_op L).rapid hg
  spn_compCLE hg L n := (pre_bound hg _ (equiv_bound L) n).spn_le
  translate hf a := (translate_op a).rapid hf
  spn_translate hf a n := (translate_bound hf a n).spn_le
  reflect hf := iso_rapid hf (.neg ℝ)
  spn_reflect {E} _ _ {_} _ _ {f} _ := iso_spn (E := E) (.neg ℝ) f
  swap hf := iso_rapid hf (.prodComm ..)
  spn_swap {E} _ _ {F} _ _ {_} _ _ {f} _ := iso_spn (.prodComm ℝ F E) f
  slice := slice
  slice' hf := slice (iso_rapid hf (.prodComm ..))
  spn_slice hf x n := (slice_bound hf x n).spn_le
  spn_slice_decay hf x n m :=
    (le_div_iff₀' (by positivity)).mp (slice_bound_decay hf x n m).spn_le

/-! ## Compactness in the rapid topology

Pointwise convergence under (eventual) bounds in each rapid seminorm implies rapid
convergence; no finite-dimensionality of the target needed. First upgrade to uniform
using equicontinuity and decay. Then pass to the derivative by finite differences.
-/

section
variable {f : E → F} {C : ℝ}

public theorem lip (hf : Rapid f) (h : spn 1 f ≤ C) (x y : E) :
    ‖f x - f y‖ ≤ C * ‖x - y‖ :=
  (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ hf.differentiable z)
    (fun z _ ↦ (hf.fderiv.norm_le 0 z).trans ((hf.spn_fderiv 0).trans h))
    (Set.mem_univ y) (Set.mem_univ x)

public theorem remainder (hf : Rapid f) (h : spn 2 f ≤ C) (x v : E) :
    ‖f (x+v) - f x - fderiv ℝ f x v‖ ≤ C * ‖v‖ * ‖v‖ := by
  have hv : x + v ∈ Metric.closedBall x ‖v‖ := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
  have hd := (convex_closedBall x ‖v‖).norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ ↦ hf.differentiable z)
    (fun z hz ↦ (lip hf.fderiv ((hf.spn_fderiv 1).trans h) z x).trans
      (mul_le_mul_of_nonneg_left
        ((dist_eq_norm z x).ge.trans hz) ((spn_nonneg ..).trans h)))
    (Metric.mem_closedBall_self (norm_nonneg v)) hv
  rwa [add_sub_cancel_left] at hd

theorem finite_diff (hf : Rapid f) (h : spn 2 f ≤ C) (x : E)
    {t δ : ℝ} (ht : 0 < t) (hδ : C * t ≤ δ)
    (hs : ∀ z, ‖f z‖ ≤ δ * t) :
    ‖fderiv ℝ f x‖ ≤ δ + δ + δ := by
  have hδ' : 0 ≤ δ := (mul_nonneg ((spn_nonneg ..).trans h) ht.le).trans hδ
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) (fun v hv ↦ ?_)
  have hk : ‖t • v‖ = t := by rw [norm_smul, hv, mul_one, Real.norm_of_nonneg ht.le]
  have he := remainder hf h x (t • v)
  rw [hk] at he
  apply (mul_le_mul_iff_left₀ ht).mp
  rw [mul_comm _ t, ← Real.norm_of_nonneg ht.le, ← norm_smul, ← map_smul,
    Real.norm_of_nonneg ht.le, add_mul, add_mul]
  exact (norm_le_insert _ _).trans (add_le_add
    ((norm_sub_le ..).trans (add_le_add (hs _) (hs _)))
    (he.trans (mul_le_mul_of_nonneg_right hδ ht.le)))

end

variable {J : Type} {f : J → E → F} {l : Filter J} {g : E → F}

structure Pointwise (f : J → E → F) (l : Filter J) (g : E → F) : Prop where
  rapid : ∀ᶠ i in l, Rapid (f i)
  bounds (n : ℕ) : ∃ C, ∀ᶠ i in l, spn n (f i) ≤ C
  tends (x : E) : Tendsto (fun i ↦ f i x) l (𝓝 (g x))

namespace Pointwise

theorem nice (h : Pointwise f l g) (n) :
    ∃ C, 0 < C ∧ ∀ᶠ i in l, Rapid (f i) ∧ spn n (f i) ≤ C := by
  obtain ⟨C,hC⟩ := h.bounds n
  refine ⟨max 1 C, by positivity, h.rapid.and (hC.mono ?_)⟩
  exact fun _ hi ↦ hi.trans (le_max_right ..)

variable [l.NeBot] {ε : ℝ}

theorem on_compact (h : Pointwise f l g) (hε : 0 < ε) {s : Set E} (hs : IsCompact s) :
    ∀ᶠ i in l, ∀ x ∈ s, ‖f i x - g x‖ ≤ ε := by
  obtain ⟨C,hC,hb⟩ := h.nice 1
  have hg (x y : E) : ‖g x - g y‖ ≤ C * ‖x - y‖ :=
    le_of_tendsto ((h.tends x).sub (h.tends y)).norm
      (hb.mono fun i hi ↦ lip hi.1 hi.2 x y)
  obtain ⟨t,_,ht,hcov⟩ := hs.finite_cover_balls (by positivity : 0 < (ε/3)/C)
  have h1 : ∀ᶠ i in l, ∀ y ∈ t, dist (f i y) (g y) < ε/3 :=
    ht.eventually_all.mpr fun y _ ↦ Metric.tendsto_nhds.mp (h.tends y) _ (by positivity)
  filter_upwards [hb, h1] with i hi hi' x hx
  obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp (hcov hx)
  rw [Metric.mem_ball, dist_eq_norm, lt_div_iff₀' hC] at hxy
  rw [← dist_eq_norm]
  refine (dist_triangle4 _ (f i y) (g y) _).trans ?_
  conv_rhs => rw [← add_thirds ε]
  refine add_le_add (add_le_add ?_ (hi' y hy).le) ?_
  · rw [dist_eq_norm]
    exact (lip hi.1 hi.2 x y).trans hxy.le
  · rw [dist_comm, dist_eq_norm]
    exact (hg x y).trans hxy.le

variable [FiniteDimensional ℝ E]

theorem uniform (h : Pointwise f l g) (hε : 0 < ε) (n : ℕ) :
    ∀ᶠ i in l, ∀ x, (1 + ‖x‖)^n * ‖f i x - g x‖ ≤ ε := by
  obtain ⟨C,hC,hb⟩ := h.nice (n+1)
  let R := (C+C) / ε
  have hR : 0 < R := by unfold R; positivity
  have hg (x : E) : (1 + ‖x‖)^(n+1) * ‖g x‖ ≤ C :=
    le_of_tendsto ((h.tends x).norm.const_mul _)
      (hb.mono fun i hi ↦ (hi.1.norm_bound _ x).trans hi.2)
  filter_upwards [hb, h.on_compact (by positivity : 0 < ε / (1+R)^n) (isCompact_closedBall 0 R)]
    with i hi hsmall x
  rcases le_total ‖x‖ R with hx|hx
  · have hi' := (le_div_iff₀' (by positivity)).mp
      (hsmall x (by rwa [Metric.mem_closedBall, dist_zero_right]))
    exact (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl hx) n) (norm_nonneg _)).trans hi'
  · refine (mul_le_mul_iff_right₀ (by positivity : 0 < 1 + ‖x‖)).mp ?_
    rw [← mul_assoc, ← pow_succ']
    refine (mul_le_mul_of_nonneg_left (norm_sub_le ..) (by positivity)).trans ?_
    rw [mul_add]
    exact (add_le_add ((hi.1.norm_bound _ x).trans hi.2) (hg x)).trans
      ((div_le_iff₀ hε).mp (hx.trans (le_add_of_nonneg_left zero_le_one)))

theorem plain (h : Pointwise f l g) (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ x, ‖f i x - g x‖ ≤ ε := by
  simpa only [pow_zero, one_mul] using h.uniform hε 0

theorem cauchy (h : Pointwise f l g) (x : E) :
    Cauchy (map (fun i ↦ fderiv ℝ (f i) x) l) := by
  obtain ⟨C,hC,hb⟩ := h.nice 2
  rw [cauchy_map_iff]
  refine ⟨inferInstance, Metric.uniformity_basis_dist.tendsto_right_iff.mpr
    (fun ε hε ↦ ?_)⟩
  obtain ⟨r,hr,hr'⟩ := exists_between hε
  let δ := r/3
  let t := δ / (C+C)
  have ht : 0 < t := by unfold t δ; positivity
  have he := hb.and (h.plain (by unfold δ; positivity : 0 < (δ*t)/2))
  filter_upwards [tendsto_fst.eventually he, tendsto_snd.eventually he] with p hi hj
  rw [dist_eq_norm, ← fderiv_sub (hi.1.1.differentiable x) (hj.1.1.differentiable x)]
  have hδ : (C+C)*t ≤ δ := (mul_div_cancel₀ _ (by positivity)).le
  refine lt_of_le_of_lt (finite_diff (hi.1.1.sub hj.1.1)
    ((hi.1.1.spn_sub hj.1.1 2).trans (add_le_add hi.1.2 hj.1.2)) x ht hδ (fun z ↦ ?_)) ?_
  · refine (norm_sub_le_norm_sub_add_norm_sub _ (g z) _).trans ?_
    rw [norm_sub_rev (g z)]
    exact (add_le_add (hi.2 z) (hj.2 z)).trans (add_halves _).le
  · exact lt_of_eq_of_lt (add_thirds _) hr'

variable [CompleteSpace F]

theorem diff (h : Pointwise f l g) (x : E) :
    DifferentiableAt ℝ g x ∧
      Tendsto (fun i ↦ fderiv ℝ (f i) x) l (𝓝 (fderiv ℝ g x)) := by
  obtain ⟨L,hL⟩ := cauchy_iff_exists_le_nhds.mp (h.cauchy x)
  obtain ⟨C,hC,hb⟩ := h.nice 2
  suffices hd : HasFDerivAt g L x from
    ⟨hd.differentiableAt, by rw [hd.fderiv]; exact hL⟩
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds (0:E) (div_pos hε hC)] with v hv
  rw [Metric.mem_ball, dist_zero_right, lt_div_iff₀' hC] at hv
  have he : Tendsto (fun i ↦ fderiv ℝ (f i) x v) l (𝓝 (L v)) :=
    (ContinuousLinearMap.apply ℝ F v).continuous.continuousAt.tendsto.comp hL
  exact (le_of_tendsto (((h.tends (x+v)).sub (h.tends x)).sub he).norm
    (hb.mono (fun i hi ↦ remainder hi.1 hi.2 x v))).trans
      (mul_le_mul_of_nonneg_right hv.le (norm_nonneg v))

theorem diff_pointwise (h : Pointwise f l g) :
    Pointwise (fun i ↦ fderiv ℝ (f i)) l (fderiv ℝ g) := by
  refine ⟨h.rapid.mono (fun _ hi ↦ hi.fderiv), fun n ↦ ?_, fun x ↦ (h.diff x).2⟩
  obtain ⟨C,_,hb⟩ := h.nice (n+1)
  exact ⟨C, hb.mono fun _ hi ↦ (hi.1.spn_fderiv n).trans hi.2⟩

theorem smooth (h : Pointwise f l g) (n : ℕ) : ContDiff ℝ n g := by
  induction n generalizing F with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun x ↦ (h.diff x).1.continuousAt
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    exact ⟨fun x ↦ (h.diff x).1, by simp, ih h.diff_pointwise⟩

theorem iter_error (h : Pointwise f l g) (hε : 0 < ε) (n j : ℕ) :
    ∀ᶠ i in l, ∀ x, (1 + ‖x‖)^n * ‖iteratedFDeriv ℝ j (f i - g) x‖ ≤ ε := by
  induction j generalizing F with
  | zero =>
    simpa only [norm_iteratedFDeriv_zero, Pi.sub_apply] using h.uniform hε n
  | succ j ih =>
    filter_upwards [h.rapid, ih h.diff_pointwise] with i hi hd x
    have e : fderiv ℝ (f i - g) = fderiv ℝ (f i) - fderiv ℝ g :=
      funext fun y ↦ fderiv_sub (hi.differentiable y) (h.diff y).1
    rw [← norm_iteratedFDeriv_fderiv, e]
    exact hd x

theorem error (h : Pointwise f l g) (hε : 0 < ε) (n : ℕ) :
    ∀ᶠ i in l, SpBound n (f i - g) ε := by
  unfold SpBound
  exact (eventually_all_finite (Set.finite_Iic n)).mpr fun j _ ↦ h.iter_error hε n j

theorem rapLim (h : Pointwise f l g) : RapLim f l g := by
  refine ⟨⟨contDiff_infty.mpr h.smooth, fun n ↦ ?_⟩, h.rapid, fun n ↦ ?_⟩
  · obtain ⟨i,hi,e⟩ := (h.rapid.and (h.error zero_lt_one n)).exists
    refine ⟨spn n (f i) + 1, fun j hj x ↦ ?_⟩
    refine (mul_le_mul_of_nonneg_left
      (norm_le_insert (iteratedFDeriv ℝ j (f i) x) _) (by positivity)).trans ?_
    have he := e j hj x
    rw [iteratedFDeriv_sub (hi.smooth_nat j) (h.smooth j), Pi.sub_apply] at he
    rw [mul_add]
    exact add_le_add (hi.bound n j hj x) he
  · refine tendsto_order.2 ⟨fun _ ha ↦ .of_forall fun _ ↦ ha.trans_le (spn_nonneg ..),
      fun ε hε ↦ ?_⟩
    obtain ⟨δ,hδ,hδε⟩ := exists_between hε
    exact (h.error hδ n).mono fun _ e ↦ e.spn_le.trans_lt hδε

end Pointwise

/-! ### Limit operations -/

theorem not_larger {f g : E → F} (hf : Rapid f) (hg : Rapid g) (n) :
    spn n f - spn n g ≤ spn n (f-g) :=
  sub_le_iff_le_add.mpr (by simpa only [sub_add_cancel] using (hf.sub hg).spn_add hg n)

theorem lim_spn (h : RapLim f l g) (n) :
    Tendsto (fun i ↦ spn n (f i)) l (𝓝 (spn n g)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ (h.tends n)
  filter_upwards [h.eventually] with i hi
  rw [Real.norm_eq_abs]
  refine abs_le'.mpr ⟨not_larger hi h.rapid n, ?_⟩
  rw [neg_sub, spn_sub_comm]
  exact not_larger h.rapid hi n

theorem lim_smul {K : Type} [NormedField K] [NormedSpace K F] [SMulCommClass ℝ K F]
    {a : J → K} {b : K} (h : RapLim f l g) (ha : Tendsto a l (𝓝 b)) :
    RapLim (fun i ↦ a i • f i) l (b • g) := by
  refine ⟨h.rapid.smul _, h.eventually.mono (fun i hi ↦ hi.smul _), fun n ↦ ?_⟩
  have he := (ha.norm.mul (h.tends n)).add
    ((tendsto_iff_norm_sub_tendsto_zero.mp ha).mul_const (spn n g))
  rw [mul_zero, zero_mul, zero_add] at he
  refine squeeze_zero' (.of_forall fun _ ↦ spn_nonneg ..) ?_ he
  filter_upwards [h.eventually] with i hi
  have d := ((hi.sub h.rapid).smul (a i)).spn_add (h.rapid.smul (a i - b)) n
  rwa [(hi.sub h.rapid).spn_smul, h.rapid.spn_smul, smul_sub, sub_smul,
    sub_add_sub_cancel] at d

theorem lim_eval {x : J → E} {z : E} (h : RapLim f l g) (hx : Tendsto x l (𝓝 z)) :
    Tendsto (fun i ↦ f i (x i)) l (𝓝 (g z)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have he := (h.tends 0).add
    (tendsto_iff_norm_sub_tendsto_zero.mp ((h.rapid.continuous.tendsto z).comp hx))
  rw [zero_add] at he
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ he
  filter_upwards [h.eventually] with i hi
  exact (norm_sub_le_norm_sub_add_norm_sub ..).trans (add_le_add
    ((hi.sub h.rapid).norm_le _ (x i)) le_rfl)

/-! ### Boundedness criterion -/

/-- A homogeneous observable bounded on each bounded sequence is dominated by
one seminorm, by testing a diagonal sequence normalized in increasing seminorms. -/
public theorem bounded_seq {p : (E → F) → ℝ}
    (hm : ∀ (r : ℝ) ⦃f⦄, Rapid f → p (r • f) = ‖r‖ * p f)
    (hb : ∀ u : ℕ → E → F, RapidFam u → ∃ C, ∀ j, p (u j) ≤ C) :
    ∃ m C, ∀ ⦃f⦄, Rapid f → p f ≤ C * spn m f := by
  have hz : p 0 = 0 := by
    simpa only [zero_smul, norm_zero, zero_mul] using hm 0 rapid_zero
  by_contra! h
  have h' (m : ℕ) : ∃ f, Rapid f ∧ spn m f ≤ 1 ∧ (m:ℝ) < p f := by
    obtain ⟨f,hf,hp⟩ := h m m
    have hs : 0 < spn m f := by
      refine lt_of_le_of_ne' (spn_nonneg ..) fun he ↦ ?_
      rw [he, (hf.spn_eq_zero m).mp he, hz, mul_zero] at hp
      exact lt_irrefl _ hp
    refine ⟨_, hf.smul (spn m f)⁻¹, ?_, ?_⟩
    · rw [hf.spn_smul, norm_inv, Real.norm_of_nonneg hs.le, inv_mul_cancel₀ hs.ne']
    · rw [hm _ hf, norm_inv, Real.norm_of_nonneg hs.le, lt_inv_mul_iff₀ hs]
      rwa [mul_comm]
  choose u hu hs hp using h'
  have hfam : RapidFam u := by
    refine ⟨hu, fun n ↦ ?_⟩
    obtain ⟨D,hD⟩ := ((Set.finite_Iio n).image (fun m ↦ spn n (u m))).bddAbove
    refine ⟨max D 1, fun m ↦ ?_⟩
    rcases lt_or_ge m n with hlt|hle
    · exact (hD ⟨m,hlt,rfl⟩).trans (le_max_left ..)
    · exact ((hu m).spn_mono hle).trans ((hs m).trans (le_max_right ..))
  obtain ⟨C,hC⟩ := hb u hfam
  obtain ⟨m,hm⟩ := exists_nat_gt C
  exact (hm.trans (hp m)).not_ge (hC m)

theorem op_of_seq {T : (E → F) → G → H}
    (ha : ∀ ⦃f g⦄, Rapid f → Rapid g → T (f + g) = T f + T g)
    (hm : ∀ (r : ℝ) ⦃f⦄, Rapid f → T (r • f) = r • T f)
    (hb : ∀ u : ℕ → E → F, RapidFam u → RapidFam fun j ↦ T (u j)) : RapOp T := by
  have hr : ∀ ⦃f⦄, Rapid f → Rapid (T f) := fun _ hf ↦ (hb _ (RapidFam.const hf)).rapid 0
  exact .of_bound hr ha hm fun n ↦ bounded_seq (p := fun f ↦ spn n (T f))
    (fun r _ hf ↦ by rw [hm r hf, (hr hf).spn_smul]) (fun u hu ↦ (hb u hu).bounded n)

public theorem limits : SchContract.Limits where
  of_bounded hr hb h := Pointwise.rapLim ⟨hr,hb,h⟩
  tendsto_spn := lim_spn
  bounded h n := ⟨_, (lim_spn h n).eventually (ge_mem_nhds (lt_add_one _))⟩
  smul := lim_smul
  comp h hu := ⟨h.rapid, hu.eventually h.eventually, fun n ↦ (h.tends n).comp hu⟩
  tendsto_eval := lim_eval
  of_bounded_seq := op_of_seq
  rapObs_of_bounded_seq ha hm hb :=
    .of_bound ha hm (bounded_seq (by intro r f hf; rw [hm r hf, norm_smul]) hb)

/-! ## Sums -/

attribute [local instance] limits

section

theorem sum_bound (hf : RapSum f) (n) (s : Finset J) :
    spn n (∑ i ∈ s, f i) ≤ ∑' i, spn n (f i) :=
  (spn_sum (fun i _ ↦ hf.rapid i) n).trans
    ((hf.spn_sum n).sum_le_tsum s (fun _ _ ↦ spn_nonneg ..))

variable [FiniteDimensional ℝ E] [CompleteSpace F]

theorem sum_lim (hf : RapSum f) :
    RapLim (fun s : Finset J ↦ ∑ i ∈ s, f i) atTop (fun x ↦ ∑' i, f i x) := by
  refine .of_bounded (.of_forall fun _ ↦ rapid_sum (fun i _ ↦ hf.rapid i))
    (fun n ↦ ⟨_, .of_forall (sum_bound hf n)⟩) (fun x ↦ ?_)
  simp only [Finset.sum_apply]
  exact ((hf.spn_sum 0).of_norm_bounded (fun i ↦ (hf.rapid i).norm_le _ x)).hasSum

theorem obs_sum {T : (E → F) → G} (hT : RapObs T) (hf : RapSum f) :
    HasSum (fun i ↦ T (f i)) (T fun x ↦ ∑' i, f i x) :=
  (hT.lim (sum_lim hf)).congr (fun _ ↦ hT.sum (fun i _ ↦ hf.rapid i))

end

theorem map_rapSum {T : (E → F) → G → H} (hT : RapOp T) (hf : RapSum f) :
    RapSum fun i ↦ T (f i) := by
  refine ⟨fun i ↦ hT.rapid (hf.rapid i), fun n ↦ ?_⟩
  obtain ⟨m,C,_,h⟩ := hT.bound n
  refine ((hf.spn_sum m).mul_left C).of_norm_bounded fun i ↦ ?_
  rw [Real.norm_of_nonneg (spn_nonneg ..)]
  exact h (hf.rapid i)

public theorem sums : SchContract.Sums where
  lim := sum_lim
  rapid_tsum hf := (sum_lim hf).rapid
  spn_tsum hf n := le_of_tendsto ((sum_lim hf).tendsto_spn n) (.of_forall (sum_bound hf n))
  hasSum := obs_sum
  tsum hT hf := funext fun y ↦ (obs_sum ((rapObs_eval y).comp hT) hf).tsum_eq.symm
  rapSum := map_rapSum

/-! ## Integrals

We only integrate with the Bochner integral in normed spaces. Our goal is a criterion
to integrate pointwise with rapid result, seminorm bounds, and interchange with continuous
linear functionals.

First, measurability: track a rapid function by countably many evaluations and
upper bounds for each seminorm. This countable data is measurable by assumption,
and rapid functions can be reconstructed from it **continuously** by the convergence
criterion. Thus continuous functionals (such as seminorms) also give measurable outputs.

For interchange itself we use convexity. In the (large) product tracking *all*
point values, seminorm bounds, and values of a chosen functional, tuples consistent
with a rapid function form a closed convex cone, again by the convergence criterion.
So if we Bochner integrate in each coordinate, the integrals are still consistent with
one rapid function.
-/

variable [MeasurableSpace J] {μ : Measure J}

omit [NormedSpace ℝ F] in
theorem aeMeas_pi {a : J → ℕ → F} (ha : ∀ n, AEStronglyMeasurable (fun i ↦ a i n) μ) :
    AEStronglyMeasurable a μ := by
  let b : ℕ → J → ℕ → F := fun n ↦ ∑ k ∈ Finset.range n, fun i ↦ Pi.single k (a i k)
  refine aestronglyMeasurable_of_tendsto_ae (f := b) atTop
    (fun n ↦ Finset.aestronglyMeasurable_sum _ fun k _ ↦
      (continuous_single k).comp_aestronglyMeasurable (ha k))
    (.of_forall fun i ↦ tendsto_pi_nhds.mpr fun k ↦ tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop k] with n hn
  simp [b, Finset.sum_apply, Pi.single_apply, hn]

section

open TopologicalSpace

variable (E F) in
structure Track where
  val : E → F
  costs : ℕ → ℝ
  rapid : Rapid val
  bound (n : ℕ) : spn n val ≤ costs n

namespace Track

variable [FiniteDimensional ℝ E]

def encode (u : Track E F) : ℕ → F × ℝ :=
  fun n ↦ (u.val (denseSeq E n), u.costs n)

instance : TopologicalSpace (Track E F) := induced encode inferInstance

theorem embedding : Topology.IsEmbedding (encode (E := E) (F := F)) := by
  refine ⟨⟨rfl⟩, ?_⟩
  rintro ⟨u,b,hu,_⟩ ⟨v,c,hv,_⟩ e
  have h₁ : u = v :=
    (denseRange_denseSeq E).equalizer hu.continuous hv.continuous
      (funext fun n ↦ congrArg Prod.fst (congrFun e n))
  have h₂ : b = c := funext fun n ↦ congrArg Prod.snd (congrFun e n)
  subst v; subst c; rfl

instance : MetrizableSpace (Track E F) := embedding.metrizableSpace

theorem sample (u : Track E F) (n) :
    Tendsto (fun v ↦ v.encode n) (𝓝 u) (𝓝 (u.encode n)) :=
  tendsto_pi_nhds.mp (embedding.continuous.tendsto u) n

theorem costs_near (u : Track E F) (n) :
    ∃ C, 0 < C ∧ ∀ᶠ v in 𝓝 u, spn n v.val ≤ C := by
  have h₀ := (spn_nonneg ..).trans (u.bound n)
  refine ⟨u.costs n + 1, by positivity, ?_⟩
  filter_upwards [(sample u n).snd_nhds.eventually (ge_mem_nhds (lt_add_one _))]
    with v hv using (v.bound n).trans hv

theorem eval (u : Track E F) (x : E) :
    Tendsto (fun v ↦ v.val x) (𝓝 u) (𝓝 (u.val x)) := by
  obtain ⟨C,hC,h⟩ := costs_near u 1
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨n,hn⟩ := (denseRange_denseSeq E).exists_dist_lt x (by positivity : 0 < (ε/3)/C)
  rw [dist_eq_norm, lt_div_iff₀' hC] at hn
  filter_upwards [h, Metric.tendsto_nhds.mp (sample u n).fst_nhds (ε/3) (by positivity)]
    with v hv he
  refine lt_of_le_of_lt (dist_triangle4 _ (v.val (denseSeq E n)) (u.val (denseSeq E n)) _) ?_
  conv_rhs => rw [← add_thirds ε]
  apply add_lt_add
  · refine add_lt_add ?_ he
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (lip v.rapid hv ..) hn
  · rw [dist_comm, dist_eq_norm]
    exact lt_of_le_of_lt (lip u.rapid h.self_of_nhds ..) hn

theorem lim [CompleteSpace F] (u : Track E F) :
    RapLim val (𝓝 u) u.val := by
  refine .of_bounded (.of_forall rapid) (fun n ↦ ?_) (eval u)
  obtain ⟨C,_,h⟩ := costs_near u n
  exact ⟨C,h⟩

omit [NormedSpace ℝ G] in
theorem aeMeas {p : (E → F) → G}
    (hp : Continuous (fun u : Track E F ↦ p u.val)) (hf : RapInt f μ) :
    AEStronglyMeasurable (fun i ↦ p (f i)) μ := by
  classical
  choose b hb h using hf.bound
  let good i := Rapid (f i) ∧ ∀ n, spn n (f i) ≤ b n i
  have hg : ∀ᵐ i ∂μ, good i := hf.rapid.and (ae_all_iff.mpr h)
  let u : J → Track E F := fun i ↦ if hi : good i then ⟨f i, _, hi.1, hi.2⟩
    else ⟨0, 0, rapid_zero, fun n ↦ (spn_zero n).le⟩
  have hu : AEStronglyMeasurable u μ := by
    refine embedding.aestronglyMeasurable_comp_iff.mp (aeMeas_pi fun n ↦ ?_)
    refine ((hf.meas (denseSeq E n)).prodMk (hb n).aestronglyMeasurable).congr ?_
    filter_upwards [hg] with i hi
    unfold u
    rw [dite_eq_left hi]
    rfl
  refine (hp.comp_aestronglyMeasurable hu).congr ?_
  filter_upwards [hg] with i hi
  unfold u
  rw [dite_eq_left hi]

end Track
end

section

theorem integrable_eval (hf : RapInt f μ) (x : E) :
    Integrable (fun i ↦ f i x) μ := by
  obtain ⟨b,hb,h⟩ := hf.bound 0
  refine hb.mono' (hf.meas x) ?_
  filter_upwards [hf.rapid, h] with i hi hi' using (hi.norm_le 0 x).trans hi'

variable [FiniteDimensional ℝ E] [CompleteSpace F]

theorem integrable_spn (hf : RapInt f μ) (n) : Integrable (fun i ↦ spn n (f i)) μ := by
  obtain ⟨b,hb,h⟩ := hf.bound n
  refine hb.mono' (Track.aeMeas (p := spn n)
    (continuous_iff_continuousAt.mpr fun u ↦ u.lim.tendsto_spn n) hf) ?_
  filter_upwards [h] with i hi
  rwa [Real.norm_of_nonneg (spn_nonneg ..)]

theorem integrable_obs {T : (E → F) → G} (hT : RapObs T) (hf : RapInt f μ) :
    Integrable (fun i ↦ T (f i)) μ := by
  obtain ⟨m,C,_,h⟩ := hT.bound
  exact ((integrable_spn hf m).const_mul C).mono'
    (Track.aeMeas (continuous_iff_continuousAt.mpr fun u ↦ hT.lim u.lim) hf)
    (hf.rapid.mono fun _ hi ↦ h hi)

theorem rapInt_op {T : (E → F) → G → H} (hT : RapOp T) (hf : RapInt f μ) :
    RapInt (fun i ↦ T (f i)) μ := by
  refine ⟨hf.rapid.mono (fun _ hi ↦ hT.rapid hi),
    fun x ↦ (integrable_obs ((rapObs_eval x).comp hT) hf).aestronglyMeasurable, fun n ↦ ?_⟩
  obtain ⟨m,C,_,h⟩ := hT.bound n
  exact ⟨_, (integrable_spn hf m).const_mul C, hf.rapid.mono fun _ hi ↦ h hi⟩

end

/-! ### Weak integral in a product -/

section

variable {X Y : Type}
  [TopologicalSpace X] [AddCommGroup X] [Module ℝ X]
  [TopologicalSpace Y] [AddCommGroup Y] [Module ℝ Y]

def WeakInt (a : J → X) (μ : Measure J) (x : X) : Prop :=
  ∀ L : X →L[ℝ] ℝ, Integrable (fun i ↦ L (a i)) μ ∧ ∫ i, L (a i) ∂μ = L x

namespace WeakInt

theorem of_integrable [CompleteSpace F] {a : J → F} (ha : Integrable a μ) :
    WeakInt a μ (∫ i, a i ∂μ) := fun L ↦
  ⟨L.integrable_comp ha, L.integral_comp_comm ha⟩

open ContinuousLinearMap in
theorem prod {a : J → X} {b : J → Y} {x y}
    (ha : WeakInt a μ x) (hb : WeakInt b μ y) :
    WeakInt (fun i ↦ (a i,b i)) μ (x,y) := by
  intro L
  let L₁ := L.comp (inl ℝ X Y)
  let L₂ := L.comp (inr ℝ X Y)
  have he (x y) : L (x,y) = L₁ x + L₂ y := by
    change _ = L (x,0) + L (0,y)
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  simp only [he]
  obtain ⟨hi,he⟩ := ha L₁
  obtain ⟨hi',he'⟩ := hb L₂
  exact ⟨hi.add hi', (integral_add hi hi').trans (congrArg₂ (·+·) he he')⟩

theorem pi {A : Type} {a : J → A → X} {x : A → X}
    (ha : ∀ z, WeakInt (fun i ↦ a i z) μ (x z)) : WeakInt a μ x := by
  classical
  intro L
  -- A linear form continuous in the product topology depends on finitely many coordinates.
  have hsmall : {v | L v < 1} ∈ 𝓝 0 :=
    (L.continuous.tendsto 0) (gt_mem_nhds (by rw [map_zero]; exact zero_lt_one))
  rw [nhds_pi] at hsmall
  obtain ⟨s,t,ht,h⟩ := mem_pi'.mp hsmall
  have hz (v : A → X) (hv : ∀ z ∈ s, v z = 0) : L v = 0 := by
    have hd : L ((L v)⁻¹ • v) < 1 := by
      apply h
      intro z hz
      rw [Pi.smul_apply, hv z hz, smul_zero]
      exact mem_of_mem_nhds (ht z)
    rw [map_smul, smul_eq_mul] at hd
    by_contra hn
    exact hd.ne (inv_mul_cancel₀ hn)
  let ι := ContinuousLinearMap.single ℝ (fun _ : A ↦ X)
  let L' := fun z ↦ L.comp (ι z)
  have he (v : A → X) : L v = ∑ z ∈ s, L' z (v z) := by
    change _ = ∑ z ∈ s, L (ι z (v z))
    rw [← map_sum, ← sub_eq_zero, ← map_sub]
    refine hz _ (fun z hz ↦ ?_)
    rw [Pi.sub_apply, Finset.sum_apply]
    change v z - ∑ y ∈ s, (Pi.single y (v y) : A → X) z = 0
    simp [Pi.single_apply, hz]
  simp only [he]
  have hi (z) (_ : z ∈ s) := (ha z (L' z)).1
  exact ⟨integrable_finsetSum _ hi, (integral_finsetSum _ hi).trans
    (Finset.sum_congr rfl fun z _ ↦ (ha z (L' z)).2)⟩

theorem mem_cone [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]
    {a : J → X} {x : X} (hx : WeakInt a μ x)
    {s : Set X} (hc : IsClosed s) (hz : 0 ∈ s)
    (hadd : ∀ ⦃y z⦄, y ∈ s → z ∈ s → y + z ∈ s)
    (hsmul : ∀ ⦃c : ℝ⦄ ⦃y⦄, 0 ≤ c → y ∈ s → c • y ∈ s)
    (ha : ∀ᵐ i ∂μ, a i ∈ s) : x ∈ s := by
  by_contra h
  have hv : Convex ℝ s :=
    fun _ hy _ hz _ _ hc hd _ ↦ hadd (hsmul hc hy) (hsmul hd hz)
  obtain ⟨L,r,hx',hL⟩ := geometric_hahn_banach_point_closed hv hc h
  have hr : r < 0 := (hL _ hz).trans_eq (map_zero _)
  refine (hx'.trans hr).not_ge ?_
  rw [← (hx L).2]
  refine integral_nonneg_of_ae (ha.mono fun i hi ↦ ?_)
  by_contra! hn
  have he := hL _ (hsmul (div_pos_of_neg_of_neg hr hn).le hi)
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hn.ne] at he
  exact lt_irrefl r he

end WeakInt

end

/-! ### The consistency cone -/

section
variable {T : (E → F) → G}

def consistent (T : (E → F) → G) : Set ((E → F) × (ℕ → ℝ) × G) :=
  {x | Rapid x.1 ∧ (∀ n, spn n x.1 ≤ x.2.1 n) ∧ T x.1 = x.2.2}

theorem consistent_zero (hT : RapObs T) : 0 ∈ consistent T :=
  ⟨rapid_zero, fun n ↦ (spn_zero n).le, hT.zero⟩

theorem consistent_add (hT : RapObs T) ⦃x y⦄ (hx : x ∈ consistent T) (hy : y ∈ consistent T) :
    x + y ∈ consistent T :=
  ⟨hx.1.add hy.1,
    fun n ↦ (hx.1.spn_add hy.1 n).trans (add_le_add (hx.2.1 n) (hy.2.1 n)),
    (hT.add hx.1 hy.1).trans (congrArg₂ (·+·) hx.2.2 hy.2.2)⟩

theorem consistent_smul (hT : RapObs T) ⦃r : ℝ⦄ ⦃x⦄ (hr : 0 ≤ r) (hx : x ∈ consistent T) :
    r • x ∈ consistent T := by
  refine ⟨hx.1.smul r, fun n ↦ (hx.1.spn_smul r n).le.trans ?_,
    (hT.smul r hx.1).trans (congrArg (r • ·) hx.2.2)⟩
  rw [Real.norm_of_nonneg hr]
  exact mul_le_mul_of_nonneg_left (hx.2.1 n) hr

variable [FiniteDimensional ℝ E] [CompleteSpace F]

theorem consistent_closed (hT : RapObs T) : IsClosed (consistent T) := by
  rw [isClosed_iff_forall_filter]
  intro x u hu he ht
  have he' : ∀ᶠ y in u, y ∈ consistent T := le_principal_iff.mp he
  have ht' : Tendsto (fun y ↦ y) u (𝓝 x) := tendsto_id'.mpr ht
  have hb := tendsto_pi_nhds.mp ht'.snd_nhds.fst_nhds
  have hr : RapLim Prod.fst u x.1 := by
    refine .of_bounded (he'.mono (fun _ h ↦ h.1)) (fun n ↦ ⟨x.2.1 n + 1, ?_⟩)
      (tendsto_pi_nhds.mp ht'.fst_nhds)
    filter_upwards [he', (hb n).eventually (ge_mem_nhds (lt_add_one _))] with y hy hy'
    exact (hy.2.1 n).trans hy'
  exact ⟨hr.rapid,
    fun n ↦ le_of_tendsto_of_tendsto (hr.tendsto_spn n) (hb n)
      (he'.mono fun _ h ↦ h.2.1 n),
    tendsto_nhds_unique_of_eventuallyEq (hT.lim hr) ht'.snd_nhds.snd_nhds
      (he'.mono fun _ h ↦ h.2.2)⟩

theorem consistent_integral [CompleteSpace G] (hT : RapObs T) (hf : RapInt f μ) :
    (fun x ↦ ∫ i, f i x ∂μ, (fun n ↦ ∫ i, spn n (f i) ∂μ), ∫ i, T (f i) ∂μ) ∈ consistent T := by
  refine WeakInt.mem_cone (a := fun i ↦ (f i,(fun n ↦ spn n (f i)),T (f i))) (μ := μ)
    (.prod (.pi (fun x ↦ .of_integrable (integrable_eval hf x)))
      (.prod (.pi (fun n ↦ .of_integrable (integrable_spn hf n)))
        (.of_integrable (integrable_obs hT hf))))
    (consistent_closed hT) (consistent_zero hT) (consistent_add hT) (consistent_smul hT)
    (hf.rapid.mono fun i hi ↦ ⟨hi,fun _ ↦ le_rfl,rfl⟩)

end

public theorem integrals : SchContract.Integral where
  rapid_integral hf := (consistent_integral (rapObs_eval 0) hf).1
  spn_integral hf := (consistent_integral (rapObs_eval 0) hf).2.1
  integrable_spn := integrable_spn
  integrable_apply := integrable_eval
  integrable := integrable_obs
  integral hT hf := (consistent_integral hT hf).2.2
  rapInt := rapInt_op
  integral_apply hT hf :=
    funext fun y ↦ (consistent_integral ((rapObs_eval y).comp hT) hf).2.2

end

/-! ## Partial operations -/

section

open MeasureTheory Filter
open scoped ContDiff FastInstances FastInstances.Normed Topology

variable {E F G H I : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup I] [NormedSpace ℝ I]

attribute [local instance] compose multiply limits

/-! ### Smoothness of slices -/

section
variable {f : E × F → G}

/-- Slicing an x-translation difference. -/
theorem slice_sub_iter (hf : Rapid f) (x x' : E) (y : F) (i) :
    ‖iteratedFDeriv ℝ i (fun z ↦ f (x,z) - f (x',z)) y‖ ≤
      ‖iteratedFDeriv ℝ i f (x,y) - iteratedFDeriv ℝ i f (x',y)‖ := by
  have hs (w : E) : ContDiff ℝ ∞ (fun p ↦ f (p + (w,0))) :=
    hf.smooth.comp (contDiff_id.add contDiff_const)
  have h := slice_iter (f := (fun p ↦ f (p + (x,0))) - (fun p ↦ f (p + (x',0))))
    ((hs x).sub (hs x')) 0 y i
  rw [iteratedFDeriv_sub ((hs x).of_le (nat_le_inf i)) ((hs x').of_le (nat_le_inf i))] at h
  simpa only [Pi.sub_apply, iteratedFDeriv_comp_add_right, Prod.mk_add_mk, zero_add, add_zero]
    using h

theorem slice_sub (hf : Rapid f) (x x' : E) (n) :
    spn n (fun y ↦ f (x,y) - f (x',y)) ≤ ‖x - x'‖ * spn (n+1) f := by
  refine SpBound.spn_le (fun i hi y ↦ ?_)
  refine (mul_le_mul_of_nonneg_left (slice_sub_iter hf x x' y i) (by positivity)).trans ?_
  have hc : Convex ℝ (Set.univ ×ˢ {y} : Set (E × F)) :=
    (convex_univ).prod (convex_singleton y)
  have hmem (z : E) : (z,y) ∈ (Set.univ ×ˢ {y}) := ⟨Set.mem_univ _, rfl⟩
  have hb : ∀ p ∈ (Set.univ ×ˢ {y}), ‖fderiv ℝ (iteratedFDeriv ℝ i f) p‖ ≤
      spn (n+1) f / (1 + ‖y‖)^n := by
    rintro ⟨z,v⟩ ⟨_,rfl : v = y⟩
    rw [norm_fderiv_iteratedFDeriv, le_div_iff₀' (by positivity)]
    refine (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)).trans
      (hf.bound _ _ (Nat.succ_le_succ hi) _)
    rw [Prod.norm_mk]
    exact (pow_le_pow_right₀ (by simp) (Nat.le_succ _)).trans
      (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl (le_max_right ..)) _)
  have h := hc.norm_image_sub_le_of_norm_fderiv_le (fun p _ ↦ (hf.iter i).differentiable p)
    hb (hmem x') (hmem x)
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
  rw [← mul_assoc, mul_div_cancel₀ _ (by positivity), Prod.mk_sub_mk, sub_self, Prod.norm_mk,
    norm_zero, max_eq_left (norm_nonneg _), mul_comm]

theorem slice_lim (hf : Rapid f) (x : E) :
    RapLim (fun z y ↦ f (z,y)) (𝓝 x) (fun y ↦ f (x,y)) := by
  refine ⟨hf.slice x, .of_forall (hf.slice), fun n ↦ ?_⟩
  have h := ((continuous_id'.tendsto x).sub_const x).norm.mul_const (spn (n+1) f)
  rw [sub_self, norm_zero, zero_mul] at h
  exact squeeze_zero (fun _ ↦ spn_nonneg ..) (fun z ↦ slice_sub hf z x n) h

/-- Derivative in the first factor before applying an observation. -/
def headD (f : E × F → G) (x v : E) : F → G := fun y ↦ fderiv ℝ f (x,y) (v,0)

theorem headD_rapid (hf : Rapid f) (x v : E) : Rapid (headD f x v) :=
  (hf.fderiv_apply (v,0)).slice x

theorem headD_spn (hf : Rapid f) (x v : E) (n) :
    spn n (headD f x v) ≤ ‖v‖ * spn (n+1) f := by
  refine ((hf.fderiv_apply (v,0)).spn_slice x n).trans
    ((hf.spn_fderiv_apply (v,0) n).trans ?_)
  rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]

theorem head_hasDeriv (hf : Rapid f) (x : E) (y : F) :
    HasFDerivAt (fun z ↦ f (z,y))
      ((fderiv ℝ f (x,y)).comp (ContinuousLinearMap.inl ℝ E F)) x :=
  (hf.differentiable (x,y)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).prodMk (hasFDerivAt_const y x))

variable [FiniteDimensional ℝ F] [CompleteSpace G]

theorem head_lim (hf : Rapid f) (x : E) :
    RapLim (fun z ↦ ‖z-x‖⁻¹ •
      ((fun y ↦ f (z,y)) - (fun y ↦ f (x,y)) - headD f x (z-x))) (𝓝 x) 0 := by
  have hs z := (hf.slice z).sub (hf.slice x)
  have ht z := (hs z).sub (headD_rapid hf x (z-x))
  refine .of_bounded (.of_forall fun z ↦ (ht z).smul _) (fun n ↦ ?_) (fun y ↦ ?_)
  · refine ⟨spn (n+1) f + spn (n+1) f, .of_forall fun z ↦ ?_⟩
    rw [(ht z).spn_smul, Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left (((hs z).spn_sub (headD_rapid hf x (z-x)) n).trans
      (add_le_add (slice_sub hf z x n) (headD_spn hf x (z-x) n))) (by positivity)).trans ?_
    rw [← mul_add, ← mul_assoc]
    exact mul_le_of_le_one_left (by positivity) inv_mul_le_one
  · rw [Pi.zero_apply, tendsto_zero_iff_norm_tendsto_zero]
    refine (hasFDerivAt_iff_tendsto.mp (head_hasDeriv hf x y)).congr (fun z ↦ ?_)
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
    rfl

theorem head_slope (hf : Rapid f) (x v : E) :
    RapLim (fun t : ℝ ↦ t⁻¹ • ((fun y ↦ f (x+t • v,y)) - fun y ↦ f (x,y)))
      (𝓝[≠] 0) (headD f x v) := by
  have hs z := (hf.slice z).sub (hf.slice x)
  refine .of_bounded (.of_forall fun _ ↦ (hs _).smul _) (fun n ↦ ?_) (fun y ↦ ?_)
  · refine ⟨‖v‖ * spn (n+1) f, .of_forall fun t ↦ ?_⟩
    rw [(hs _).spn_smul]
    refine (mul_le_mul_of_nonneg_left (slice_sub hf _ x n) (norm_nonneg _)).trans ?_
    rw [add_sub_cancel_left, norm_inv, norm_smul, mul_assoc ‖t‖, ← mul_assoc]
    exact mul_le_of_le_one_left (by positivity) inv_mul_le_one
  · have hd : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
    have he := hasDerivAt_iff_tendsto_slope_zero.mp
      ((head_hasDeriv hf _ y).comp_hasDerivAt 0 hd)
    simpa only [Function.comp_apply, zero_add, zero_smul, add_zero] using! he

end

/-! ### A recursion for estimates

We induct on derivative order, using mixed estimates (keep the required weight
fixed, lower the number of derivatives still to be taken).
-/

def Est (k n : ℕ) (f : E → F) (A : ℝ) : Prop :=
  ∀ i ≤ k, ∀ x, (1 + ‖x‖)^n * ‖iteratedFDeriv ℝ i f x‖ ≤ A

section
variable {k n : ℕ} {f : E → F} {A : ℝ}

theorem Est.lower (he : Est k n f A) {l : ℕ} (hl : l ≤ k) : Est l n f A :=
  fun _ hi ↦ he _ (hi.trans hl)

theorem Est.norm (he : Est k n f A) (x : E) : (1 + ‖x‖)^n * ‖f x‖ ≤ A := by
  rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ)]
  exact he 0 (Nat.zero_le _) x

theorem Est.nonneg (he : Est k n f A) : 0 ≤ A :=
  le_trans (by positivity) (he.norm 0)

theorem Est.diff (he : Est (k+1) n f A) (hf : Rapid f) {v : E} (hv : ‖v‖ ≤ 1) :
    Est k n (fun x ↦ fderiv ℝ f x v) A := by
  intro i hi x
  have h := norm_iteratedFDeriv_clm_apply_const (c := v)
    (hf.fderiv.smooth.contDiffAt (x := x)) (nat_le_inf i)
  rw [norm_iteratedFDeriv_fderiv] at h
  exact (mul_le_mul_of_nonneg_left
    (h.trans (mul_le_of_le_one_left (norm_nonneg _) hv)) (by positivity)).trans
      (he _ (Nat.succ_le_succ hi) x)

public theorem iter_le_succ (hf : ContDiff ℝ ∞ f) {x : E} {W : ℝ}
    (hW : 0 < W) (hA : 0 ≤ A)
    (h : ∀ v : E, ‖v‖ ≤ 1 →
      W * ‖iteratedFDeriv ℝ k (fun y ↦ fderiv ℝ f y v) x‖ ≤ A) :
    W * ‖iteratedFDeriv ℝ (k+1) f x‖ ≤ A := by
  rw [← norm_iteratedFDeriv_fderiv, ← le_div_iff₀' hW]
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) (fun u ↦
    ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) (fun v hv ↦ ?_))
  have hd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  let L := ContinuousLinearMap.apply ℝ F v
  have he : ‖iteratedFDeriv ℝ k (L ∘ fderiv ℝ f) x‖ ≤ A / W :=
    (le_div_iff₀' hW).mpr (h v hv.le)
  rw [L.iteratedFDeriv_comp_left hd.contDiffAt (nat_le_inf k)] at he
  exact ContinuousMultilinearMap.le_of_opNorm_le he u

end

section

variable {k m n : ℕ} {A C : ℝ} {f : E × F → G}

theorem Est.slice (he : Est (m+k) (n+m) f A) (hf : Rapid f) (x : E) :
    (1 + ‖x‖)^n * spn m (fun y ↦ f (x,y)) ≤ A :=
  (le_div_iff₀' (by positivity)).mp
    (slice_decay hf.smooth x n m (he.lower (Nat.le_add_right ..))).spn_le

/-! ### Observations in one variable -/

def obs (T : (F → G) → H) (f : E × F → G) (x : E) : H :=
  T (fun y ↦ f (x,y))

namespace Obs

variable {T : (F → G) → H} [FiniteDimensional ℝ E]

def deriv (hT : RapObs T) (hf : Rapid f) (x : E) : E →L[ℝ] H :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ T (headD f x v)
      map_add' := by
        intro v w
        refine Eq.trans (congrArg T (funext fun y ↦ ?_)) (hT.add (headD_rapid hf x v)
          (headD_rapid hf x w))
        rw [Pi.add_apply]; unfold headD
        rw [← map_add, Prod.mk_add_mk, add_zero]
      map_smul' := by
        intro r v
        refine Eq.trans (congrArg T (funext fun y ↦ ?_)) (hT.smul r (headD_rapid hf x v))
        rw [Pi.smul_apply]; unfold headD
        rw [← map_smul, Prod.smul_mk, smul_zero] }

variable [FiniteDimensional ℝ F] [CompleteSpace G]

theorem hasDeriv (hT : RapObs T) (hf : Rapid f) (x : E) :
    HasFDerivAt (obs T f) (deriv hT hf x) x := by
  have h := (hT.lim (head_lim hf x)).norm
  rw [hT.zero, norm_zero] at h
  refine hasFDerivAt_iff_tendsto.mpr (h.congr (fun z ↦ ?_))
  have hs := (hf.slice z).sub (hf.slice x)
  have hd := headD_rapid hf x (z-x)
  rw [hT.smul _ (hs.sub hd), hT.sub hs hd, hT.sub (hf.slice z) (hf.slice x),
    norm_smul, Real.norm_of_nonneg (by positivity)]
  rfl

theorem deriv_apply (hT : RapObs T) (hf : Rapid f) (v : E) :
    (fun x ↦ fderiv ℝ (obs T f) x v) = obs T (fun p ↦ fderiv ℝ f p (v,0)) := by
  funext x
  rw [(hasDeriv hT hf x).fderiv]
  rfl

theorem smooth (hT : RapObs T) (hf : Rapid f) : ContDiff ℝ ∞ (obs T f) := by
  refine contDiff_infty.mpr (fun i ↦ ?_)
  induction i generalizing f with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero, continuous_iff_continuousAt]
    exact fun x ↦ (hasDeriv hT hf x).continuousAt
  | succ i ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv_apply]
    refine ⟨fun x ↦ (hasDeriv hT hf x).differentiableAt, by simp, fun v ↦ ?_⟩
    rw [deriv_apply hT hf]
    exact ih (hf.fderiv_apply _)

theorem iter (hT : RapObs T) (hf : Rapid f)
    (hC : 0 ≤ C) (h : ∀ ⦃g⦄, Rapid g → ‖T g‖ ≤ C * spn m g)
    (he : Est (m+k) (n+m) f A) (x : E) :
    (1 + ‖x‖)^n * ‖iteratedFDeriv ℝ k (obs T f) x‖ ≤ C * A := by
  induction k generalizing f with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    refine (mul_le_mul_of_nonneg_left (h (hf.slice x)) (by positivity)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (he.slice hf x) hC
  | succ k ih =>
    refine iter_le_succ (smooth hT hf) (by positivity) (mul_nonneg hC he.nonneg)
      (fun v hv ↦ ?_)
    rw [deriv_apply hT hf]
    exact ih (hf.fderiv_apply _) (he.diff hf (by simpa using hv))

theorem bound (hT : RapObs T) (hf : Rapid f) (n)
    (hC : 0 ≤ C) (h : ∀ ⦃g⦄, Rapid g → ‖T g‖ ≤ C * spn m g) :
    SpBound n (obs T f) (C * spn (n+m) f) :=
  fun _ hi ↦ iter hT hf hC h
    (fun j hj ↦ hf.bound _ j (hj.trans (by rw [add_comm n m]; exact Nat.add_le_add_left hi m)))

theorem rapOp (hT : RapObs T) : RapOp (obs T (E := E)) := by
  obtain ⟨m,C,hC,h⟩ := hT.bound
  exact
    { rapid := fun _ hf ↦ ⟨smooth hT hf, fun n ↦ ⟨_, bound hT hf n hC.le h⟩⟩
      add := fun _ _ hf hg ↦ funext fun x ↦ hT.add (hf.slice x) (hg.slice x)
      smul := fun r _ hf ↦ funext fun x ↦ hT.smul r (hf.slice x)
      bound := fun n ↦ ⟨n+m,C,hC,fun _ hf ↦ (bound hT hf n hC.le h).spn_le⟩ }

end Obs

/-! ### Operators in one variable -/

def tail (T : (F → G) → H → I) (f : E × F → G) (p : E × H) : I :=
  T (fun y ↦ f (p.1,y)) p.2

namespace Tail

variable {T : (F → G) → H → I}

theorem continuous (hT : RapOp T) (hf : Rapid f) : Continuous (tail T f) :=
  continuous_iff_continuousAt.mpr fun p ↦
    ((hT.lim (slice_lim hf p.1)).comp (continuous_fst.tendsto p)).tendsto_eval
      (continuous_snd.tendsto p)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [CompleteSpace G]

def left (hT : RapOp T) (hf : Rapid f) (p : E × H) :=
  Obs.deriv ((rapObs_eval p.2).comp hT) hf p.1

def right (T : (F → G) → H → I) (f : E × F → G) (p : E × H) :=
  fderiv ℝ (T (fun y ↦ f (p.1,y))) p.2

theorem hasDeriv (hT : RapOp T) (hf : Rapid f) (p : E × H) :
    HasFDerivAt (tail T f) ((left hT hf p).coprod (right T f p)) p := by
  have lc : Continuous (left hT hf) := by
    rw [← contDiff_zero (𝕜 := ℝ), contDiff_clm_apply_iff]
    exact fun v ↦ contDiff_zero.mpr (continuous hT (hf.fderiv_apply (v,0)))
  have rc : Continuous (right T f) := continuous (rapOp_fderiv.comp hT) hf
  exact (hasStrictFDerivAt_uncurry_coprod (u := p)
    (f := fun x z ↦ tail T f (x,z)) (f₁ := fun x z ↦ left hT hf (x,z))
    (f₂ := fun x z ↦ right T f (x,z))
    (.of_forall fun q ↦ Obs.hasDeriv ((rapObs_eval q.2).comp hT) hf q.1)
    (.of_forall fun q ↦ ((hT.rapid (hf.slice q.1)).differentiable q.2).hasFDerivAt)
    lc.continuousAt rc.continuousAt).hasFDerivAt

theorem deriv_apply (hT : RapOp T) (hf : Rapid f) (v : E × H) :
    (fun p ↦ fderiv ℝ (tail T f) p v) =
      tail T (fun q ↦ fderiv ℝ f q (v.1,0)) +
        tail (fun g z ↦ fderiv ℝ (T g) z v.2) f := by
  funext p
  rw [(hasDeriv hT hf p).fderiv]
  rfl

variable [FiniteDimensional ℝ H]

theorem smooth (hT : RapOp T) (hf : Rapid f) : ContDiff ℝ ∞ (tail T f) := by
  refine contDiff_infty.mpr (fun i ↦ ?_)
  induction i generalizing f T with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous hT hf
  | succ i ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv_apply]
    refine ⟨fun p ↦ (hasDeriv hT hf p).differentiableAt, by simp, fun v ↦ ?_⟩
    rw [deriv_apply hT hf]
    exact (ih hT (hf.fderiv_apply _)).add (ih ((rapOp_fderiv_apply _).comp hT) hf)

theorem iter (hT : RapOp T) (hf : Rapid f)
    (hC : 0 ≤ C) (h : ∀ ⦃g⦄, Rapid g → Est k n (T g) (C * spn m g))
    (he : Est (m+k) (n+m) f A) (p : E × H) :
    (1 + ‖p‖)^n * ‖iteratedFDeriv ℝ k (tail T f) p‖ ≤ 2^k * C * A := by
  induction k generalizing f T with
  | zero =>
    rw [norm_iteratedFDeriv_zero, pow_zero, one_mul]
    refine (mul_le_mul_of_nonneg_right (weight_prod p n) (norm_nonneg _)).trans ?_
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left ((h (hf.slice p.1)).norm p.2) (by positivity)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (he.slice hf p.1) hC
  | succ k ih =>
    have hA := he.nonneg
    refine iter_le_succ (smooth hT hf) (by positivity) (by positivity) (fun v hv ↦ ?_)
    have hL := hf.fderiv_apply (v.1,0)
    have hR := (rapOp_fderiv_apply v.2).comp hT
    rw [deriv_apply hT hf, iteratedFDeriv_add ((smooth hT hL).of_le (nat_le_inf k))
      ((smooth hR hf).of_le (nat_le_inf k)), Pi.add_apply]
    refine (mul_le_mul_of_nonneg_left (norm_add_le ..) (by positivity)).trans ?_
    rw [mul_add, pow_succ', mul_assoc 2, mul_assoc 2, two_mul]
    refine add_le_add (ih hT hL (fun _ hg ↦ (h hg).lower (Nat.le_succ _)) (he.diff hf ?_))
      (ih hR hf (fun _ hg ↦ (h hg).diff (hT.rapid hg) ?_) (he.lower (Nat.le_succ _)))
    · rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]
      exact (le_max_left ..).trans hv
    · exact (le_max_right ..).trans hv

theorem bound (hT : RapOp T) (hf : Rapid f)
    (hC : 0 ≤ C) (h : ∀ ⦃g⦄, Rapid g → spn n (T g) ≤ C * spn m g) :
    SpBound n (tail T f) (2^n * C * spn (n+m) f) := by
  intro i hi p
  have hT' : ∀ ⦃g⦄, Rapid g → Est n n (T g) (C * spn m g) :=
    fun _ hg ↦ (hT.rapid hg).spn_le_iff.mp (h hg)
  have he : Est (m+i) (n+m) f (spn (n+m) f) :=
    fun j hj ↦ hf.bound _ j (hj.trans (by rw [add_comm n m]; exact Nat.add_le_add_left hi m))
  refine (iter hT hf hC (fun _ hg ↦ (hT' hg).lower hi) he p).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) hi) hC) (spn_nonneg ..)

theorem rapOp (hT : RapOp T) : RapOp (tail T (E := E)) := by
  refine
    { rapid := fun _ hf ↦ ⟨smooth hT hf, fun n ↦ ?_⟩
      add := fun _ _ hf hg ↦ funext fun p ↦ congrFun (hT.add (hf.slice p.1) (hg.slice p.1)) p.2
      smul := fun r _ hf ↦ funext fun p ↦ congrFun (hT.smul r (hf.slice p.1)) p.2
      bound := fun n ↦ ?_ }
  · obtain ⟨m,C,hC,h⟩ := hT.bound n
    exact ⟨_, bound hT hf hC.le h⟩
  · obtain ⟨m,C,hC,h⟩ := hT.bound n
    exact ⟨n+m, _, by positivity, fun _ hf ↦ (bound hT hf hC.le h).spn_le⟩

end Tail

public theorem partials : SchContract.Partial where
  slice_lim := slice_lim
  spn_slice_sub := slice_sub
  innerOp hT := Tail.rapOp hT
  spn_innerOp hT _ _ _ hC h _ hf := (Tail.bound hT hf hC h).spn_le
  innerObs hT := Obs.rapOp hT
  spn_innerObs hT _ _ hC h _ hf n := (Obs.bound hT hf n hC h).spn_le
  fderiv_innerObs hT _ hf x v := congrFun (Obs.deriv_apply hT hf v) x

end

/-! ## Smooth parameters -/

namespace Param

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {p : P}

/-! ### Calculus -/

section
variable {f : P → E → F}

theorem rapid (hf : RapAt f p) : Rapid (f p) := by
  obtain ⟨g,hg,e⟩ := hf
  rw [e.eq_of_nhds]
  exact hg.slice p

theorem eventually (hf : RapAt f p) : ∀ᶠ q in 𝓝 p, RapAt f q := by
  obtain ⟨g,hg,e⟩ := hf
  filter_upwards [eventually_eventually_nhds.mpr e] with q hq using ⟨g,hg,hq⟩

theorem smooth (hf : RapAt f p) (x : E) :
    ContDiffAt ℝ ∞ (fun z : P × E ↦ f z.1 z.2) (p, x) := by
  obtain ⟨g,hg,e⟩ := hf
  refine hg.smooth.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [(continuous_fst.tendsto (p,x)).eventually e] with z hz using congrFun hz z.2

theorem continuous (hf : RapAt f p) : RapLim f (𝓝 p) (f p) := by
  obtain ⟨g,hg,e⟩ := hf
  rw [e.eq_of_nhds]
  exact (slice_lim hg p).congr e.symm

theorem deriv_eq {g : P × E → F} (hg : Rapid g) (e : f =ᶠ[𝓝 p] fun q x ↦ g (q,x)) (x : E) :
    fderiv ℝ (fun q ↦ f q x) p =
      (fderiv ℝ g (p,x)).comp (ContinuousLinearMap.inl ℝ P E) :=
  ((head_hasDeriv hg p x).congr_of_eventuallyEq (e.mono fun _ h ↦ congrFun h x)).fderiv

theorem deriv_apply_eq {g : P × E → F} (hg : Rapid g) (e : f =ᶠ[𝓝 p] fun q x ↦ g (q,x)) (v : P) :
    (fun x ↦ fderiv ℝ (fun q ↦ f q x) p v) = headD g p v := by
  funext x
  rw [deriv_eq hg e]
  rfl

open ContinuousLinearMap in
theorem diff (hf : RapAt f p) :
    RapAt (fun q x ↦ fderiv ℝ (fun a ↦ f a x) q) p := by
  obtain ⟨g,hg,e⟩ := hf
  refine ⟨_, hg.fderiv.post ((compL ℝ P (P × E) F).flip (inl ℝ P E)), ?_⟩
  filter_upwards [eventually_eventually_nhds.mpr e] with q hq using funext (deriv_eq hg hq)

theorem diff_apply (hf : RapAt f p) (v : P) :
    RapAt (fun q x ↦ fderiv ℝ (fun a ↦ f a x) q v) p := by
  obtain ⟨g,hg,e⟩ := hf
  refine ⟨_, hg.fderiv_apply (v,0), ?_⟩
  filter_upwards [eventually_eventually_nhds.mpr e] with q hq using deriv_apply_eq hg hq v

variable [FiniteDimensional ℝ E] [CompleteSpace F]

theorem slope (hf : RapAt f p) (v : P) :
    RapLim (fun t : ℝ ↦ t⁻¹ • (f (p + t • v) - f p)) (𝓝[≠] 0)
      (fun x ↦ fderiv ℝ (fun a ↦ f a x) p v) := by
  obtain ⟨g,hg,e⟩ := hf
  rw [deriv_apply_eq hg e v]
  refine (head_slope hg p v).congr ?_
  have h : Tendsto (fun t : ℝ ↦ p + t • v) (𝓝[≠] 0) (𝓝 p) := by
    have h0 : Tendsto (fun t : ℝ ↦ t) (𝓝[≠] 0) (𝓝 0) := tendsto_id'.mpr nhdsWithin_le_nhds
    simpa only [zero_smul, add_zero] using
      (tendsto_const_nhds (x := p)).add
        (h0.smul_const v)
  filter_upwards [h.eventually e] with t ht
  rw [ht, e.eq_of_nhds]

variable [FiniteDimensional ℝ P]

theorem rapAt [FiniteDimensional ℝ G] {T : (E → F) → G → H}
    (hT : RapOp T) (hf : RapAt f p) : RapAt (fun q ↦ T (f q)) p := by
  obtain ⟨g,hg,e⟩ := hf
  exact ⟨_, (Tail.rapOp hT).rapid hg, e.mono fun _ h ↦ congrArg T h⟩

theorem smooth_obs {T : (E → F) → G} (hT : RapObs T) (hf : RapAt f p) :
    ContDiffAt ℝ ∞ (fun q ↦ T (f q)) p := by
  obtain ⟨g,hg,e⟩ := hf
  exact (Obs.smooth hT hg).contDiffAt.congr_of_eventuallyEq (e.mono fun _ h ↦ congrArg T h)

theorem fderiv_obs {T : (E → F) → G} (hT : RapObs T) (hf : RapAt f p) (v : P) :
    fderiv ℝ (fun q ↦ T (f q)) p v = T (fun x ↦ fderiv ℝ (fun q ↦ f q x) p v) := by
  obtain ⟨g,hg,e⟩ := hf
  have h : (fun q ↦ T (f q)) =ᶠ[𝓝 p] obs T g := e.mono fun _ h ↦ congrArg T h
  rw [h.fderiv_eq, deriv_apply_eq hg e v]
  exact congrFun (Obs.deriv_apply hT hg v) p

end

/-! ### Localization -/

variable [FiniteDimensional ℝ P]

public theorem cutoff {U : Set P} (hU : U ∈ 𝓝 p) :
    ∃ b : P → ℝ, Rapid b ∧ HasCompactSupport b ∧ tsupport b ⊆ U ∧
      (∀ q, b q ∈ Set.Icc 0 1) ∧ b =ᶠ[𝓝 p] 1 := by
  obtain ⟨r,hr,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hU
  let b : ContDiffBump p := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  exact ⟨b, rapid_of_compact b.contDiff b.hasCompactSupport, b.hasCompactSupport,
    (b.tsupport_eq).subset.trans h, fun _ ↦ ⟨b.nonneg,b.le_one⟩, b.eventuallyEq_one⟩

theorem mask_smooth {b : E → ℝ} (hb : ContDiff ℝ ∞ b)
    {f : E → F} (hf : ∀ x ∈ tsupport b, ContDiffAt ℝ ∞ f x) :
    ContDiff ℝ ∞ (fun x ↦ b x • f x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport b
  · exact hb.contDiffAt.smul (hf x hx)
  · refine (contDiffAt_const (c := (0:F))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    rw [hy, Pi.zero_apply, zero_smul]

theorem of_cutoff {f : P → E → F} {U : Set P} (hU : U ∈ 𝓝 p)
    (hf : ∀ q ∈ U, ∀ x, ContDiffAt ℝ ∞ (fun z : P × E ↦ f z.1 z.2) (q,x))
    (hr : ∀ b : P → ℝ, Rapid b → HasCompactSupport b → tsupport b ⊆ U →
      ContDiff ℝ ∞ (fun z : P × E ↦ b z.1 • f z.1 z.2) →
      Rapid (fun z : P × E ↦ b z.1 • f z.1 z.2)) :
    RapAt f p := by
  obtain ⟨b,hb,hc,ht,_,he⟩ := cutoff hU
  refine ⟨_,hr b hb hc ht (mask_smooth (hb.smooth.comp contDiff_fst) ?_), ?_⟩
  · rintro ⟨q,x⟩ h
    refine hf q (ht ?_) x
    by_contra hn
    exact (notMem_tsupport_iff_eventuallyEq.mpr
      ((continuous_fst.tendsto (q,x)).eventually (notMem_tsupport_iff_eventuallyEq.mp hn))) h
  · filter_upwards [he] with q hq
    funext x
    rw [hq, Pi.one_apply, one_smul]

theorem of_compact {f : P → E → F} {K : Set E} (hK : IsCompact K)
    (hf : ∀ᶠ q in 𝓝 p, ∀ x, ContDiffAt ℝ ∞ (fun z : P × E ↦ f z.1 z.2) (q,x))
    (hk : ∀ᶠ q in 𝓝 p, ∀ x ∉ K, f q x = 0) :
    RapAt f p := by
  refine of_cutoff (hf.and hk) (fun _ h ↦ h.1) (fun b _ hc ht hs ↦ rapid_of_compact hs
    (HasCompactSupport.of_support_subset_isCompact ((show IsCompact _ from hc).prod hK) ?_))
  rintro ⟨q,x⟩ (h : b q • f q x ≠ 0)
  have hq : q ∈ tsupport b := by
    by_contra hn
    exact h (by rw [image_eq_zero_of_notMem_tsupport hn, zero_smul])
  refine ⟨hq,?_⟩
  by_contra hx
  exact h (by rw [(ht hq).2 x hx, smul_zero])

open ContinuousLinearMap in
theorem of_decay {f : P → E → F} {U : Set P} (hU : U ∈ 𝓝 p)
    (hf : ∀ q ∈ U, ∀ x, ContDiffAt ℝ ∞ (fun z : P × E ↦ f z.1 z.2) (q,x))
    (hd : ∀ i n : ℕ, ∃ C : ℝ, ∀ q ∈ U, ∀ x : E,
      (1 + ‖x‖) ^ n * ‖iteratedFDeriv ℝ i (fun z : P × E ↦ f z.1 z.2) (q,x)‖ ≤ C) :
    RapAt f p := by
  refine of_cutoff (interior_mem_nhds.mpr hU) (fun q h ↦ hf q (interior_subset h))
    (fun b hb _ ht hs ↦ ⟨hs,fun n ↦ ?_⟩)
  choose D hD using fun k ↦ hd k n
  obtain ⟨C,hC⟩ := ((Set.finite_Iic n).image D).bddAbove
  let B := lsmul ℝ (E := F) ℝ
  refine ⟨2^n * ‖B‖ * (spn n b * max 0 C), fun i hi z ↦ ?_⟩
  by_cases hz : z.1 ∈ interior U
  · refine bilin_weight B (isOpen_interior.preimage continuous_fst)
      (hb.smooth.comp contDiff_fst).contDiffOn
      (fun w hw ↦ (hf w.1 (interior_subset hw) w.2).contDiffWithinAt)
      (x := z) hz (by positivity) hi (fun j hj k hk ↦ ?_)
    refine (mul_le_mul_of_nonneg_right (mul_le_mul (weight_prod z n)
      (norm_iter_comp_le hb.smooth (fst ℝ P E) (norm_fst_le ..) _ _) (norm_nonneg _)
      (by positivity)) (norm_nonneg _)).trans ?_
    rw [mul_right_comm _ ((1 + ‖z.2‖)^n), mul_assoc]
    exact mul_le_mul (hb.bound n j hj z.1)
      ((hD k z.1 (interior_subset hz) z.2).trans ((hC ⟨k,hk,rfl⟩).trans (le_max_right ..)))
      (by positivity) (spn_nonneg ..)
  · have e : (fun w : P × E ↦ b w.1 • f w.1 w.2) =ᶠ[𝓝 z] 0 := by
      filter_upwards [(continuous_fst.tendsto z).eventually
        (notMem_tsupport_iff_eventuallyEq.mp (show z.1 ∉ tsupport b from fun h ↦ hz (ht h)))] with w hw
      rw [hw, Pi.zero_apply, zero_smul]; rfl
    rw [(e.iteratedFDeriv ℝ i).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply, norm_zero, mul_zero]
    positivity

/-! ### Reparametrization -/

public theorem local_extend {h : P → F} (hh : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ h q)
    {r : ℝ} (hr : 0 < r) :
    ∃ a : P → F, a.HasTemperateGrowth ∧ h =ᶠ[𝓝 p] a ∧ ∀ q, ‖a q - h p‖ ≤ r := by
  have hd : ∀ᶠ q in 𝓝 p, ‖h q - h p‖ ≤ r := by
    filter_upwards [Metric.tendsto_nhds.mp hh.self_of_nhds.continuousAt r hr] with q hq
    exact (dist_eq_norm ..).ge.trans hq.le
  obtain ⟨b,hb,hc,ht,hb1,he⟩ := cutoff (hh.and hd)
  have hg : Rapid (fun q ↦ b q • (h q - h p)) :=
    rapid_of_compact (mask_smooth hb.smooth fun _ hq ↦ (ht hq).1.sub contDiffAt_const)
      (hc.smul_right (f' := fun q ↦ h q - h p))
  refine ⟨fun q ↦ b q • (h q - h p) + h p, hg.hasTemperateGrowth.add (.const _), ?_, ?_⟩
  · filter_upwards [he] with q hq
    rw [hq, Pi.one_apply, one_smul, sub_add_cancel]
  · intro q
    rw [add_sub_cancel_right]
    by_cases hq : q ∈ tsupport b
    · rw [norm_smul, Real.norm_of_nonneg (hb1 q).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hb1 q).2).trans (ht hq).2
    · rw [image_eq_zero_of_notMem_tsupport hq, zero_smul, norm_zero]
      exact hr.le

theorem const {f : E → F} (hf : Rapid f) (p : P) : RapAt (fun _ ↦ f) p := by
  obtain ⟨b,hb,_,_,_,he⟩ := cutoff (Filter.univ_mem (f := 𝓝 p))
  refine ⟨_, hb.tensor hf (ContinuousLinearMap.lsmul ℝ ℝ), ?_⟩
  filter_upwards [he] with q hq
  funext x
  change f x = b q • f x
  rw [hq, Pi.one_apply, one_smul]

open ContinuousLinearMap

public theorem temp_prod {f : E → F} {g : E → G}
    (hf : f.HasTemperateGrowth) (hg : g.HasTemperateGrowth) :
    (fun x ↦ (f x, g x)).HasTemperateGrowth := by
  have h := ((inl ℝ F G).hasTemperateGrowth.comp hf).add
    ((inr ℝ F G).hasTemperateGrowth.comp hg)
  change (fun x ↦ (f x + 0, 0 + g x)).HasTemperateGrowth at h
  simpa only [add_zero, zero_add] using h

theorem param_comp {f : G → E → F} {h : P → G} (hf : RapAt f (h p))
    (hh : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ h q) :
    RapAt (fun q ↦ f (h q)) p := by
  obtain ⟨a,ha,eha,_⟩ := local_extend hh zero_lt_one
  obtain ⟨g,hg,efg⟩ := hf
  obtain ⟨u,hu,egu⟩ := const hg p
  let A (z : P × E) := (z.1, (a z.1, z.2))
  have h1 := (fst ℝ P E).hasTemperateGrowth
  have ht : A.HasTemperateGrowth :=
    temp_prod h1 (temp_prod (ha.comp h1) (snd ℝ P E).hasTemperateGrowth)
  have hc (z) : ‖z‖ ≤ 1 * (1 + ‖A z‖)^1 := by
    rw [pow_one, one_mul]
    refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
    exact max_le (le_max_left ..) ((le_max_right ..).trans (le_max_right ..))
  refine ⟨_, (rapOp_comp ht ⟨_, _, hc⟩).rapid hu, ?_⟩
  filter_upwards [hh.self_of_nhds.continuousAt.eventually efg, eha, egu] with q hq eq eq'
  rw [hq, eq]
  exact funext (fun x ↦ congrFun eq' (a q,x))

theorem extend_inj [FiniteDimensional ℝ E] {A : P → E →L[ℝ] F}
    (hA : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ A q) (hi : Function.Injective (A p)) :
    ∃ L : P → E →L[ℝ] F, L.HasTemperateGrowth ∧ A =ᶠ[𝓝 p] L ∧
      ∃ C, 0 < C ∧ ∀ q x, ‖x‖ ≤ C * ‖L q x‖ := by
  obtain ⟨C,hC,h⟩ := inj_bound hi
  obtain ⟨L,hL,e,d⟩ := local_extend hA (show 0 < (1/2)/C by positivity)
  refine ⟨L,hL,e,2*C,by positivity,fun q x ↦ ?_⟩
  have hd : C * ‖L q x - A p x‖ ≤ 1/2 * ‖x‖ := by
    refine (mul_le_mul_of_nonneg_left ((L q - A p).le_opNorm x) hC.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_div_iff₀' hC).mp (d q)) (norm_nonneg _)
  have he := (h x).trans (mul_le_mul_of_nonneg_left (norm_le_insert (L q x) _) hC.le)
  rw [mul_add] at he
  linarith only [he, hd]

theorem pre_affine [FiniteDimensional ℝ E] {f : P → F → G} (hf : RapAt f p)
    {A : P → E →L[ℝ] F} {b : P → F}
    (hA : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ A q)
    (hb : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ b q) (hi : Function.Injective (A p)) :
    RapAt (fun q x ↦ f q (A q x + b q)) p := by
  obtain ⟨L,hL,e,C,hC,h⟩ := extend_inj hA hi
  obtain ⟨c,hc,d,hd⟩ := local_extend hb zero_lt_one
  obtain ⟨g,hg,ef⟩ := hf
  let a (z : P × E) := (z.1, L z.1 z.2 + c z.1)
  have h1 := (fst ℝ P E).hasTemperateGrowth
  have ht : a.HasTemperateGrowth :=
    temp_prod h1 (((ContinuousLinearMap.id ℝ (E →L[ℝ] F)).bilinear_hasTemperateGrowth
      (hL.comp h1) (snd ℝ P E).hasTemperateGrowth).add (hc.comp h1))
  let D := C * (1 + ‖b p‖)
  have he (z) : ‖z‖ ≤ max 1 D * (1 + ‖a z‖)^1 := by
    rw [pow_one, Prod.norm_def]
    refine max_le (le_trans ?_ (le_mul_of_one_le_left (by positivity) (le_max_left ..)))
      (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)))
    · exact (le_max_left ..).trans (le_add_of_nonneg_left zero_le_one)
    unfold D
    rw [mul_assoc]
    refine (h z.1 z.2).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    have hx : ‖L z.1 z.2‖ ≤ ‖c z.1‖ + ‖(a z).2‖ := by
      rw [add_comm]
      simpa only [norm_neg, sub_neg_eq_add] using norm_le_norm_sub_add (L z.1 z.2) (-c z.1)
    rw [mul_add, mul_one]
    exact hx.trans (add_le_add
      ((norm_le_norm_sub_add _ (b p)).trans (add_le_add (hd _) le_rfl))
      ((le_max_right ..).trans (le_mul_of_one_le_left (norm_nonneg (a z)) (by simp))))
  refine ⟨_, (rapOp_comp ht ⟨_, _, he⟩).rapid hg, ?_⟩
  filter_upwards [e,d,ef] with q hq hq' hq''
  rw [hq, hq', hq'']

omit [FiniteDimensional ℝ P] in
theorem temp_mul {𝕜 : Type} [RCLike 𝕜] {f : P → E → 𝕜} (hf : RapAt f p)
    {g : P × E → 𝕜} (hg : g.HasTemperateGrowth) :
    RapAt (fun q x ↦ g (q,x) * f q x) p := by
  obtain ⟨u,hu,e⟩ := hf
  refine ⟨_, hu.temp_mul hg, ?_⟩
  filter_upwards [e] with q hq
  rw [hq]

end Param

public theorem parameters : SchContract.Parameters where
  rapid := Param.rapid
  eventually := Param.eventually
  smooth := Param.smooth
  continuous := Param.continuous
  diff := Param.diff
  diff_apply := Param.diff_apply
  slope := Param.slope
  const := Param.const
  of_decay := Param.of_decay
  of_compact := Param.of_compact
  param_comp := Param.param_comp
  pre_affine := Param.pre_affine
  param_temp_mul := Param.temp_mul
  rapAt hT _ _ hf := Param.rapAt hT hf
  smooth_param hT _ _ hf := Param.smooth_obs hT hf
  fderiv_param hT _ _ hf := Param.fderiv_obs hT hf

/-! ## Square integrals -/

namespace Square

open scoped ComplexConjugate
open Module

variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]

theorem integrable_inv :
    Integrable (fun x : E ↦ ((1 + ‖x‖)^(finrank ℝ E + 1))⁻¹) volume := by
  have h : (finrank ℝ E : ℝ) < ↑(finrank ℝ E + 1) := by exact_mod_cast Nat.lt_succ_self _
  simpa only [Real.rpow_neg (add_nonneg zero_le_one (norm_nonneg _)), Real.rpow_natCast] using
    (integrable_one_add_norm (μ := volume) h)

variable (E) in
/-- Weighted estimate for a Haar integral. -/
public theorem integral_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (s : E → ℝ) (_ : Integrable s volume) ⦃A : ℝ⦄ (_ : 0 ≤ A),
      (∀ x, (1 + ‖x‖)^(finrank ℝ E + 1) * s x ≤ A) →
      ∫ x, s x ≤ C * A := by
  let w (x : E) := ((1 + ‖x‖)^(finrank ℝ E + 1))⁻¹
  refine ⟨max 1 (∫ x, w x), by positivity, fun s hs A hA h ↦ ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) hA)
  rw [← integral_mul_const]
  exact integral_mono hs (integrable_inv.mul_const A)
    (fun x ↦ (le_inv_mul_iff₀ (by positivity)).mpr (h x))

variable (E F) in
theorem integral_norm : ∃ C, 0 < C ∧ ∀ ⦃f : E → F⦄, Rapid f →
    ∫ x, ‖f x‖ ≤ C * spn (finrank ℝ E + 1) f := by
  obtain ⟨C,hC,h⟩ := integral_bound E
  exact ⟨C,hC,fun _ hf ↦ h _ hf.integrable.norm (spn_nonneg ..) (hf.norm_bound _)⟩

theorem rapObs : RapObs (fun f : E → F ↦ ∫ x, f x) := by
  obtain ⟨C,hC,h⟩ := integral_norm E F
  exact
    { add := fun _ _ hf hg ↦ integral_add hf.integrable hg.integrable
      smul := fun _ _ _ ↦ integral_smul ..
      bound := ⟨_, C, hC, fun _ hf ↦ (norm_integral_le_integral_norm _).trans (h hf)⟩ }

theorem rapInt_slice {f : E × F → G} (hf : Rapid f) :
    RapInt (fun x y ↦ f (x,y)) volume := by
  refine ⟨.of_forall hf.slice, fun y ↦ (hf.slice' y).continuous.aestronglyMeasurable,
    fun n ↦ ?_⟩
  exact ⟨_, integrable_inv.mul_const (spn (finrank ℝ E + 1 + n) f),
    .of_forall fun x ↦ (le_inv_mul_iff₀ (by positivity)).mpr (hf.spn_slice_decay x ..)⟩

theorem integral_fderiv {f : E → F} (hf : Rapid f) (v : E) :
    (∫ x, fderiv ℝ f x v) = 0 := by
  have h := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    (μ := volume) (f := fun _ ↦ (1:ℝ)) (g := f) (v := v)
    (by simp)
    (by simpa only [one_smul] using (hf.fderiv_apply v).integrable)
    (by simpa only [one_smul] using hf.integrable)
    (fun _ _ ↦ differentiableAt_const _) (fun x _ ↦ hf.differentiable x)
  simpa using h

variable {f g h : E → ℂ}

theorem rapObs_ip (hf : Rapid f) : RapObs (ip2 f) :=
  rapObs.comp (rapOp_mul_left hf.conj.hasTemperateGrowth)

theorem add_right (hf : Rapid f) (hg : Rapid g) (hh : Rapid h) :
    ip2 f (g + h) = ip2 f g + ip2 f h :=
  (rapObs_ip hf).add hg hh

theorem add_left (hf : Rapid f) (hg : Rapid g) (hh : Rapid h) :
    ip2 (f + g) h = ip2 f h + ip2 g h := by
  rw [← ip2_conj, add_right hh hf hg, map_add, ip2_conj, ip2_conj]

theorem ip_diff (hf : Rapid f) (hg : Rapid g) (v : E) :
    ip2 (fun x ↦ fderiv ℝ f x v) g = -ip2 f (fun x ↦ fderiv ℝ g x v) := by
  let B := (ContinuousLinearMap.mul ℝ ℂ).comp Complex.conjCLE.toContinuousLinearMap
  rw [eq_neg_iff_add_eq_zero, add_comm, ← eq_neg_iff_add_eq_zero]
  exact integral_bilinear_fderiv_right_eq_neg_left_of_integrable (B := B)
    (((hf.fderiv_apply v).bilin hg B).integrable)
    ((hf.bilin (hg.fderiv_apply v) B).integrable)
    ((hf.bilin hg B).integrable)
    (fun x _ ↦ hf.differentiable x) (fun x _ ↦ hg.differentiable x)

theorem ip_le (hf : Rapid f) (hg : Rapid g) :
    ‖ip2 f g‖ ≤ norm2 f * norm2 g := by
  refine (norm_integral_le_integral_norm _).trans ?_
  have he (u : E → ℂ) (hu : Rapid u) : MemLp (fun x ↦ ‖u x‖) (ENNReal.ofReal 2) volume :=
    (hu.bundle.memLp (ENNReal.ofReal 2) volume).norm
  simpa only [norm_mul, Complex.norm_conj, Real.rpow_two, norm2, Real.sqrt_eq_rpow] using
    integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (.of_forall fun _ ↦ norm_nonneg _) (.of_forall fun _ ↦ norm_nonneg _)
      (he f hf) (he g hg)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)] in
theorem ip_self (f : E → ℂ) : ‖ip2 f f‖ = norm2 f ^ 2 := by
  rw [ip2_self, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]

theorem norm_add (hf : Rapid f) (hg : Rapid g) :
    norm2 (f + g) ≤ norm2 f + norm2 g := by
  rcases (norm2_nonneg (f + g)).eq_or_lt with e|e
  · rw [← e]
    exact add_nonneg (norm2_nonneg _) (norm2_nonneg _)
  apply (mul_le_mul_iff_right₀ e).mp
  rw [← sq, ← ip_self, add_right (hf.add hg) hf hg, mul_add]
  exact (norm_add_le ..).trans
    (add_le_add (ip_le (hf.add hg) hf) (ip_le (hf.add hg) hg))

theorem norm_sub (hf : Rapid f) (hg : Rapid g) :
    norm2 (f - g) ≤ norm2 f + norm2 g := by
  have e : norm2 (-g) = norm2 g := by simp only [norm2, Pi.neg_apply, norm_neg]
  simpa only [e, sub_eq_add_neg] using norm_add hf hg.neg

theorem integrable_sq (hf : Rapid f) : Integrable (fun x ↦ ‖f x‖^2) volume := by
  apply MemLp.integrable_norm_pow _ (by decide)
  exact hf.bundle.memLp _ volume

theorem norm_zero (hf : Rapid f) : norm2 f = 0 ↔ f = 0 := by
  refine ⟨fun h ↦ funext fun x ↦ ?_, fun h ↦ by simp [h, norm2]⟩
  change f x = 0
  by_contra hn
  have he := integral_pos_of_integrable_nonneg_nonzero
    (f := fun x ↦ ‖f x‖^2) (hf.continuous.norm.pow 2) (integrable_sq hf) (fun _ ↦ sq_nonneg _)
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hn))
  rw [← norm2_sq, h] at he
  norm_num at he

variable (E) in
theorem norm_est : ∃ C, 0 < C ∧ ∀ ⦃f : E → ℂ⦄, Rapid f →
    norm2 f ≤ C * spn (finrank ℝ E + 1) f := by
  obtain ⟨C,hC,h⟩ := integral_bound E
  refine ⟨Real.sqrt C, Real.sqrt_pos.mpr hC, fun f hf ↦ le_of_sq_le_sq ?_ (by positivity)⟩
  rw [norm2_sq, mul_pow, Real.sq_sqrt hC.le]
  refine h _ (integrable_sq hf) (sq_nonneg _) (fun x ↦ ?_)
  rw [sq, sq, ← mul_assoc]
  exact mul_le_mul (hf.norm_bound _ x) (hf.norm_le _ x) (norm_nonneg _) (spn_nonneg ..)

/- Continuity follows from multiplication, also a direct instance of the
boundedness criterion for convergence (so no countability assumptions). -/

variable {J : Type} {a b : J → E → ℂ} {l : Filter J}

theorem ip_lim (ha : RapLim a l f) (hb : RapLim b l g) :
    Tendsto (fun i ↦ ip2 (a i) (b i)) l (𝓝 (ip2 f g)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have hc := rapOp_conj.lim ha
  suffices RapLim (fun i x ↦ conj (a i x) * b i x) l (fun x ↦ conj (f x) * g x) from
    rapObs.lim this
  refine .of_bounded ?_ (fun n ↦ ?_) (fun x ↦ (hc.tendsto_apply x).mul (hb.tendsto_apply x))
  · filter_upwards [hc.eventually, hb.eventually] with i hi hj using hi.mul hj
  · have h := ((hc.tendsto_spn n).const_mul (2^n)).mul (hb.tendsto_spn n)
    refine ⟨2 ^ n * spn n (fun x ↦ conj (f x)) * spn n g + 1, ?_⟩
    filter_upwards [hc.eventually, hb.eventually, h.eventually (ge_mem_nhds (lt_add_one _))]
      with i hi hj he using (hi.spn_mul hj n).trans he

theorem norm_lim (ha : RapLim a l f) :
    Tendsto (fun i ↦ norm2 (a i)) l (𝓝 (norm2 f)) := by
  simpa only [ip_self, Real.sqrt_sq (norm2_nonneg _)] using (ip_lim ha ha).norm.sqrt

end Square

public theorem square : SchContract.Square where
  norm2_eq_zero := Square.norm_zero
  ip2_add_right := Square.add_right
  ip2_add_left := Square.add_left
  ip2_le := Square.ip_le
  norm2_add := Square.norm_add
  norm2_sub := Square.norm_sub
  rapObs_ip2 := Square.rapObs_ip
  norm2_est := Square.norm_est _
  integral_norm_est := Square.integral_norm _ _
  rapObs_integral := Square.rapObs
  norm2_lim := Square.norm_lim
  ip2_lim := Square.ip_lim
  integral_fderiv := Square.integral_fderiv
  ip2_fderiv := Square.ip_diff
  rapInt_slice := Square.rapInt_slice

end

section

open MeasureTheory Filter
open scoped ContDiff FastInstances FastInstances.Normed Topology

variable {E F G H I : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup I] [NormedSpace ℝ I]

attribute [local instance] multiply compose limits sums integrals partials parameters square
open scoped FourierTransform Real ComplexConjugate

/-! ## Euclidean Fourier seminorm bound

We track a fixed loss on the diagonal weight/derivative scale `spn`.
-/

section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem eucl_pow (n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ ⦃f : V → ℂ⦄, Rapid f →
    ∀ i ≤ n, ∀ j ≤ n, ∀ x : V,
      ‖x‖^j * ‖iteratedFDeriv ℝ i (𝓕 f) x‖ ≤ C * spn (n + Module.finrank ℝ V + 1) f := by
  obtain ⟨C,hC,h⟩ := Square.integral_bound V
  refine ⟨(2*π)^n * (2*(n:ℝ)+2)^n * (((n:ℝ)+1)*((n:ℝ)+1) * C),
    by positivity, fun f hf i hi j hj x ↦ ?_⟩
  have hint (p q : ℕ) : Integrable (fun v ↦ ‖v‖^p * ‖iteratedFDeriv ℝ q f v‖) :=
    hf.bundle.integrable_pow_mul_iteratedFDeriv _ p q
  refine (Real.pow_mul_norm_iteratedFDeriv_fourier_le hf.smooth
    (fun p q _ _ ↦ hint p q) le_top le_top x).trans ?_
  rw [mul_assoc _ (_ * C)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity) |>.trans
    (mul_le_mul_of_nonneg_right ?_ (by positivity))
  · let s := Finset.range (i + 1) ×ˢ Finset.range (j + 1)
    rw [mul_assoc _ C]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (b := (s.card:ℝ)) ?_ (by positivity))
    · rw [← nsmul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_le_sum
      rintro ⟨p,q⟩ hp
      obtain ⟨hp,hq⟩ : p ≤ i ∧ q ≤ j := by
        simpa [Nat.lt_succ_iff] using hp
      apply h _ (hint p q) (by positivity)
      intro v
      rw [← mul_assoc]
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (hf.bound _ _ (by omega) _)
      rw [add_assoc, add_comm n, pow_add _ _ n]
      exact mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ (norm_nonneg v) (le_add_of_nonneg_left zero_le_one) p).trans
          (pow_le_pow_right₀ (by simp) (hp.trans hi))) (by positivity)
    · simp only [s, Finset.card_product, Finset.card_range, Nat.cast_mul, Nat.cast_add,
        Nat.cast_one]
      gcongr
  · refine mul_le_mul (pow_le_pow_right₀ (by linarith only [Real.two_le_pi]) hi)
      (le_trans ?_ (pow_le_pow_right₀ ?_ hj)) (by positivity) (by positivity)
    · gcongr
    · linarith only [Nat.cast_nonneg (α := ℝ) n]

theorem eucl_spn (n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ ⦃f : V → ℂ⦄, Rapid f →
    spn n (𝓕 f) ≤ C * spn (n + Module.finrank ℝ V + 1) f := by
  obtain ⟨C,hC,h⟩ := eucl_pow (V := V) n
  refine ⟨2^n * C, by positivity, fun f hf ↦ SpBound.spn_le (fun i hi x ↦ ?_)⟩
  rw [mul_assoc]
  rcases le_total 1 ‖x‖ with hx|hx
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (h hf i hi n le_rfl x) (by positivity))
    rw [← mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by linarith only [hx]) _) (norm_nonneg _)
  · have hi := h hf i hi 0 (Nat.zero_le _) x
    rw [pow_zero, one_mul] at hi
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith only [hx]) _)
      hi (norm_nonneg _) (by positivity)

theorem eucl_rapid {f : V → ℂ} (hf : Rapid f) : Rapid (𝓕 f) :=
  rapid_of_schwartz (𝓕 hf.bundle)

theorem eucl_sq {f : V → ℂ} (hf : Rapid f) :
    𝓕 (𝓕 f) = fun x ↦ f (-x) := by
  have h : 𝓕⁻ (𝓕 hf.bundle) = hf.bundle := by simp
  funext x
  have e : 𝓕 (𝓕 f) (- -x) = f (-x) := DFunLike.congr_fun h (-x)
  rwa [neg_neg] at e

end

/-! ## Transfer to Cartesian spaces

Precomposition by the linear change `x ↦ coords x / sqrt(2π)` conjugates
mathlib's Euclidean Fourier transform to our SFT.
-/

namespace FT

variable [Cartesian E] [MeasureSpace E]

structure Transfer (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Cartesian E] [MeasureSpace E] : Prop where
  rapid ⦃f : E → ℂ⦄ : Rapid f → Rapid (SFT f)
  inv ⦃f : E → ℂ⦄ : Rapid f → SFT (SFT f) = fun x ↦ f (-x)
  est (n : ℕ) : ∃ C, 0 < C ∧ ∀ ⦃f : E → ℂ⦄, Rapid f →
    spn n (SFT f) ≤ C * spn (n + Module.finrank ℝ E + 1) f

section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem of_intertwine (e : E ≃L[ℝ] V)
    (he : ∀ f : E → ℂ, SFT f = fun x ↦ 𝓕 (fun y ↦ f (e.symm y)) (e x)) :
    Transfer E where
  rapid _ hf := by rw [he]; exact (eucl_rapid (hf.compCLE e.symm)).compCLE e
  inv _ hf := by
    rw [he, he]
    simp only [ContinuousLinearEquiv.apply_symm_apply, eucl_sq (hf.compCLE e.symm),
      map_neg, ContinuousLinearEquiv.symm_apply_apply]
  est n := by
    let m := n + Module.finrank ℝ E + 1
    obtain ⟨C,hC,h⟩ := eucl_spn (V := V) n
    rw [← e.toLinearEquiv.finrank_eq] at h
    let A := max 1 ‖e.toContinuousLinearMap‖
    let B := max 1 ‖e.symm.toContinuousLinearMap‖
    refine ⟨(B^n * A^n) * (C * (A^m * B^m)), by unfold A B; positivity, fun f hf ↦ ?_⟩
    rw [he, mul_assoc (_ * _), mul_assoc C]
    have hg := hf.compCLE e.symm
    exact ((eucl_rapid hg).spn_compCLE e n).trans (mul_le_mul_of_nonneg_left
      ((h hg).trans (mul_le_mul_of_nonneg_left (hf.spn_compCLE e.symm m) hC.le))
      (by positivity))

theorem of_coords [BorelSpace E] (v : E ≃L[ℝ] V) (hv : MeasurePreserving v volume volume)
    (hip : ∀ x y, inner ℝ (v x) (v y) = pairing y x) : Transfer E := by
  let r := (Real.sqrt (2*π))⁻¹
  have hr : 0 < r := by unfold r; positivity
  let e : E ≃L[ℝ] V := Units.mk0 r hr.ne' • v
  have hdet (g : V → ℂ) : (∫ y, g y) = (sftConst E : ℂ) * ∫ x, g (e x) := by
    change _ = _ * ∫ x, g (r • v x)
    rw [hv.integral_comp v.toHomeomorph.measurableEmbedding (fun y ↦ g (r • y)),
      Measure.integral_comp_smul_of_nonneg _ _ _ (hR := hr.le),
      ← v.toLinearEquiv.finrank_eq, Complex.real_smul, Complex.ofReal_inv]
    exact (mul_inv_cancel_left₀ (sftConst_ne E) _).symm
  have hphase (x y : E) : -2 * π * inner ℝ (e x) (e y) = -pairing y x := by
    change -2 * π * inner ℝ (r • v x) (r • v y) = _
    rw [real_inner_smul_left, real_inner_smul_right, hip, neg_mul, neg_mul, ← mul_assoc r,
      ← sq, show r^2 = (2*π)⁻¹ by rw [← Real.sq_sqrt (by positivity : 0 ≤ 2*π), ← inv_pow],
      mul_inv_cancel_left₀ (by positivity)]
  apply of_intertwine e
  intro f
  funext ξ
  rw [Real.fourier_eq', hdet, SFT]
  simp only [hphase]
  simp only [ContinuousLinearEquiv.symm_apply_apply, smul_eq_mul, Complex.ofReal_neg,
    neg_mul, mul_comm Complex.I]

end

theorem transfer [BorelSpace E] [CartesianVol E] : Transfer E := by
  apply of_coords (Cartesian.coords.trans (EuclideanSpace.equiv _ _).symm)
  · exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp _).symm.comp CartesianVol.mp
  · intro x y
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, pairing_eq]
    rfl

/-! ## SFT identities -/

theorem scalar (f : E → ℂ) (c : ℂ) : SFT (c • f) = c • SFT f := by
  funext ξ
  simp only [SFT, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, integral_const_mul]

theorem iscalar (f : E → ℂ) (c : ℂ) : iSFT (c • f) = c • iSFT f :=
  funext fun ξ ↦ congrFun (scalar f c) (-ξ)

theorem conjugate (f : E → ℂ) : SFT (fun x ↦ conj (f x)) = fun ξ ↦ conj (iSFT f ξ) := by
  funext ξ
  rw [iSFT, SFT, SFT, map_mul, ← integral_conj]
  simp only [map_mul, ← Complex.exp_conj, Complex.conj_I, pairing_neg_left,
    Complex.conj_ofReal, Complex.ofReal_neg, neg_neg, neg_mul, mul_neg]

theorem modu (f : E → ℂ) (a : E) :
    SFT (fun x ↦ Complex.exp (Complex.I * pairing a x) * f x) = fun ξ ↦ SFT f (ξ - a) := by
  funext ξ
  have h (x : E) : -Complex.I * pairing (ξ - a) x =
      -Complex.I * pairing ξ x + Complex.I * pairing a x := by
    rw [pairing_sub_left, Complex.ofReal_sub]
    ring
  simp only [SFT, h, Complex.exp_add, mul_assoc]

-- The integrand is rapid, by the modulation operation.

omit [MeasureSpace E] in
theorem rapid_mod {f : E → ℂ} (hf : Rapid f) (ξ : E) :
    Rapid (fun x ↦ Complex.exp (-Complex.I * pairing ξ x) * f x) := by
  have h := hf.modulate (pairingL (-ξ))
  simpa only [pairingL_apply, pairing_neg_left, Complex.ofReal_neg, mul_neg, neg_mul] using h

variable [BorelSpace E] [CartesianVol E] {f g : E → ℂ}
attribute [local instance] Cartesian.fd
open scoped CartVolume

theorem op : RapOp (fun f : E → ℂ ↦ SFT f) where
  rapid := transfer.rapid
  add f g hf hg := by
    funext ξ
    simp only [Pi.add_apply, SFT, mul_add]
    rw [integral_add (rapid_mod hf ξ).integrable (rapid_mod hg ξ).integrable, mul_add]
  smul r f _ := by simpa only [Complex.coe_smul] using scalar f (r : ℂ)
  bound n := ⟨_, transfer.est n⟩

theorem iop : RapOp (fun f : E → ℂ ↦ iSFT f) :=
  (rapOp_compCLE (LinearIsometryEquiv.neg ℝ).toContinuousLinearEquiv).comp op

theorem inversion (hf : Rapid f) : iSFT (SFT f) = f := by
  funext x
  simp only [iSFT, transfer.inv hf, neg_neg]

theorem inversion' (hf : Rapid f) : SFT (iSFT f) = f := by
  let g := SFT (fun x ↦ f (-x))
  have e : SFT g = f := by simp only [g, transfer.inv hf.reflect, neg_neg]
  rw [← e, inversion (transfer.rapid hf.reflect)]

theorem translate (f : E → ℂ) (a : E) :
    SFT (fun x ↦ f (x - a)) = fun ξ ↦ Complex.exp (-Complex.I * pairing a ξ) * SFT f ξ := by
  funext ξ
  rw [SFT, SFT, ← integral_add_left_eq_self _ a]
  simp only [add_sub_cancel_left, pairing_add, pairing_comm ξ a, Complex.ofReal_add,
    mul_add, Complex.exp_add, mul_assoc, integral_const_mul]
  exact mul_left_comm ..

theorem sft_diff (hf : Rapid f) (v : E) :
    SFT (fun x ↦ fderiv ℝ f x v) = fun ξ ↦ Complex.I * pairing v ξ * SFT f ξ := by
  funext ξ
  let L : E →L[ℝ] ℂ := -Complex.I • (Complex.ofRealCLM.comp (pairingL ξ))
  let g (x) := Complex.exp (L x) * f x
  let c := Complex.I * pairing v ξ
  have hg : Rapid g := rapid_mod hf ξ
  have hc : L v = -c := by
    change -Complex.I * pairing ξ v = _
    rw [neg_mul, pairing_comm]
  have d (x) : Complex.exp (L x) * fderiv ℝ f x v = fderiv ℝ g x v + c * g x := by
    dsimp only [g]
    rw [(L.hasFDerivAt.cexp.fun_mul (hf.differentiable x).hasFDerivAt).fderiv,
      add_apply]
    simp only [smul_apply, smul_eq_mul, hc]
    ring
  change (sftConst E : ℂ) * (∫ x, Complex.exp (L x) * fderiv ℝ f x v) =
    c * ((sftConst E : ℂ) * ∫ x, g x)
  simp_rw [d]
  rw [integral_add (hg.fderiv_apply v).integrable (hg.integrable.const_mul _),
    integral_const_mul, hg.integral_fderiv, zero_add, mul_left_comm]

theorem diff_sft (hf : Rapid f) (ξ v : E) :
    fderiv ℝ (SFT f) ξ v = SFT (fun x ↦ -Complex.I * pairing v x * f x) ξ := by
  have hg := transfer.rapid hf
  have h : iSFT (fun x ↦ fderiv ℝ (SFT f) x v) = fun x ↦ -Complex.I * pairing v x * f x := by
    funext x
    simp only [iSFT, sft_diff hg, transfer.inv hf, neg_neg, pairing_neg_right,
      Complex.ofReal_neg, mul_neg, neg_mul]
  rw [← h, inversion' (hg.fderiv_apply v)]

theorem transpose (hf : Rapid f) (hg : Rapid g) :
    (∫ ξ, SFT f ξ * g ξ) = ∫ x, f x * SFT g x := by
  have tp : (fun p : E × E ↦ -pairing p.1 p.2).HasTemperateGrowth := by
    exact (pairingL.bilinear_hasTemperateGrowth
      (ContinuousLinearMap.fst ℝ E E).hasTemperateGrowth
      (ContinuousLinearMap.snd ℝ E E).hasTemperateGrowth).neg
  have tp' : (fun p : E × E ↦ Complex.exp (-Complex.I * pairing p.1 p.2)).HasTemperateGrowth := by
    simpa only [Complex.ofReal_neg, mul_neg, neg_mul] using temp_exp_i tp
  have hi := ((hg.tensor_mul hf).temp_mul tp').integrable (μ := volume)
  simp_rw [SFT, mul_assoc (sftConst E : ℂ), mul_left_comm (f _) (sftConst E : ℂ),
    integral_const_mul]
  congr 1
  simp_rw [← integral_mul_const, ← integral_const_mul]
  have h := integral_integral_swap (μ := volume) (ν := volume)
    (f := fun ξ x ↦ Complex.exp (-Complex.I * pairing ξ x) * (g ξ * f x)) hi
  simpa only [pairing_comm, mul_assoc, mul_left_comm, mul_comm] using h

theorem ip (hf : Rapid f) (hg : Rapid g) : ip2 (SFT f) (SFT g) = ip2 f g := by
  have h := transpose (transfer.rapid hf).conj hg
  rw [conjugate, inversion hf] at h
  exact h.symm

theorem norm (hf : Rapid f) : norm2 (SFT f) = norm2 f := by
  have h := ip hf hf
  rwa [ip2_self, ip2_self, Complex.ofReal_inj,
    sq_eq_sq₀ (norm2_nonneg _) (norm2_nonneg _)] at h

variable [Cartesian F] [MeasureSpace F] [BorelSpace F] [CartesianVol F]

theorem prod {u : E × F → ℂ} (hu : Rapid u) (ξ : E) (η : F) :
    SFT u (ξ, η) = SFT (fun x ↦ SFT (fun y ↦ u (x, y)) η) ξ := by
  have hc : sftConst (E × F) = sftConst E * sftConst F := by
    rw [sftConst, Module.finrank_prod, pow_add]
    rfl
  rw [SFT, hc, Complex.ofReal_mul, show (volume : Measure (E × F)) = volume.prod volume from rfl,
    integral_prod _ (show Integrable _ volume from (rapid_mod hu (ξ,η)).integrable)]
  simp only [SFT, pairing_prod, Complex.ofReal_add, mul_add, Complex.exp_add, mul_assoc,
    integral_const_mul, mul_left_comm (Complex.exp _) (sftConst F : ℂ)]

theorem tensor {v : F → ℂ} (hf : Rapid f) (hv : Rapid v) :
    SFT (fun x : E × F ↦ f x.1 * v x.2) = fun ξ ↦ SFT f ξ.1 * SFT v ξ.2 := by
  funext ⟨ξ,η⟩
  rw [prod (hf.tensor_mul hv)]
  change SFT (fun x ↦ SFT (f x • v) η) ξ = SFT f ξ * SFT v η
  simp only [scalar, Pi.smul_apply, smul_eq_mul, mul_comm _ (SFT v η)]
  exact congrFun (scalar f (SFT v η)) ξ

end FT

theorem fourier : SchContract.Fourier where
  rapOp_SFT := FT.op
  rapOp_iSFT := FT.iop
  SFT_smul := FT.scalar
  iSFT_smul := FT.iscalar
  spn_SFT_est := FT.transfer.est
  SFT_conj := FT.conjugate
  sft hf := FT.transfer.rapid hf
  isft hf := FT.iop.rapid hf
  iSFT_SFT := FT.inversion
  SFT_iSFT := FT.inversion'
  SFT_SFT hf := FT.transfer.inv hf
  SFT_fderiv := FT.sft_diff
  fderiv_SFT := FT.diff_sft
  SFT_translate _ := FT.translate _
  SFT_modulate _ := FT.modu _
  integral_SFT := FT.transpose
  ip2_SFT := FT.ip
  norm2_SFT := FT.norm
  SFT_prod := FT.prod
  SFT_tensor := FT.tensor

/-! ## Density -/

namespace Density

variable [FiniteDimensional ℝ E]

open ContinuousLinearMap

theorem pull {f : F → G} (hf : Rapid f) (A B : E →L[ℝ] F) {t : ℝ}
    (h : Function.Injective (A + t • B)) :
    RapAt (fun s : ℝ ↦ fun x ↦ f (A x + s • B x)) t := by
  have ha := (RapAt.const hf t).pre_affine (A := fun s ↦ A + s • B) (b := fun _ ↦ 0)
    (.of_forall (fun _ ↦ contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)))
    (.of_forall (fun _ ↦ contDiffAt_const)) h
  simpa only [add_zero] using! ha

theorem compact {f : E → F} (hf : Rapid f) :
    ∃ g : ℕ → E → F,
      (∀ n, Rapid (g n) ∧ HasCompactSupport (g n) ∧ tsupport (g n) ⊆ tsupport f) ∧
      RapLim g atTop f := by
  obtain ⟨b,hb,hc,_,_,h⟩ := Param.cutoff (p := (0:E)) univ_mem
  let g (t : ℝ) (x : E) := b (t • x) • f x
  have hg (t : ℝ) : RapAt g t := by
    let A := inr ℝ E E
    let B := inl ℝ E E
    have he (s : ℝ) (x) : A x + s • B x = (s • x,x) := by ext <;> simp [A, B]
    have hi : Function.Injective (A + t • B) := by
      intro x y e
      change A x + t • B x = A y + t • B y at e
      rw [he, he] at e
      exact congrArg Prod.snd e
    have hp := pull (hb.tensor hf (lsmul ℝ ℝ)) A B hi
    simp only [he] at hp
    exact hp
  obtain ⟨u,_,hu,hl⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  refine ⟨fun n ↦ g (u n),
    fun n ↦ ⟨(hg _).rapid, ?_, tsupport_smul_subset_right (fun x ↦ b (u n • x)) f⟩, ?_⟩
  · let e := Units.mk0 _ (hu n).ne' • ContinuousLinearEquiv.refl ℝ E
    exact (hc.comp_homeomorph e.toHomeomorph).smul_right (f' := f)
  · have hz : g 0 = f := funext fun x ↦ by simp [g, h.self_of_nhds]
    have hlim := (hg 0).continuous.comp hl
    rwa [hz] at hlim

/-! ### Tensor tests

To see that tensor tests detect distributions, write
`h_t(x,y) = ∫ b(z) h(x+t z,y) dz`.
It tends to h since the integrand varies continuously as a Schwartz function
of (z,x,y). At nonzero t this is also a rapid integral of tensor tests:
`∫ b(z-x/t) h(t z,y) dz`.
-/

variable [FiniteDimensional ℝ F] {h : E × F → ℂ} {b : E → ℂ}

def family (b : E → ℂ) (h : E × F → ℂ) (t : ℝ) (p : E × E × F) : ℂ :=
  b p.1 * h (p.2.1 + t • p.1, p.2.2)

theorem family_at (hb : Rapid b) (hh : Rapid h) (t : ℝ) : RapAt (family b h) t := by
  let A := ContinuousLinearMap.id ℝ (E × E × F)
  let B := (inr ℝ E (E × F)).comp ((inl ℝ E F).comp (fst ℝ E (E × F)))
  have e (s : ℝ) (p) : A p + s • B p = (p.1, p.2.1 + s • p.1, p.2.2) := by
    ext <;> simp [A, B]
  have hi : Function.Injective (A + t • B) := by
    rintro ⟨z,x,y⟩ ⟨z',x',y'⟩ he
    simp only [add_apply, smul_apply, e, Prod.mk.injEq] at he
    obtain ⟨rfl,hx,rfl⟩ := he
    rw [add_right_cancel hx]
  have hp := pull (hb.tensor_mul hh) A B hi
  simp only [e] at hp
  exact hp

theorem shear {u : E × F → ℂ} (hu : Rapid u) (L : F →L[ℝ] E) :
    Rapid (fun p : E × F ↦ u (p.1 - L p.2, p.2)) := by
  let M := ((fst ℝ E F) - L.comp (snd ℝ E F)).prod (snd ℝ E F)
  refine hu.comp_inj (L := M) ?_
  rintro ⟨z,x⟩ ⟨z',x'⟩ h
  change (z - L x, x) = (z' - L x', x') at h
  obtain ⟨hz,rfl⟩ := Prod.mk.inj h
  rw [sub_left_inj.mp hz]

omit [FiniteDimensional ℝ E] in
theorem shear_slice (hb : Rapid b) {t : ℝ} (ht : t ≠ 0) (z : E) :
    Rapid (fun x ↦ b (z - t⁻¹ • x)) := by
  have hb' : Rapid (fun x ↦ b (z-x)) := by
    simpa only [neg_sub] using hb.reflect.translate z
  exact hb'.compCLE (Units.mk0 t⁻¹ (inv_ne_zero ht) • ContinuousLinearEquiv.refl ℝ E)

section
variable [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)]

def avg (b : E → ℂ) (h : E × F → ℂ) (t : ℝ) (p : E × F) : ℂ :=
  ∫ z, family b h t (z,p)

theorem avg_lim (hb : Rapid b) (hmass : ∫ z, b z = 1) (hh : Rapid h) :
    RapLim (avg b h) (𝓝[≠] 0) h := by
  have op : RapOp (fun (u : E × E × F → ℂ) p ↦ ∫ z, u (z,p)) :=
    rapObs_integral.innerObs.comp rapOp_swap
  have hl : RapLim (avg b h) (𝓝 0) (avg b h 0) :=
    op.lim (family_at hb hh 0).continuous
  have hz : avg b h 0 = h := funext fun p ↦ by
    simp only [avg, family, zero_smul, add_zero, Prod.mk.eta, integral_mul_const,
      hmass, one_mul]
  rw [hz] at hl
  exact hl.comp (tendsto_id.mono_left nhdsWithin_le_nhds)

theorem bump : ∃ b : E → ℂ, Rapid b ∧ ∫ z, b z = 1 := by
  obtain ⟨a,ha,_,_,h,he⟩ := Param.cutoff (p := (0:E)) univ_mem
  have hi : 0 < ∫ z, a z := integral_pos_of_integrable_nonneg_nonzero ha.continuous
    ha.integrable (fun z ↦ (h z).1) (he.self_of_nhds.trans_ne one_ne_zero)
  let c : ℂ := ↑(∫ z, a z)
  refine ⟨fun z ↦ c⁻¹ * a z, (ha.post Complex.ofRealCLM).smul c⁻¹, ?_⟩
  rw [integral_const_mul, integral_complex_ofReal, inv_mul_cancel₀]
  exact Complex.ofReal_ne_zero.mpr hi.ne'

end

theorem tensor_ext [CompleteSpace G] {S T : (E × F → ℂ) → G}
    (hS : RapObs S) (hT : RapObs T)
    (he : ∀ ⦃f : E → ℂ⦄ ⦃g : F → ℂ⦄, Rapid f → Rapid g →
      S (fun x ↦ f x.1 * g x.2) = T (fun x ↦ f x.1 * g x.2)) :
    ∀ ⦃h⦄, Rapid h → S h = T h := by
  intro h hh
  borelize E
  let : MeasureSpace E := ⟨Measure.addHaar⟩
  have : Measure.IsAddHaarMeasure (volume : Measure E) :=
    inferInstanceAs (Measure.IsAddHaarMeasure (Measure.addHaar (G := E)))
  obtain ⟨b,hb,hm⟩ := bump (E := E)
  have hl := avg_lim hb hm hh
  apply tendsto_nhds_unique_of_eventuallyEq (hS.lim hl) (hT.lim hl)
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
  let u (z : E) (p : E × F) := family b h t (z - t⁻¹ • p.1, p)
  have hu : RapInt u volume :=
    (shear (family_at hb hh t).rapid (t⁻¹ • fst ℝ E F)).rapInt_slice
  have hrep : avg b h t = fun p ↦ ∫ z, u z p :=
    funext fun p ↦ (integral_sub_right_eq_self (fun z ↦ family b h t (z,p)) _).symm
  rw [hrep, hS.integral hu, hT.integral hu]
  refine integral_congr_ae (.of_forall (fun z ↦ ?_))
  simp only [u, family, smul_sub, smul_inv_smul₀ ht, add_sub_cancel]
  exact he (shear_slice hb ht z) (hh.slice _)

theorem exchange {S : (E → ℂ) → ℂ} {T : (F → ℂ) → ℂ}
    (hS : RapObs S) (hT : RapObs T)
    (s : ∀ (c : ℂ) ⦃f⦄, Rapid f → S (c • f) = c • S f)
    (t : ∀ (c : ℂ) ⦃g⦄, Rapid g → T (c • g) = c • T g)
    {h : E × F → ℂ} (hh : Rapid h) :
    S (fun x ↦ T (fun y ↦ h (x, y))) = T (fun y ↦ S (fun x ↦ h (x, y))) := by
  refine tensor_ext (hS.comp hT.innerObs) (hT.comp (hS.innerObs.comp rapOp_swap)) ?_ hh
  intro f g hf hg
  have e₁ : (fun x ↦ T (fun y ↦ f x * g y)) = T g • f :=
    funext fun x ↦ (t (f x) hg).trans (mul_comm ..)
  have e₂ : (fun y ↦ S (fun x ↦ f x * g y)) = S f • g := by
    funext y
    simp_rw [mul_comm _ (g y)]
    exact (s (g y) hf).trans (mul_comm ..)
  rw [e₁, e₂, s _ hf, t _ hg]
  exact mul_comm ..

end Density

theorem density : SchContract.Density where
  compact_approx := Density.compact
  ext_tensor := Density.tensor_ext
  exchange := Density.exchange

public theorem provider : SchAPI where
  toFourier := fourier
  toDensity := density

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.SchProof.provider

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.SchProof
