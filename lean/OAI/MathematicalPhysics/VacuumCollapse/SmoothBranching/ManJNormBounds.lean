module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Quantitative calculus on jet norms

* Bilinear products
* Composition
* Regularity and bounds via partial derivatives
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

noncomputable section

open Extensions

open _root_.Filter Topology _root_.Set
open scoped _root_.ContDiff

variable {E F G H : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]
variable [NormedAddCommGroup H] [NormedSpace ℝ H]

variable {k : ℕ} {ι : Type*} [Fintype ι]

section

variable {x : E} {s : Set E}

private theorem localize {f : E → F} (hx : x ∈ s)
    (hf : ContDiffWithinAt ℝ k f s x) {P : E → Prop}
    (hp : ∀ᶠ y in 𝓝[s] x, P y) :
    ∃ u, IsOpen u ∧ x ∈ u ∧ ContDiffOn ℝ k f (s ∩ u) ∧ (∀ y ∈ s ∩ u, P y) := by
  have h := hf.eventually (by simp)
  rw [insert_eq_of_mem hx] at h
  obtain ⟨u, hu, ho, hxu⟩ := mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp (h.and hp))
  exact ⟨u, ho, hxu, fun _ hy => (hu hy.2 hy.1).1.mono inter_subset_left,
    fun _ hy => (hu hy.2 hy.1).2⟩

/-! ### Bilinear products -/

section Bilinear

variable {f : E → F} {g : E → G}

theorem norm_iteratedFDerivWithin_bilinear_le (hs : UniqueDiffOn ℝ s) (hx : x ∈ s)
    (B : F →L[ℝ] G →L[ℝ] H) (hf : ContDiffWithinAt ℝ k f s x)
    (hg : ContDiffWithinAt ℝ k g s x) :
    ‖iteratedFDerivWithin ℝ k (fun y => B (f y) (g y)) s x‖ ≤
      ‖B‖ * ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
        ‖iteratedFDerivWithin ℝ i f s x‖ * ‖iteratedFDerivWithin ℝ (k - i) g s x‖ := by
  have h := hg.eventually (by simp)
  rw [insert_eq_of_mem hx] at h
  obtain ⟨u, ho, hxu, hf', h'⟩ := localize hx hf h
  have hg' : ContDiffOn ℝ k g (s ∩ u) :=
    fun y hy => (h' y hy).mono inter_subset_left
  simpa only [iteratedFDerivWithin_inter (ho.mem_nhds hxu)] using
    B.norm_iteratedFDerivWithin_le_of_bilinear hf' hg' (hs.inter ho) ⟨hx, hxu⟩ le_rfl

theorem norm_iteratedFDeriv_bilinear_le
    (B : F →L[ℝ] G →L[ℝ] H) (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g x) :
    ‖iteratedFDeriv ℝ k (fun y => B (f y) (g y)) x‖ ≤
      ‖B‖ * ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (k - i) g x‖ := by
  simpa only [iteratedFDerivWithin_univ] using
    norm_iteratedFDerivWithin_bilinear_le uniqueDiffOn_univ (mem_univ _) B
      hf.contDiffWithinAt hg.contDiffWithinAt

private theorem conv_le {j k : ℕ} (hj : j ≤ k) {A D : ℝ} {a d : ℕ → ℝ}
    (hA : ∀ i ≤ k, a i ≤ A) (hD : ∀ i ≤ k, d i ≤ D)
    (ha : ∀ i, 0 ≤ a i) (hd : ∀ i, 0 ≤ d i) :
    (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * a i * d (j - i)) ≤ 2 ^ k * A * D := by
  have hA0 := (ha k).trans (hA k le_rfl)
  have hD0 := (hd k).trans (hD k le_rfl)
  calc
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * A * D := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hij : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (hA i (hij.trans hj)) (Nat.cast_nonneg _))
        (hD _ ((Nat.sub_le _ _).trans hj)) (hd _) (mul_nonneg (Nat.cast_nonneg _) hA0)
    _ = 2 ^ j * A * D := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum,
        Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) hj) hA0) hD0

theorem jnormWithin_bilinear (hs : UniqueDiffOn ℝ s) (hx : x ∈ s)
    (B : F →L[ℝ] G →L[ℝ] H)
    (hf : ContDiffWithinAt ℝ k f s x) (hg : ContDiffWithinAt ℝ k g s x) :
    jnormWithin k (fun y => B (f y) (g y)) s x ≤
      ‖B‖ * (2 ^ k * jnormWithin k f s x * jnormWithin k g s x) := by
  refine jnormWithin_le_iff.mpr fun j hj => ?_
  have hj' : (j : WithTop ℕ∞) ≤ k := by exact_mod_cast hj
  refine (norm_iteratedFDerivWithin_bilinear_le hs hx B (hf.of_le hj') (hg.of_le hj')).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg B)
  exact conv_le hj (jnormWithin_le_iff.mp le_rfl) (jnormWithin_le_iff.mp le_rfl)
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)

theorem jnorm_bilinear (B : F →L[ℝ] G →L[ℝ] H)
    (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g x) :
    jnorm k (fun y => B (f y) (g y)) x ≤
      ‖B‖ * (2 ^ k * jnorm k f x * jnorm k g x) :=
  jnormWithin_bilinear uniqueDiffOn_univ (mem_univ _) B hf.contDiffWithinAt hg.contDiffWithinAt

theorem jnormWithin_bilinear_of_le_one (hs : UniqueDiffOn ℝ s) (hx : x ∈ s)
    (B : F →L[ℝ] G →L[ℝ] H) (hB : ‖B‖ ≤ 1)
    (hf : ContDiffWithinAt ℝ k f s x) (hg : ContDiffWithinAt ℝ k g s x) :
    jnormWithin k (fun y => B (f y) (g y)) s x ≤
      2 ^ k * jnormWithin k f s x * jnormWithin k g s x :=
  (jnormWithin_bilinear hs hx B hf hg).trans (mul_le_of_le_one_left
    (mul_nonneg (mul_nonneg (by positivity) (jnormWithin_nonneg ..)) (jnormWithin_nonneg ..)) hB)

theorem jnorm_bilinear_of_le_one (B : F →L[ℝ] G →L[ℝ] H) (hB : ‖B‖ ≤ 1)
    (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g x) :
    jnorm k (fun y => B (f y) (g y)) x ≤ 2 ^ k * jnorm k f x * jnorm k g x :=
  (jnorm_bilinear B hf hg).trans (mul_le_of_le_one_left
    (mul_nonneg (mul_nonneg (by positivity) (jnorm_nonneg ..)) (jnorm_nonneg ..)) hB)

end Bilinear

section

variable {f : E → ℝ} {g : E → G}

@[to_fun jnormWithin_fun_smul]
theorem jnormWithin_smul (hs : UniqueDiffOn ℝ s) (hx : x ∈ s)
    (hf : ContDiffWithinAt ℝ k f s x) (hg : ContDiffWithinAt ℝ k g s x) :
    jnormWithin k (f • g) s x ≤ 2 ^ k * jnormWithin k f s x * jnormWithin k g s x :=
  jnormWithin_bilinear_of_le_one hs hx (ContinuousLinearMap.lsmul ℝ ℝ)
    ContinuousLinearMap.opNorm_lsmul_le hf hg

@[to_fun jnorm_fun_smul]
theorem jnorm_smul (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g x) :
    jnorm k (f • g) x ≤ 2 ^ k * jnorm k f x * jnorm k g x :=
  jnormWithin_smul uniqueDiffOn_univ (mem_univ _) hf.contDiffWithinAt hg.contDiffWithinAt

end

section

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] {f g : E → R}

@[to_fun jnormWithin_fun_mul]
theorem jnormWithin_mul (hs : UniqueDiffOn ℝ s) (hx : x ∈ s)
    (hf : ContDiffWithinAt ℝ k f s x) (hg : ContDiffWithinAt ℝ k g s x) :
    jnormWithin k (f * g) s x ≤ 2 ^ k * jnormWithin k f s x * jnormWithin k g s x :=
  jnormWithin_bilinear_of_le_one hs hx (ContinuousLinearMap.mul ℝ R)
    (ContinuousLinearMap.opNorm_mul_le ..) hf hg

@[to_fun jnorm_fun_mul]
theorem jnorm_mul (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g x) :
    jnorm k (f * g) x ≤ 2 ^ k * jnorm k f x * jnorm k g x :=
  jnormWithin_mul uniqueDiffOn_univ (mem_univ _) hf.contDiffWithinAt hg.contDiffWithinAt

end

section

variable {f : E → (G →L[ℝ] H)} {g : E → G}

theorem jnormWithin_clm_apply (hs : UniqueDiffOn ℝ s) (hx : x ∈ s)
    (hf : ContDiffWithinAt ℝ k f s x) (hg : ContDiffWithinAt ℝ k g s x) :
    jnormWithin k (fun y => f y (g y)) s x ≤ 2 ^ k * jnormWithin k f s x * jnormWithin k g s x :=
  jnormWithin_bilinear_of_le_one hs hx (ContinuousLinearMap.id ℝ (G →L[ℝ] H))
    ContinuousLinearMap.norm_id_le hf hg

theorem jnorm_clm_apply (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g x) :
    jnorm k (fun y => f y (g y)) x ≤ 2 ^ k * jnorm k f x * jnorm k g x :=
  jnormWithin_clm_apply uniqueDiffOn_univ (mem_univ _) hf.contDiffWithinAt hg.contDiffWithinAt

end

/-! ### Composition -/

section Comp

variable {f : E → F} {g : F → G} {t : Set F} {C D : ℝ}

theorem norm_iteratedFDerivWithin_comp_le_at (hs : UniqueDiffOn ℝ s)
    (ht : UniqueDiffOn ℝ t) (hx : x ∈ s)
    (hg : ContDiffWithinAt ℝ k g t (f x)) (hf : ContDiffWithinAt ℝ k f s x)
    (hm : ∀ᶠ y in 𝓝[s] x, f y ∈ t)
    (hC : ∀ i ≤ k, ‖iteratedFDerivWithin ℝ i g t (f x)‖ ≤ C)
    (hD : ∀ i, 1 ≤ i → i ≤ k → ‖iteratedFDerivWithin ℝ i f s x‖ ≤ D ^ i) :
    ‖iteratedFDerivWithin ℝ k (g ∘ f) s x‖ ≤ k.factorial * C * D ^ k := by
  have hfx : f x ∈ t := show x ∈ f ⁻¹' t from mem_of_mem_nhdsWithin hx hm
  obtain ⟨v, hv, hxv, hg', -⟩ := localize hfx hg (eventually_true _)
  have hm' : ∀ᶠ y in 𝓝[s] x, f y ∈ t ∩ v :=
    hm.and (hf.continuousWithinAt.eventually (hv.mem_nhds hxv))
  obtain ⟨u, hu, hxu, hf', h⟩ := localize hx hf hm'
  rw [← iteratedFDerivWithin_inter (hu.mem_nhds hxu)]
  refine norm_iteratedFDerivWithin_comp_le hg' hf' le_rfl (ht.inter hv) (hs.inter hu)
    (fun y => h y) ⟨hx, hxu⟩ ?_ ?_
  · simp only [iteratedFDerivWithin_inter (hv.mem_nhds hxv)]
    exact hC
  · simp only [iteratedFDerivWithin_inter (hu.mem_nhds hxu)]
    exact hD

theorem norm_iteratedFDeriv_comp_le_at
    (hg : ContDiffAt ℝ k g (f x)) (hf : ContDiffAt ℝ k f x)
    (hC : ∀ i ≤ k, ‖iteratedFDeriv ℝ i g (f x)‖ ≤ C)
    (hD : ∀ i, 1 ≤ i → i ≤ k → ‖iteratedFDeriv ℝ i f x‖ ≤ D ^ i) :
    ‖iteratedFDeriv ℝ k (g ∘ f) x‖ ≤ k.factorial * C * D ^ k := by
  simp only [← iteratedFDerivWithin_univ] at hC hD ⊢
  exact norm_iteratedFDerivWithin_comp_le_at uniqueDiffOn_univ uniqueDiffOn_univ
    (mem_univ _) hg.contDiffWithinAt hf.contDiffWithinAt
    (Eventually.of_forall fun _ => mem_univ _) hC hD

theorem jnormWithin_comp' (hs : UniqueDiffOn ℝ s) (ht : UniqueDiffOn ℝ t) (hx : x ∈ s)
    (hg : ContDiffWithinAt ℝ k g t (f x)) (hf : ContDiffWithinAt ℝ k f s x)
    (hm : ∀ᶠ y in 𝓝[s] x, f y ∈ t) (hD : 1 ≤ D)
    (h : ∀ i, 1 ≤ i → i ≤ k → ‖iteratedFDerivWithin ℝ i f s x‖ ≤ D ^ i) :
    jnormWithin k (g ∘ f) s x ≤ k.factorial * jnormWithin k g t (f x) * D ^ k := by
  refine jnormWithin_le_iff.mpr fun i hi => ?_
  have hi' : (i : WithTop ℕ∞) ≤ k := by exact_mod_cast hi
  refine (norm_iteratedFDerivWithin_comp_le_at hs ht hx (hg.of_le hi') (hf.of_le hi') hm
    (fun _ hj => iteratedFDerivWithin_le_jnormWithin (hj.trans hi))
    (fun _ hj hj' => h _ hj (hj'.trans hi))).trans ?_
  have hg0 := jnormWithin_nonneg k g t (f x)
  exact mul_le_mul
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.factorial_le hi)) hg0)
    (pow_le_pow_right₀ hD hi) (pow_nonneg (zero_le_one.trans hD) _)
    (mul_nonneg (Nat.cast_nonneg _) hg0)

theorem jnorm_comp' (hg : ContDiffAt ℝ k g (f x)) (hf : ContDiffAt ℝ k f x)
    (hD : 1 ≤ D) (h : ∀ i, 1 ≤ i → i ≤ k → ‖iteratedFDeriv ℝ i f x‖ ≤ D ^ i) :
    jnorm k (g ∘ f) x ≤ k.factorial * jnorm k g (f x) * D ^ k := by
  simp only [← iteratedFDerivWithin_univ] at h
  exact jnormWithin_comp' uniqueDiffOn_univ uniqueDiffOn_univ (mem_univ _)
    hg.contDiffWithinAt hf.contDiffWithinAt (Eventually.of_forall fun _ => mem_univ _) hD h

theorem jnormWithin_comp (hs : UniqueDiffOn ℝ s) (ht : UniqueDiffOn ℝ t) (hx : x ∈ s)
    (hg : ContDiffWithinAt ℝ k g t (f x)) (hf : ContDiffWithinAt ℝ k f s x)
    (hm : ∀ᶠ y in 𝓝[s] x, f y ∈ t) :
    jnormWithin k (g ∘ f) s x ≤
      k.factorial * jnormWithin k g t (f x) * max 1 (jnormWithin k f s x) ^ k :=
  jnormWithin_comp' hs ht hx hg hf hm (le_max_left ..) fun _ hi hi' =>
    (iteratedFDerivWithin_le_jnormWithin hi').trans ((le_max_right ..).trans
      (le_self_pow₀ (le_max_left ..) (Nat.ne_zero_of_lt hi)))

theorem jnorm_comp (hg : ContDiffAt ℝ k g (f x)) (hf : ContDiffAt ℝ k f x) :
    jnorm k (g ∘ f) x ≤ k.factorial * jnorm k g (f x) * max 1 (jnorm k f x) ^ k :=
  jnormWithin_comp uniqueDiffOn_univ uniqueDiffOn_univ (mem_univ _)
    hg.contDiffWithinAt hf.contDiffWithinAt (Eventually.of_forall fun _ => mem_univ _)

end Comp

/-! ### Reconstructing a linear map from basis values -/

section Basis

open ContinuousLinearMap

/-- Insert a single column in a linear map. -/
def columnL (ι : Type*) [Fintype ι] (F : Type*) [NormedAddCommGroup F]
    [NormedSpace ℝ F] (i : ι) : F →L[ℝ] (ι → ℝ) →L[ℝ] F :=
  smulRightL ℝ (ι → ℝ) F (proj i)

theorem columnL_apply (i : ι) (w : F) (v : ι → ℝ) :
    columnL ι F i w v = v i • w := rfl

theorem norm_columnL_le (i : ι) : ‖columnL ι F i‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun w => ?_
  rw [one_mul]
  refine opNorm_le_bound _ (norm_nonneg w) fun v => ?_
  rw [columnL_apply, mul_comm]
  exact (norm_smul_le _ _).trans
    (mul_le_mul_of_nonneg_right (norm_le_pi_norm v i) (norm_nonneg _))

variable [DecidableEq ι]

theorem clm_eq_sum_columnL (L : (ι → ℝ) →L[ℝ] F) :
    L = ∑ i, columnL ι F i (L (Pi.single i 1)) := by
  ext v
  rw [sum_apply]
  exact clm_apply_eq_sum L v

variable {g : E → (ι → ℝ) →L[ℝ] F}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem expand_columns (g : E → (ι → ℝ) →L[ℝ] F) :
    g = fun y => ∑ i, columnL ι F i (g y (Pi.single i 1)) :=
  funext fun y => clm_eq_sum_columnL (g y)

private theorem cd_column {n : WithTop ℕ∞} {i : ι}
    (h : ContDiffWithinAt ℝ n (fun y => g y (Pi.single i 1)) s x) :
    ContDiffWithinAt ℝ n (fun y => columnL ι F i (g y (Pi.single i 1))) s x :=
  (columnL ι F i).contDiff.contDiffAt.comp_contDiffWithinAt x h

theorem contDiffWithinAt_clm_of_single {n : WithTop ℕ∞}
    (h : ∀ i, ContDiffWithinAt ℝ n (fun y => g y (Pi.single i 1)) s x) :
    ContDiffWithinAt ℝ n g s x := by
  rw [expand_columns g]
  exact ContDiffWithinAt.sum fun i _ => cd_column (h i)

theorem jnormWithin_clm_le_sum_single (hs : UniqueDiffOn ℝ s) (hx : x ∈ s)
    (h : ∀ i, ContDiffWithinAt ℝ k (fun y => g y (Pi.single i 1)) s x) :
    jnormWithin k g s x ≤ ∑ i, jnormWithin k (fun y => g y (Pi.single i 1)) s x := by
  conv_lhs => rw [expand_columns g]
  refine (jnormWithin_fun_sum hs hx (fun i _ => cd_column (h i))).trans ?_
  exact Finset.sum_le_sum fun i _ =>
    jnormWithin_clm_comp_of_le_one (columnL ι F i) hs hx (h i) (norm_columnL_le i)

end Basis

end

variable [DecidableEq ι]
variable {f : (ι → ℝ) → F} {s : Set (ι → ℝ)} {x : ι → ℝ}

/-! ### Regularity via partial derivatives -/

section Regularity

variable {n : WithTop ℕ∞}

theorem contDiffOn_succ_of_pdWithin (hn : n ≠ ⊤)
    (hf : DifferentiableOn ℝ f s)
    (h : ∀ i, ContDiffOn ℝ n (pdWithin s i f) s) :
    ContDiffOn ℝ (n + 1) f s :=
  contDiffOn_succ_of_fderivWithin hf (fun he => (hn he).elim) fun x hx =>
    contDiffWithinAt_clm_of_single fun i => h i x hx

theorem contDiffOn_succ_of_pd (hs : IsOpen s) (hn : n ≠ ⊤)
    (hf : DifferentiableOn ℝ f s)
    (h : ∀ i, ContDiffOn ℝ n (pd i f) s) :
    ContDiffOn ℝ (n + 1) f s :=
  (contDiffOn_succ_iff_fderiv_of_isOpen hs).mpr
    ⟨hf, fun he => (hn he).elim, fun x hx => contDiffWithinAt_clm_of_single fun i => h i x hx⟩

theorem contDiff_succ_of_pd (hn : n ≠ ⊤)
    (hf : Differentiable ℝ f)
    (h : ∀ i, ContDiff ℝ n (pd i f)) :
    ContDiff ℝ (n + 1) f :=
  contDiffOn_univ.mp (contDiffOn_succ_of_pd isOpen_univ hn hf.differentiableOn
    (fun i => (h i).contDiffOn))

theorem contDiffWithinAt_succ_of_pdWithin (hx : x ∈ s)
    (hf : ∀ᶠ y in 𝓝[s] x, DifferentiableWithinAt ℝ f s y)
    (h : ∀ i, ContDiffWithinAt ℝ k (pdWithin s i f) s x) :
    ContDiffWithinAt ℝ (k + 1) f s x := by
  rw [contDiffWithinAt_succ_iff_hasFDerivWithinAt' (by simp), insert_eq_of_mem hx]
  refine ⟨s ∩ {y | DifferentiableWithinAt ℝ f s y}, inter_mem self_mem_nhdsWithin hf,
    inter_subset_left, ?_, fderivWithin ℝ f s, fun _ hy => hy.2.hasFDerivWithinAt,
    contDiffWithinAt_clm_of_single h⟩
  simp

theorem contDiffAt_succ_of_pd
    (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y)
    (h : ∀ i, ContDiffAt ℝ k (pd i f) x) :
    ContDiffAt ℝ (k + 1) f x :=
  contDiffAt_succ_iff_hasFDerivAt.mpr
    ⟨fderiv ℝ f, ⟨{y | DifferentiableAt ℝ f y}, hf,
      fun _ hy => DifferentiableAt.hasFDerivAt hy⟩, contDiffWithinAt_clm_of_single h⟩

end Regularity

/-! ### Jet control and partial derivatives -/

theorem jnormWithin_pdWithin (hs : UniqueDiffOn ℝ s) (hx : x ∈ s)
    (hf : ContDiffWithinAt ℝ (k + 1) f s x) (i : ι) :
    jnormWithin k (pdWithin s i f) s x ≤ jnormWithin (k + 1) f s x := by
  refine le_trans ?_ (jnormWithin_fderivWithin_le hs hx)
  have h := jnormWithin_clm_apply_const hs hx
    (hf.fderivWithin_right hs le_rfl hx) (Pi.single i 1)
  rw [Pi.norm_single, norm_one, one_mul] at h
  exact h

theorem jnorm_pd (hf : ContDiffAt ℝ (k + 1) f x) (i : ι) :
    jnorm k (pd i f) x ≤ jnorm (k + 1) f x := by
  rw [← pdWithin_univ]
  exact jnormWithin_pdWithin uniqueDiffOn_univ (mem_univ _) hf i

theorem jnormWithin_succ_le_of_pdWithin (hs : UniqueDiffOn ℝ s) (hx : x ∈ s)
    (h : ∀ i, ContDiffWithinAt ℝ k (pdWithin s i f) s x) :
    jnormWithin (k + 1) f s x ≤ max ‖f x‖ (∑ i, jnormWithin k (pdWithin s i f) s x) := by
  rw [jnormWithin_succ' hs hx]
  exact max_le_max le_rfl (jnormWithin_clm_le_sum_single hs hx h)

theorem jnorm_succ_le_of_pd (h : ∀ i, ContDiffAt ℝ k (pd i f) x) :
    jnorm (k + 1) f x ≤ max ‖f x‖ (∑ i, jnorm k (pd i f) x) := by
  simp only [← pdWithin_univ] at h ⊢
  exact jnormWithin_succ_le_of_pdWithin uniqueDiffOn_univ (mem_univ _) h

variable {l : List ι}

theorem jnormWithin_pdsWithin (hs : UniqueDiffOn ℝ s) (hx : x ∈ s)
    (hf : ContDiffWithinAt ℝ (k + l.length) f s x) :
    jnormWithin k (pdsWithin s l f) s x ≤ jnormWithin (k + l.length) f s x := by
  induction l generalizing k with
  | nil => exact le_rfl
  | cons i l ih =>
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_comm _ 1, ← add_assoc] at hf
    rw [pdsWithin_cons, List.length_cons, add_comm _ 1, ← add_assoc]
    refine (jnormWithin_pdWithin hs hx (hf.pdsWithin hs hx l le_rfl) i).trans ?_
    exact ih (by rwa [Nat.cast_add, Nat.cast_one])

theorem jnorm_pds (hf : ContDiffAt ℝ (k + l.length) f x) :
    jnorm k (pds l f) x ≤ jnorm (k + l.length) f x := by
  rw [← pdsWithin_univ]
  exact jnormWithin_pdsWithin uniqueDiffOn_univ (mem_univ _) hf

theorem norm_pdsWithin_le_jnormWithin (hs : UniqueDiffOn ℝ s) (hx : x ∈ s)
    (hf : ContDiffWithinAt ℝ k f s x) (hl : l.length ≤ k) :
    ‖pdsWithin s l f x‖ ≤ jnormWithin k f s x :=
  (norm_pdsWithin_le hs hx (hf.of_le (Nat.cast_le.mpr hl))).trans
    (iteratedFDerivWithin_le_jnormWithin hl)

theorem norm_pds_le_jnorm
    (hf : ContDiffAt ℝ k f x) (hl : l.length ≤ k) :
    ‖pds l f x‖ ≤ jnorm k f x :=
  (norm_pds_le (hf.of_le (Nat.cast_le.mpr hl))).trans
    (iteratedFDeriv_le_jnorm hl)

theorem jnormWithin_le_of_pdsWithin {M : ℝ}
    (hs : UniqueDiffOn ℝ s) (hx : x ∈ s) (hf : ContDiffWithinAt ℝ k f s x)
    (h : ∀ l : List ι, l.length ≤ k → ‖pdsWithin s l f x‖ ≤ M) :
    jnormWithin k f s x ≤ max 1 (Fintype.card ι : ℝ) ^ k * M := by
  have hM := (norm_nonneg _).trans (h [] k.zero_le)
  refine jnormWithin_le_iff.mpr fun i hi => ?_
  refine (norm_iteratedFDerivWithin_le_of_pdsWithin hs hx (hf.of_le (Nat.cast_le.mpr hi))
    (fun l hl => h l (hl.le.trans hi))).trans ?_
  exact mul_le_mul_of_nonneg_right
    ((pow_le_pow_left₀ (Nat.cast_nonneg _) (le_max_right ..) i).trans
      (pow_le_pow_right₀ (le_max_left ..) hi)) hM

theorem jnorm_le_of_pds {M : ℝ} (hf : ContDiffAt ℝ k f x)
    (h : ∀ l : List ι, l.length ≤ k → ‖pds l f x‖ ≤ M) :
    jnorm k f x ≤ max 1 (Fintype.card ι : ℝ) ^ k * M := by
  simp only [← pdsWithin_univ] at h
  exact jnormWithin_le_of_pdsWithin uniqueDiffOn_univ (mem_univ _) hf h

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
