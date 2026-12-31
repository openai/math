module

public import OAI.Analysis.VectorCalculus.DifferentialOperators

/-!
# Vector identities

Calculus of dot and cross products, advection (complex-linear extension
in the advecting vector), Laplacian, curl identities.
-/

open OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section

namespace VectorCalculus
open Filter Topology
open scoped FastVector FastNormed ContDiff

variable {d : ℕ} {𝕜 : Type} [RCLike 𝕜] {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ## Regularity and derivatives of products -/

section

variable {m n : ℕ} {k : ℕ∞ω} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] {x : X}

section
variable {f : X → V n 𝕜} {g : X → V n 𝕜}

theorem contDiffAt_dot (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g x) :
    ContDiffAt ℝ k (fun y => dot (f y) (g y)) x :=
  contDiffAt_bil_apply (hf := hf) (dotCLM 𝕜) hg

theorem contDiff_dot (hf : ContDiff ℝ k f) (hg : ContDiff ℝ k g) :
    ContDiff ℝ k (fun y => dot (f y) (g y)) :=
  contDiff_bil_apply (hf := hf) (dotCLM 𝕜) hg

theorem differentiableAt_dot (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun y => dot (f y) (g y)) x :=
  differentiableAt_bil_apply (hf := hf) (dotCLM 𝕜) hg

end

theorem partialDeriv_dot (i : Fin d) {x : V d} {f : V d → V n 𝕜} {g : V d → V n 𝕜}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv i (fun y => dot (f y) (g y)) x = dot (partialDeriv i f x) (g x) +
      dot (f x) (partialDeriv i g x) :=
  partialDeriv_bil i (dotCLM 𝕜) hf hg

section
variable {f : X → V 3 𝕜} {g : X → V 3 𝕜}

theorem contDiffAt_cross (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g x) :
    ContDiffAt ℝ k (fun y => cross (f y) (g y)) x :=
  contDiffAt_bil_apply (hf := hf) (crossCLM 𝕜) hg

theorem contDiff_cross (hf : ContDiff ℝ k f) (hg : ContDiff ℝ k g) :
    ContDiff ℝ k (fun y => cross (f y) (g y)) :=
  contDiff_bil_apply (hf := hf) (crossCLM 𝕜) hg

theorem differentiableAt_cross (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun y => cross (f y) (g y)) x :=
  differentiableAt_bil_apply (hf := hf) (crossCLM 𝕜) hg

end

theorem partialDeriv_cross (i : Fin d) {x : V d} {f : V d → V 3 𝕜} {g : V d → V 3 𝕜}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv i (fun y => cross (f y) (g y)) x = cross (partialDeriv i f x) (g x) +
      cross (f x) (partialDeriv i g x) :=
  partialDeriv_bil i (crossCLM 𝕜) hf hg

theorem partialDeriv_outer (i : Fin d) {x : V d} {f : V d → V m 𝕜} {g : V d → V n 𝕜}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv i (fun y => outer (f y) (g y)) x = outer (partialDeriv i f x) (g x) +
      outer (f x) (partialDeriv i g x) :=
  partialDeriv_bil i (outerCLM 𝕜) hf hg

section
variable {f : X → E →L[𝕜] F} {g : X → E}

theorem contDiffAt_clm_eval (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g x) :
    ContDiffAt ℝ k (fun y => f y (g y)) x :=
  contDiffAt_bil_apply (hf := hf) (ContinuousLinearMap.id 𝕜 _) hg

end

theorem partialDeriv_clm_eval (i : Fin d) {x : V d} {f : V d → E →L[𝕜] F} {g : V d → E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv i (fun y => f y (g y)) x = (partialDeriv i f x) (g x) +
      (f x) (partialDeriv i g x) :=
  partialDeriv_bil i (ContinuousLinearMap.id 𝕜 _) hf hg

end

/-! ## Advection -/

section

variable {m : ℕ} {k n : ℕ∞ω} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem advect_eq_fderiv (u : V d → V d) (f : V d → E) (x : V d) :
    advect u f x = fderiv ℝ f x (u x) :=
  (fderiv_eq_sum_partialDeriv ..).symm

variable [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] [NormedSpace 𝕜 G]
variable (u v : V d → V d 𝕜) (f : V d → E) (x : V d)

theorem advect_eq_dot (f : V d → 𝕜) (x : V d) : advect u f x = dot (u x) (grad f x) := rfl

theorem advect_eq_jacobian (f : V d → V m 𝕜) (x : V d) : advect u f x = jacobian f x (u x) := by
  conv_rhs => rw [← sum_unitVec (u x)]
  simp [advect]

theorem advect_ofRealVec (u : V d → V d) (f : V d → E) (x : V d) :
    advect (fun y => ofRealVec 𝕜 (u y)) f x = advect u f x := by simp [advect]

theorem advect_unitVec (i : Fin d) (f : V d → E) (x : V d) :
    advect (fun _ => (unitVec i : V d 𝕜)) f x = partialDeriv i f x := by simp [advect]

theorem advect_norm_le :
    ‖advect u f x‖ ≤ ‖u x‖ * ∑ i, ‖partialDeriv i f x‖ := by
  rw [Finset.mul_sum]
  refine norm_sum_le_of_le _ fun i _ => ?_
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le _ _) (norm_nonneg _)

@[simp] theorem advect_zero_left : advect (0 : V d → V d 𝕜) f = 0 := by ext; simp [advect]

@[simp] theorem advect_zero_right : advect u (0 : V d → E) = 0 := by ext; simp [advect]

@[simp] theorem advect_const (c : E) (x : V d) : advect u (fun _ => c) x = 0 := by simp [advect]

theorem advect_neg_left :
    advect (fun y => -u y) f x = -advect u f x := by simp [advect]

theorem advect_neg_right :
    advect u (fun y => -f y) x = -advect u f x := by simp [advect, partialDeriv_neg]

theorem advect_add_left :
    advect (fun y => u y + v y) f x = advect u f x + advect v f x := by
  simp [advect, add_smul, Finset.sum_add_distrib]

theorem advect_sub_left :
    advect (fun y => u y - v y) f x = advect u f x - advect v f x := by
  simp [advect, sub_smul, Finset.sum_sub_distrib]

theorem advect_smul_left (c : V d → 𝕜) (x : V d) :
    advect (fun y => c y • u y) f x = c x • advect u f x := by
  simp [advect, mul_smul, Finset.smul_sum]

theorem advect_const_smul_right (c : 𝕜) (x : V d) :
    advect u (fun y => c • f y) x = c • advect u f x := by
  simp_rw [advect, partialDeriv_const_smul, Finset.smul_sum, smul_comm _ c]

theorem advect_comp_add_left (b : V d) (x : V d) :
    advect (fun y => u (b + y)) (fun y => f (b + y)) x = advect u f (b + x) := by
  simp_rw [advect, partialDeriv_comp_add_left]

theorem advect_comp_add_right (b : V d) (x : V d) :
    advect (fun y => u (y + b)) (fun y => f (y + b)) x = advect u f (x + b) := by
  simp_rw [advect, partialDeriv_comp_add_right]

theorem advect_comp_smul (r : ℝ) (x : V d) :
    advect (fun y => u (r • y)) (fun y => f (r • y)) x = r • advect u f (r • x) := by
  simp_rw [advect, partialDeriv_comp_smul, Finset.smul_sum, smul_comm _ r]

variable {f x} {g : V d → E}

theorem advect_add_right (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    advect u (fun y => f y + g y) x = advect u f x + advect u g x := by
  simp [advect, partialDeriv_add _ hf hg, smul_add, Finset.sum_add_distrib]

theorem advect_sub_right (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    advect u (fun y => f y - g y) x = advect u f x - advect u g x := by
  simp [advect, partialDeriv_sub _ hf hg, smul_sub, Finset.sum_sub_distrib]

theorem advect_clm (L : E →L[𝕜] F) (hf : DifferentiableAt ℝ f x) :
    advect u (fun y => L (f y)) x = L (advect u f x) := by
  simp [advect, partialDeriv_clm _ L hf]

theorem advect_bil (B : E →L[𝕜] F →L[𝕜] G) {g : V d → F}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    advect u (fun y => B (f y) (g y)) x = B (advect u f x) (g x) + B (f x) (advect u g x) := by
  simp [advect, partialDeriv_bil _ B hf hg, smul_add, Finset.sum_add_distrib, sum_apply]

theorem advect_smul {c : V d → 𝕜} (hc : DifferentiableAt ℝ c x) (hf : DifferentiableAt ℝ f x) :
    advect u (fun y => c y • f y) x = advect u c x • f x + c x • advect u f x :=
  advect_bil u (ContinuousLinearMap.lsmul 𝕜 𝕜) hc hf

variable {u v}

theorem advect_congr (hu : u x = v x) (hf : f =ᶠ[𝓝 x] g) :
    advect u f x = advect v g x := by simp_rw [advect, hu, partialDeriv_eq_of_eventuallyEq hf]

theorem eventuallyEq_advect (hu : u =ᶠ[𝓝 x] v) (hf : f =ᶠ[𝓝 x] g) :
    advect u f =ᶠ[𝓝 x] advect v g :=
  (hu.and hf.eventuallyEq_nhds).mono fun _ h => advect_congr h.1 h.2

theorem tsupport_advect_left : tsupport (advect u f) ⊆ tsupport u :=
  tsupport_of_local fun x hx => by simp [advect, hx.eq_of_nhds]

theorem tsupport_advect_right : tsupport (advect u f) ⊆ tsupport f :=
  tsupport_of_local fun x hx => by rw [advect_congr rfl hx, advect_zero_right]; rfl

theorem hasCompactSupport_advect_left (hu : HasCompactSupport u) :
    HasCompactSupport (advect u f) :=
  hu.of_isClosed_subset (isClosed_tsupport _) tsupport_advect_left

theorem hasCompactSupport_advect_right (hf : HasCompactSupport f) :
    HasCompactSupport (advect u f) :=
  hf.of_isClosed_subset (isClosed_tsupport _) tsupport_advect_right

theorem contDiffAt_vec_coord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → V d 𝕜} {x : E} (hu : ContDiffAt ℝ k u x) (i : Fin d) :
    ContDiffAt ℝ k (fun y => u y i) x :=
  ((EuclideanSpace.proj i : V d 𝕜 →L[𝕜] 𝕜).restrictScalars ℝ).contDiff.contDiffAt.comp _ hu

theorem differentiableAt_vec_coord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → V d 𝕜} {x : E} (hu : DifferentiableAt ℝ u x) (i : Fin d) :
    DifferentiableAt ℝ (fun y => u y i) x :=
  ((EuclideanSpace.proj i : V d 𝕜 →L[𝕜] 𝕜).restrictScalars ℝ).differentiableAt.comp _ hu

theorem contDiffAt_advect (hu : ContDiffAt ℝ k u x) (hf : ContDiffAt ℝ n f x)
    (h : k + 1 ≤ n) : ContDiffAt ℝ k (advect u f) x :=
  ContDiffAt.sum fun i _ => (contDiffAt_vec_coord hu i).smul (contDiffAt_partialDeriv hf i h)

theorem contDiff_advect (hu : ContDiff ℝ k u) (hf : ContDiff ℝ n f)
    (h : k + 1 ≤ n) : ContDiff ℝ k (advect u f) :=
  contDiff_iff_contDiffAt.mpr fun _ => contDiffAt_advect hu.contDiffAt hf.contDiffAt h

theorem differentiableAt_advect (hu : DifferentiableAt ℝ u x) (hf : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ (advect u f) x :=
  DifferentiableAt.fun_sum fun i _ => (differentiableAt_vec_coord hu i).smul
    (contDiffAt_diff_partialDeriv hf i)

theorem partialDeriv_advect (i : Fin d) (hu : DifferentiableAt ℝ u x) (hf : ContDiffAt ℝ 2 f x) :
    partialDeriv i (advect u f) x = advect
      (partialDeriv i u) f x + advect u (partialDeriv i f) x := by
  unfold advect
  rw [partialDeriv_sum, ← Finset.sum_add_distrib]
  · exact Finset.sum_congr rfl fun j _ => by
      rw [partialDeriv_smul i (differentiableAt_vec_coord hu j)
        (contDiffAt_diff_partialDeriv hf j), partialDeriv_val i hu, partialDeriv_comm i j hf]
  · exact fun j _ => (differentiableAt_vec_coord hu j).smul (contDiffAt_diff_partialDeriv hf j)

theorem iteratedPartialDeriv_advect (is : List (Fin d)) (hu : ContDiffAt ℝ is.length u x)
    (hf : ContDiffAt ℝ (is.length + 1) f x) :
    iteratedPartialDeriv is (advect u f) x = ∑ b, advect (iteratedPartialDeriv (pdLeft is b) u)
      (iteratedPartialDeriv (pdRight is b) f) x := by
  unfold advect
  conv_rhs => rw [Finset.sum_comm]
  rw [iteratedPartialDeriv_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [iteratedPartialDeriv_smul _ (contDiffAt_vec_coord hu i) (contDiffAt_partialDeriv hf i le_rfl)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [iteratedPartialDeriv_val, iteratedPartialDeriv_partialDeriv]
    · exact hf.of_le (add_le_add_left (Nat.cast_le.mpr (pdRight_sublist _ _).length_le) _)
    · exact hu.of_le (Nat.cast_le.mpr (pdLeft_sublist _ _).length_le)
  · exact fun i _ => (contDiffAt_vec_coord hu i).smul (contDiffAt_partialDeriv hf i le_rfl)

theorem IsDiffOp.advect {D : (V d → E) → V d → F} {A : Fin d → E →L[𝕜] F} {C : ℝ}
    (h : IsDiffOp D A C) (hu : DifferentiableAt ℝ u x) (hf : ContDiffAt ℝ 2 f x) :
    D (advect u f) x = (∑ i, A i (advect (partialDeriv i u) f x)) + advect u (D f) x := by
  rw [h.apply]
  simp_rw [partialDeriv_advect _ hu hf, map_add, Finset.sum_add_distrib]
  congr 1
  simp_rw [VectorCalculus.advect, h.partialDeriv_comm _ hf,
    h.apply, map_sum, map_smul, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [VectorCalculus.partialDeriv_comm i j hf]

end

/-! ## Laplacian -/

section

variable {m n : ℕ∞ω} {f g : V d → E} {x : V d}

theorem coordLaplacian_eq_sum_iteratedPartialDeriv (f : V d → E) (x : V d) :
    coordLaplacian f x = ∑ i, iteratedPartialDeriv [i, i] f x := rfl

theorem contDiffAt_coordLaplacian (hf : ContDiffAt ℝ n f x) (h : m + 2 ≤ n) :
    ContDiffAt ℝ m (coordLaplacian f) x :=
  ContDiffAt.sum fun i _ => contDiffAt_iteratedPartialDeriv hf [i, i] (by simpa using h)

theorem contDiff_coordLaplacian (hf : ContDiff ℝ n f) (h : m + 2 ≤ n) :
    ContDiff ℝ m (coordLaplacian f) :=
  contDiff_iff_contDiffAt.mpr fun _ => contDiffAt_coordLaplacian hf.contDiffAt h

theorem eventuallyEq_coordLaplacian_eq (h : f =ᶠ[𝓝 x] g) :
    coordLaplacian f x = coordLaplacian g x :=
  Finset.sum_congr rfl fun i _ => partialDeriv_eq_of_eventuallyEq (eventuallyEq_partialDeriv h i) i

theorem eventuallyEq_coordLaplacian (h : f =ᶠ[𝓝 x] g) :
    coordLaplacian f =ᶠ[𝓝 x] coordLaplacian g :=
  h.eventuallyEq_nhds.mono fun _ => eventuallyEq_coordLaplacian_eq

@[simp] theorem coordLaplacian_zero :
    coordLaplacian (0 : V d → E) = 0 := by ext; simp [coordLaplacian]

theorem tsupport_coordLaplacian_subset : tsupport (coordLaplacian f) ⊆ tsupport f :=
  tsupport_of_local fun x hx => by rw [eventuallyEq_coordLaplacian_eq hx, coordLaplacian_zero]; rfl

theorem hasCompactSupport_coordLaplacian (hf : HasCompactSupport f) :
    HasCompactSupport (coordLaplacian f) :=
  hf.of_isClosed_subset (isClosed_tsupport _) tsupport_coordLaplacian_subset

theorem coordLaplacian_add (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    coordLaplacian (fun y => f y + g y) x = coordLaplacian f x + coordLaplacian g x := by
  simp_rw [coordLaplacian_eq_sum_iteratedPartialDeriv, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => iteratedPartialDeriv_add _
    (by simpa using hf) (by simpa using hg)

theorem coordLaplacian_sub (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    coordLaplacian (fun y => f y - g y) x = coordLaplacian f x - coordLaplacian g x := by
  simp_rw [coordLaplacian_eq_sum_iteratedPartialDeriv, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => iteratedPartialDeriv_sub _
    (by simpa using hf) (by simpa using hg)

theorem coordLaplacian_neg (f : V d → E) (x : V d) :
    coordLaplacian (fun y => -f y) x = -coordLaplacian f x := by
  simp [coordLaplacian_eq_sum_iteratedPartialDeriv, iteratedPartialDeriv_neg]

theorem coordLaplacian_const_smul [NormedSpace 𝕜 E] (c : 𝕜) (f : V d → E) (x : V d) :
    coordLaplacian (fun y => c • f y) x = c • coordLaplacian f x := by
  simp [coordLaplacian_eq_sum_iteratedPartialDeriv, iteratedPartialDeriv_const_smul, Finset.smul_sum]

theorem coordLaplacian_comp_add_left (f : V d → E) (b x : V d) :
    coordLaplacian (fun y => f (b + y)) x = coordLaplacian f (b + x) := by
  simp_rw [coordLaplacian_eq_sum_iteratedPartialDeriv, iteratedPartialDeriv_comp_add_left]

theorem coordLaplacian_comp_add_right (f : V d → E) (b x : V d) :
    coordLaplacian (fun y => f (y + b)) x = coordLaplacian f (x + b) := by
  simp_rw [coordLaplacian_eq_sum_iteratedPartialDeriv, iteratedPartialDeriv_comp_add_right]

theorem coordLaplacian_comp_smul (f : V d → E) (r : ℝ) (x : V d) :
    coordLaplacian (fun y => f (r • y)) x = r ^ 2 • coordLaplacian f (r • x) := by
  simp_rw [coordLaplacian_eq_sum_iteratedPartialDeriv,
    iteratedPartialDeriv_comp_smul, Finset.smul_sum]
  rfl

theorem iteratedPartialDeriv_coordLaplacian (is : List (Fin d))
    (hf : ContDiffAt ℝ (is.length + 2) f x) :
    iteratedPartialDeriv is (coordLaplacian f) x = coordLaplacian (iteratedPartialDeriv is f) x := by
  change iteratedPartialDeriv is (fun y => ∑ i, iteratedPartialDeriv [i, i] f y) x = _
  rw [iteratedPartialDeriv_sum, coordLaplacian_eq_sum_iteratedPartialDeriv]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← iteratedPartialDeriv_append, ← iteratedPartialDeriv_append]
    exact iteratedPartialDeriv_perm List.perm_append_comm (by simpa using hf)
  · intro i _
    exact contDiffAt_iteratedPartialDeriv hf [i, i] (by simp)

theorem partialDeriv_coordLaplacian (i : Fin d) (hf : ContDiffAt ℝ 3 f x) :
    partialDeriv i (coordLaplacian f) x = coordLaplacian (partialDeriv i f) x :=
  iteratedPartialDeriv_coordLaplacian [i] (by norm_num; exact hf)

theorem coordLaplacian_clm [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] (L : E →L[𝕜] F)
    (hf : ContDiffAt ℝ 2 f x) :
    coordLaplacian (fun y => L (f y)) x = L (coordLaplacian f x) := by
  simp_rw [coordLaplacian_eq_sum_iteratedPartialDeriv, map_sum]
  exact Finset.sum_congr rfl fun i _ => iteratedPartialDeriv_clm _ _ (by simpa using hf)

theorem IsDiffOp.coordLaplacian_comm [NormedSpace 𝕜 E] [NormedSpace 𝕜 F]
    {D : (V d → E) → V d → F} {A : Fin d → E →L[𝕜] F} {C : ℝ}
    (h : IsDiffOp D A C) (hf : ContDiffAt ℝ 3 f x) :
    coordLaplacian (D f) x = D (coordLaplacian f) x := by
  change _ = D (fun y => ∑ i, iteratedPartialDeriv [i, i] f y) x
  rw [h.sum, coordLaplacian_eq_sum_iteratedPartialDeriv]
  · exact Finset.sum_congr rfl fun i _ => h.iteratedPartialDeriv_comm _ (by norm_num; exact hf)
  · intro i _
    exact (contDiffAt_iteratedPartialDeriv hf (m := 1)
      [i, i] (by norm_num)).differentiableAt one_ne_zero

theorem coordDivergence_grad {f : V d → 𝕜} (hf : ContDiffAt ℝ 2 f x) :
    coordDivergence (grad f) x = coordLaplacian f x := by
  rw [coordDivergence, coordLaplacian]
  exact Finset.sum_congr rfl fun i _ =>
    (partialDeriv_val i
      ((contDiffAt_grad hf (k := 1) (by norm_num)).differentiableAt one_ne_zero) i).symm

end

/-! ## Vector identities -/

section

variable {m : ℕ}

variable {x : V d} {f : V d → 𝕜} {u v : V d → V d 𝕜}

theorem dot_grad (f : V d → 𝕜) (x v : V d) :
    dot (grad f x) (ofRealVec 𝕜 v) = fderiv ℝ f x v := by
  rw [dot_comm, ← advect_eq_dot (fun _ => ofRealVec 𝕜 v), advect_ofRealVec, advect_eq_fderiv]

theorem dot_grad_real (f : V d → ℝ) (x v : V d) :
    dot (grad f x) v = fderiv ℝ f x v := by simpa using dot_grad f x v

theorem innerSL_grad (f : V d → ℝ) (x : V d) :
    innerSL ℝ (grad f x) = fderiv ℝ f x := by
  ext v
  rw [innerSL_apply_apply, ← dot_eq_inner, dot_grad_real]

theorem norm_grad_real (f : V d → ℝ) (x : V d) :
    ‖grad f x‖ = ‖fderiv ℝ f x‖ := by
  rw [← innerSL_grad, innerSL_apply_norm]

theorem jacobian_ofReal (u : V d → V m 𝕜) (x v : V d) :
    jacobian u x (ofRealVec 𝕜 v) = fderiv ℝ u x v := by
  rw [← advect_eq_jacobian (fun _ => ofRealVec 𝕜 v), advect_ofRealVec, advect_eq_fderiv]

theorem grad_mul {g : V d → 𝕜} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    grad (fun y => f y * g y) x = g x • grad f x + f x • grad g x := by
  simpa using grad_op.smul hf hg

theorem coordDivergence_smul (hf : DifferentiableAt ℝ f x) (hu : DifferentiableAt ℝ u x) :
    coordDivergence (fun y => f y • u y) x = advect u f x + f x * coordDivergence u x := by
  rw [coordDivergence_op.smul hf hu, divgSym, dot_comm, advect_eq_dot, smul_eq_mul]

theorem grad_dot {u v : V d → V m 𝕜} (hu : DifferentiableAt ℝ u x)
    (hv : DifferentiableAt ℝ v x) :
    grad (fun y => dot (u y) (v y)) x =
      transp (jacobian u x) (v x) + transp (jacobian v x) (u x) := by
  ext i
  simp [partialDeriv_dot i hu hv, transp_apply, dot_comm]

theorem grad_advect (hu : DifferentiableAt ℝ u x) (hf : ContDiffAt ℝ 2 f x) :
    grad (advect u f) x = transp (jacobian u x) (grad f x) + advect u (grad f) x := by
  rw [grad_op.advect hu hf]
  congr 1
  conv_rhs => rw [← sum_unitVec (transp _ _)]
  simp [transp_apply, advect_eq_dot, dot_comm]

theorem jacobian_advect {v : V d → V m 𝕜} (hu : DifferentiableAt ℝ u x) (hv : ContDiffAt ℝ 2 v x) :
    jacobian (advect u v) x = (jacobian v x).comp (jacobian u x) + advect u (jacobian v) x := by
  rw [jacobian_op.advect hu hv]
  congr 1
  conv_rhs => rw [← sum_outer ((jacobian v x).comp _)]
  simp [advect_eq_jacobian]

theorem coordDivergence_advect (hu : DifferentiableAt ℝ u x) (hv : ContDiffAt ℝ 2 v x) :
    coordDivergence (advect u v) x = mtrace
      (jacobian v x * jacobian u x) + advect u (coordDivergence v) x := by
  rw [coordDivergence_op.advect hu hv]
  simp [advect_eq_jacobian, mtrace, mentry]

theorem jacobian_grad_symm (hf : ContDiffAt ℝ 2 f x) :
    transp (jacobian (grad f) x) = jacobian (grad f) x := by
  apply mat_ext
  intro i j
  rw [mentry_transp, mentry_jacobian, mentry_jacobian,
    grad_op.partialDeriv_comm _ hf, grad_op.partialDeriv_comm _ hf]
  exact partialDeriv_comm j i hf

theorem matrixDivergence_outer {v : V d → V m 𝕜} (hv : DifferentiableAt ℝ v x)
    (hu : DifferentiableAt ℝ u x) :
    matrixDivergence (fun y => outer (v y) (u y)) x = advect u v x + coordDivergence u x • v x := by
  simp [matrixDivergence, partialDeriv_outer _ hv hu,
    Finset.sum_add_distrib, advect, coordDivergence, Finset.sum_smul]

theorem matrixDivergence_outer_zero {v : V d → V m 𝕜} (hv : DifferentiableAt ℝ v x)
    (hu : DifferentiableAt ℝ u x) (hdiv : coordDivergence u x = 0) :
    matrixDivergence (fun y => outer (v y) (u y)) x = advect u v x := by
  rw [matrixDivergence_outer hv hu, hdiv, zero_smul, add_zero]

theorem matrixDivergence_jacobian {v : V d → V m 𝕜} (hv : ContDiffAt ℝ 2 v x) :
    matrixDivergence (jacobian v) x = coordLaplacian v x := by simp [matrixDivergence,
      jacobian_op.partialDeriv_comm _ hv, coordLaplacian]

theorem grad_coordDivergence (hu : ContDiffAt ℝ 2 u x) :
    grad (coordDivergence u) x = ∑ j, transp (jacobian (partialDeriv j u) x) (unitVec j) := by
  ext i
  rw [grad_apply, coordDivergence_op.partialDeriv_comm _ hu, coordDivergence]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, transp_apply, jacobian_unitVec, dot_unitVec_left]
  exact Finset.sum_congr rfl fun j _ => by rw [partialDeriv_comm j i hu]

theorem matrixDivergence_transp_jacobian (hu : ContDiffAt ℝ 2 u x) :
    matrixDivergence (fun y => transp (jacobian u y)) x = grad (coordDivergence u) x := by
  have hd := (contDiffAt_jacobian hu (k := 1) (by norm_num)).differentiableAt one_ne_zero
  change matrixDivergence (fun y => transpCLM 𝕜 (jacobian u y)) x = _
  rw [matrixDivergence, grad_coordDivergence hu]
  exact Finset.sum_congr rfl fun j _ => by
    rw [partialDeriv_clm j _ hd, jacobian_op.partialDeriv_comm _ hu, transpCLM_apply]

end

/-! ## Curl -/

variable {x : R3} {f : R3 → 𝕜} {u v : R3 → V 3 𝕜}

theorem curl_smul (hf : DifferentiableAt ℝ f x) (hu : DifferentiableAt ℝ u x) :
    curl (fun y => f y • u y) x = cross (grad f x) (u x) + f x • curl u x := by
  rw [curl_op.smul hf hu, curlSym]

theorem coordDivergence_curl (hu : ContDiffAt ℝ 2 u x) : coordDivergence (curl u) x = 0 := by
  simp_rw [coordDivergence, curl_op.partialDeriv_comm _ hu]
  simp [Fin.sum_univ_succ, curl]
  rw [partialDeriv_comm 0 1 hu, partialDeriv_comm 1 2 hu, partialDeriv_comm 2 0 hu]
  abel

theorem cross_curl (u : R3 → V 3 𝕜) (x : R3) (v : V 3 𝕜) :
    cross (curl u x) v = jacobian u x v - transp (jacobian u x) v := by
  change (crossCLM 𝕜).flip v (curl u x) = _
  rw [curl_op.apply, map_sum]
  conv_rhs => rw [← sum_unitVec (transp _ _)]
  conv_rhs => lhs; rw [← sum_unitVec v]
  simp [cross_cross_left, Finset.sum_sub_distrib, transp_apply, dot_comm]

theorem dot_curl_cross (u : R3 → V 3 𝕜) (x : R3) (v w : V 3 𝕜) :
    dot (curl u x) (cross v w) = dot (jacobian u x v) w - dot (jacobian u x w) v := by
  rw [← dot_cross, dot_comm, cross_curl, dot_sub_left, dot_transp, dot_comm v]

theorem curl_eq_zero_iff : curl u x = 0 ↔ transp (jacobian u x) = jacobian u x := by
  constructor
  · intro h
    exact ContinuousLinearMap.ext fun v => (sub_eq_zero.mp (by rw [← cross_curl, h]; simp)).symm
  · intro h
    exact cross_ext fun v => by rw [cross_curl, h]; simp

theorem curl_grad (hf : ContDiffAt ℝ 2 f x) : curl (grad f) x = 0 :=
  curl_eq_zero_iff.mpr (jacobian_grad_symm hf)

theorem curl_curl (hu : ContDiffAt ℝ 2 u x) :
    curl (curl u) x = grad (coordDivergence u) x - coordLaplacian u x := by
  rw [curl_op.apply, grad_coordDivergence hu, coordLaplacian, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    rw [curl_op.partialDeriv_comm _ hu, curlCoeff_apply,
      cross_skew, cross_curl, jacobian_unitVec, neg_sub]

theorem curl_cross (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    curl (fun y => cross (u y) (v y)) x =
      advect v u x - advect u v x + coordDivergence v x • u x - coordDivergence u x • v x := by
  rw [curl_op.apply]
  simp [partialDeriv_cross _ hu hv, cross_add_right, cross_cross_right, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, advect, coordDivergence, Finset.sum_smul]
  abel

theorem curl_cross_const (hu : DifferentiableAt ℝ u x) (b : V 3 𝕜) :
    curl (fun y => cross (u y) b) x = jacobian u x b - coordDivergence u x • b := by
  rw [curl_cross hu (differentiableAt_const b), advect_const,
    advect_eq_jacobian, coordDivergence_op.const,
    sub_zero, zero_smul, add_zero]

theorem curl_const_cross (a : V 3 𝕜) (hu : DifferentiableAt ℝ u x) :
    curl (fun y => cross a (u y)) x = coordDivergence u x • a - jacobian u x a := by
  simp_rw [cross_skew a, curl_op.neg, curl_cross_const hu, neg_sub]

theorem coordDivergence_cross (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    coordDivergence (fun y => cross (u y) (v y)) x =
      dot (v x) (curl u x) - dot (u x) (curl v x) := by
  rw [curl_op.apply, curl_op.apply, ← dotCLM_apply, ← dotCLM_apply, map_sum, map_sum,
    ← Finset.sum_sub_distrib, coordDivergence]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [partialDeriv_cross i hu hv, ← dot_unitVec_left, dot_add_right]
  simp only [curlCoeff_apply, dotCLM_apply]
  rw [← dot_cross, dot_cross (unitVec i) (u x), cross_skew
    (partialDeriv i v x), dot_neg_right, sub_eq_add_neg]

theorem advect_symm (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    advect u v x + advect v u x = cross (curl v x) (u x) + cross (curl u x) (v x) +
      grad (fun y => dot (u y) (v y)) x := by
  rw [advect_eq_jacobian, advect_eq_jacobian, cross_curl, cross_curl, grad_dot hu hv]
  abel

theorem advect_self (hu : DifferentiableAt ℝ u x) :
    advect u u x = cross (curl u x) (u x) + grad (fun y => dot (u y) (u y) / 2) x := by
  have heq : (fun y => dot (u y) (u y) / 2) =
      fun y => (2 : 𝕜)⁻¹ • dot (u y) (u y) := by
    funext y; rw [smul_eq_mul, div_eq_mul_inv, mul_comm]
  rw [advect_eq_jacobian, cross_curl, heq, grad_op.const_smul, grad_dot hu hu, ← two_smul 𝕜,
    inv_smul_smul₀ (by norm_num), sub_add_cancel]

/-- Taking the curl of an expression in "cross plus gradient" form. -/
theorem curl_of_cross_grad (hu : DifferentiableAt ℝ u x) (hv : ContDiffAt ℝ 2 v x)
    (hf : ContDiffAt ℝ 2 f x) {w : R3 → V 3 𝕜}
    (he : w =ᶠ[𝓝 x] fun y => cross (curl v y) (u y) + grad f y) :
    curl w x = advect u (curl v) x - advect (curl v) u x + coordDivergence u x • curl v x := by
  have dc := (contDiffAt_curl hv (k := 1) (by norm_num)).differentiableAt one_ne_zero

  have dg := (contDiffAt_grad hf (k := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [curl_op.congr he, curl_op.add (differentiableAt_cross dc hu) dg, curl_cross dc hu,
    curl_grad hf, coordDivergence_curl hv, zero_smul, sub_zero, add_zero]

theorem curl_advect_self (hu : ContDiffAt ℝ 2 u x) :
    curl (advect u u) x =
      advect u (curl u) x - advect (curl u) u x + coordDivergence u x • curl u x := by
  apply curl_of_cross_grad (hu.differentiableAt (by norm_num)) hu ((contDiffAt_dot hu hu).div_const 2)
  filter_upwards [hu.eventually (by norm_num)] with y hy
  exact advect_self (hy.differentiableAt (by norm_num))

theorem jacobian_position (x : V d) : jacobian (ofRealVec 𝕜) x = 1 := by
  apply mat_ext
  simp [mentry_jacobian, partialDeriv]

theorem curl_position (a : V 3 𝕜) (x) :
    curl (fun y => cross a (ofRealVec 𝕜 y)) x = (2 : 𝕜) • a := by
  rw [curl_const_cross a (ofRealVec 𝕜).differentiableAt, ← mtrace_jacobian, jacobian_position]
  rw [mtrace_one, one_apply_eq_self, show (↑(3 : ℕ) : 𝕜) = 2 + 1 by norm_num,
    add_smul, one_smul, add_sub_cancel_right]

end VectorCalculus

end

end OAI.Analysis
