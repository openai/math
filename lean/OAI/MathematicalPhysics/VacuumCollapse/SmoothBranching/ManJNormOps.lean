module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNorm

/-!
# Jet norms: basic operations and continuity
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

public section

open Filter Topology Set
open scoped Pointwise

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {k : ℕ} {f g : E → F} {x : E} {s : Set E}

section Within

theorem jnormWithin_eq_jnorm (hs : UniqueDiffOn ℝ s) (hx : x ∈ s)
    (hf : ContDiffAt ℝ k f x) : jnormWithin k f s x = jnorm k f x := by
  refine Finset.sup'_congr _ rfl fun i hi => ?_
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hs
    (hf.of_le (Nat.cast_le.mpr (Finset.mem_Iic.mp hi))) hx, iteratedFDerivWithin_univ]

theorem Extensions.ContDiffWithinAt.continuousWithinAt_jnormWithin
    (hf : ContDiffWithinAt ℝ k f s x) (hs : UniqueDiffOn ℝ s) (hx : x ∈ s) :
    ContinuousWithinAt (jnormWithin k f s) s x :=
  ContinuousWithinAt.finset_sup'_apply _ fun _ hi =>
    (hf.continuousWithinAt_iteratedFDerivWithin hs
      (Nat.cast_le.mpr (Finset.mem_Iic.mp hi)) hx).norm

open Extensions

theorem Extensions.ContDiffOn.continuousOn_jnormWithin
    (hf : ContDiffOn ℝ k f s) (hs : UniqueDiffOn ℝ s) :
    ContinuousOn (jnormWithin k f s) s := fun _ hx =>
  (hf _ hx).continuousWithinAt_jnormWithin hs hx

theorem jnormWithin_const (k : ℕ) (c : F) (s : Set E) (x : E) :
    jnormWithin k (fun _ => c) s x = ‖c‖ := by
  refine le_antisymm (jnormWithin_le_iff.mpr ?_) (norm_le_jnormWithin k (fun _ => c) s x)
  rintro (_|i) _
  · exact norm_iteratedFDerivWithin_zero.le
  rw [iteratedFDerivWithin_succ_const, Pi.zero_apply, norm_zero]
  exact norm_nonneg _

theorem jnormWithin_zero_fun : jnormWithin k (0 : E → F) s x = 0 :=
  (jnormWithin_const _ 0 _ _).trans norm_zero

theorem jnormWithin_comp_add_left (k : ℕ) (f : E → F) (s : Set E) (a x : E) :
    jnormWithin k (fun z => f (a + z)) s x = jnormWithin k f (a +ᵥ s) (a + x) := by
  simp only [jnormWithin, iteratedFDerivWithin_comp_add_left]

theorem jnormWithin_comp_add_right (k : ℕ) (f : E → F) (s : Set E) (a x : E) :
    jnormWithin k (fun z => f (z + a)) s x = jnormWithin k f (a +ᵥ s) (x + a) := by
  simp only [jnormWithin, iteratedFDerivWithin_comp_add_right]

variable (hs : UniqueDiffOn ℝ s) (hx : x ∈ s)
include hs hx

@[to_fun jnormWithin_fun_add]
theorem jnormWithin_add (hf : ContDiffWithinAt ℝ k f s x)
    (hg : ContDiffWithinAt ℝ k g s x) :
    jnormWithin k (f + g) s x ≤ jnormWithin k f s x + jnormWithin k g s x := by
  refine jnormWithin_le_iff.mpr fun i hi => ?_
  rw [iteratedFDerivWithin_add_apply (hf.of_le (Nat.cast_le.mpr hi))
    (hg.of_le (Nat.cast_le.mpr hi)) hs hx]
  exact (norm_add_le _ _).trans (add_le_add
    (iteratedFDerivWithin_le_jnormWithin hi) (iteratedFDerivWithin_le_jnormWithin hi))

@[to_fun jnormWithin_fun_neg]
theorem jnormWithin_neg : jnormWithin k (-f) s x = jnormWithin k f s x := by
  simp only [jnormWithin, iteratedFDerivWithin_neg_apply hs hx, norm_neg]

@[to_fun jnormWithin_fun_sub]
theorem jnormWithin_sub (hf : ContDiffWithinAt ℝ k f s x)
    (hg : ContDiffWithinAt ℝ k g s x) :
    jnormWithin k (f - g) s x ≤ jnormWithin k f s x + jnormWithin k g s x := by
  rw [sub_eq_add_neg, ← jnormWithin_neg (f := g) hs hx]
  exact jnormWithin_add hs hx hf hg.neg

@[to_fun jnormWithin_fun_sum]
theorem jnormWithin_sum {ι : Type*} {u : Finset ι} {a : ι → E → F}
    (ha : ∀ i ∈ u, ContDiffWithinAt ℝ k (a i) s x) :
    jnormWithin k (∑ i ∈ u, a i) s x ≤ ∑ i ∈ u, jnormWithin k (a i) s x := by
  refine jnormWithin_le_iff.mpr fun i hi => ?_
  rw [iteratedFDerivWithin_sum_apply hs hx (fun j hj => (ha j hj).of_le (Nat.cast_le.mpr hi))]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ =>
    iteratedFDerivWithin_le_jnormWithin hi)

@[to_fun jnormWithin_fun_const_smul]
theorem jnormWithin_const_smul (a : ℝ) (hf : ContDiffWithinAt ℝ k f s x) :
    jnormWithin k (a • f) s x = ‖a‖ * jnormWithin k f s x := by
  rw [jnormWithin, jnormWithin, Finset.mul₀_sup' (norm_nonneg _)]
  refine Finset.sup'_congr _ rfl fun i hi => ?_
  rw [iteratedFDerivWithin_const_smul_apply
    (hf.of_le (Nat.cast_le.mpr (Finset.mem_Iic.mp hi))) hs hx, norm_smul]

end Within

open Extensions

theorem Extensions.ContDiffAt.continuousAt_jnorm (hf : ContDiffAt ℝ k f x) :
    ContinuousAt (jnorm k f) x :=
  (continuousWithinAt_univ _ _).mp
    (hf.contDiffWithinAt.continuousWithinAt_jnormWithin uniqueDiffOn_univ (mem_univ _))

theorem Extensions.ContDiff.continuous_jnorm (hf : ContDiff ℝ k f) :
    Continuous (jnorm k f) :=
  continuous_iff_continuousAt.mpr fun _ => hf.contDiffAt.continuousAt_jnorm

theorem jnorm_const (k : ℕ) (c : F) (x : E) : jnorm k (fun _ => c) x = ‖c‖ :=
  jnormWithin_const k c _ x

theorem jnorm_zero_fun : jnorm k (0 : E → F) x = 0 :=
  jnormWithin_zero_fun

theorem jnorm_comp_add_left (k : ℕ) (f : E → F) (a x : E) :
    jnorm k (fun z => f (a + z)) x = jnorm k f (a + x) := by
  rw [jnorm, jnormWithin_comp_add_left, vadd_set_univ, jnormWithin_univ]

theorem jnorm_comp_add_right (k : ℕ) (f : E → F) (a x : E) :
    jnorm k (fun z => f (z + a)) x = jnorm k f (x + a) := by
  rw [jnorm, jnormWithin_comp_add_right, vadd_set_univ, jnormWithin_univ]

@[to_fun jnorm_fun_add]
theorem jnorm_add (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g x) :
    jnorm k (f + g) x ≤ jnorm k f x + jnorm k g x :=
  jnormWithin_add uniqueDiffOn_univ (mem_univ _) hf hg

@[to_fun jnorm_fun_neg]
theorem jnorm_neg : jnorm k (-f) x = jnorm k f x :=
  jnormWithin_neg uniqueDiffOn_univ (mem_univ _)

@[to_fun jnorm_fun_sub]
theorem jnorm_sub (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g x) :
    jnorm k (f - g) x ≤ jnorm k f x + jnorm k g x :=
  jnormWithin_sub uniqueDiffOn_univ (mem_univ _) hf hg

@[to_fun jnorm_fun_sum]
theorem jnorm_sum {ι : Type*} {u : Finset ι} {a : ι → E → F}
    (ha : ∀ i ∈ u, ContDiffAt ℝ k (a i) x) :
    jnorm k (∑ i ∈ u, a i) x ≤ ∑ i ∈ u, jnorm k (a i) x :=
  jnormWithin_sum uniqueDiffOn_univ (mem_univ _) ha

@[to_fun jnorm_fun_const_smul]
theorem jnorm_const_smul (a : ℝ) (hf : ContDiffAt ℝ k f x) :
    jnorm k (a • f) x = ‖a‖ * jnorm k f x :=
  jnormWithin_const_smul uniqueDiffOn_univ (mem_univ _) a hf

/-! ### Linear maps -/

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {t : Set G} {y : G}

/-- Local version of `ContinuousLinearMap.iteratedFDerivWithin_comp_right`, allowing
a smaller source set. -/
theorem iteratedFDerivWithin_comp_clm (L : G →L[ℝ] E)
    (ht : UniqueDiffOn ℝ t) (hs : UniqueDiffOn ℝ s) (hy : y ∈ t)
    (hf : ContDiffWithinAt ℝ k f s (L y)) (h : MapsTo L t s) :
    iteratedFDerivWithin ℝ k (fun z => f (L z)) t y =
      (iteratedFDerivWithin ℝ k f s (L y)).compContinuousLinearMap fun _ => L := by
  obtain ⟨U, ho, hU, hc⟩ := hf.contDiffOn' le_rfl (by simp)
  rw [insert_eq_of_mem (h hy)] at hc
  have hsub : t ∩ (L ⁻¹' U) ⊆ (L ⁻¹' (s ∩ U)) := fun _ hz => ⟨h hz.1, hz.2⟩
  have hopen := ho.preimage L.continuous
  have hj := ((hc.ftaylorSeriesWithin (hs.inter ho)).compContinuousLinearMap L).mono hsub
  rw [← iteratedFDerivWithin_inter_open ho hU,
    ← iteratedFDerivWithin_inter_open hopen (show y ∈ _ from hU)]
  exact (hj.eq_iteratedFDerivWithin_of_uniqueDiffOn le_rfl (ht.inter hopen) ⟨hy, hU⟩).symm

theorem iteratedFDeriv_comp_clm (L : G →L[ℝ] E)
    (hf : ContDiffAt ℝ k f (L y)) :
    iteratedFDeriv ℝ k (fun z => f (L z)) y =
      (iteratedFDeriv ℝ k f (L y)).compContinuousLinearMap fun _ => L := by
  rw [← iteratedFDerivWithin_univ, ← iteratedFDerivWithin_univ]
  exact iteratedFDerivWithin_comp_clm L uniqueDiffOn_univ uniqueDiffOn_univ
    (mem_univ _) hf (mapsTo_univ _ _)

theorem jnormWithin_comp_clm (L : G →L[ℝ] E)
    (ht : UniqueDiffOn ℝ t) (hs : UniqueDiffOn ℝ s) (hy : y ∈ t)
    (hf : ContDiffWithinAt ℝ k f s (L y)) (h : MapsTo L t s) :
    jnormWithin k (fun z => f (L z)) t y ≤
      max 1 ‖L‖ ^ k * jnormWithin k f s (L y) := by
  refine jnormWithin_le_iff.mpr fun i hi => ?_
  rw [iteratedFDerivWithin_comp_clm L ht hs hy (hf.of_le (Nat.cast_le.mpr hi)) h, mul_comm]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le ..).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpow : ‖L‖ ^ i ≤ max 1 ‖L‖ ^ k :=
    (pow_le_pow_left₀ (norm_nonneg _) (le_max_right ..) _).trans
      (pow_le_pow_right₀ (le_max_left ..) hi)
  exact mul_le_mul (iteratedFDerivWithin_le_jnormWithin hi) hpow
    (pow_nonneg (norm_nonneg _) _) (jnormWithin_nonneg ..)

theorem jnorm_comp_clm (L : G →L[ℝ] E) (hf : ContDiffAt ℝ k f (L y)) :
    jnorm k (fun z => f (L z)) y ≤ max 1 ‖L‖ ^ k * jnorm k f (L y) :=
  jnormWithin_comp_clm L uniqueDiffOn_univ uniqueDiffOn_univ (mem_univ _) hf (mapsTo_univ _ _)

theorem jnormWithin_clm_comp (L : F →L[ℝ] G)
    (hs : UniqueDiffOn ℝ s) (hx : x ∈ s) (hf : ContDiffWithinAt ℝ k f s x) :
    jnormWithin k (fun z => L (f z)) s x ≤ ‖L‖ * jnormWithin k f s x := by
  refine jnormWithin_le_iff.mpr fun i hi => ?_
  change ‖iteratedFDerivWithin ℝ i (L ∘ f) s x‖ ≤ _
  rw [L.iteratedFDerivWithin_comp_left hf hs hx (Nat.cast_le.mpr hi)]
  exact (L.norm_compContinuousMultilinearMap_le _).trans
    (mul_le_mul_of_nonneg_left (iteratedFDerivWithin_le_jnormWithin hi) (norm_nonneg _))

theorem jnorm_clm_comp (L : F →L[ℝ] G) (hf : ContDiffAt ℝ k f x) :
    jnorm k (fun z => L (f z)) x ≤ ‖L‖ * jnorm k f x :=
  jnormWithin_clm_comp L uniqueDiffOn_univ (mem_univ _) hf

theorem jnormWithin_clm_comp_of_le (L : F →L[ℝ] G)
    (hs : UniqueDiffOn ℝ s) (hx : x ∈ s) (hf : ContDiffWithinAt ℝ k f s x)
    {r : ℝ} (hL : ‖L‖ ≤ r) :
    jnormWithin k (fun z => L (f z)) s x ≤ r * jnormWithin k f s x :=
  (jnormWithin_clm_comp L hs hx hf).trans
    (mul_le_mul_of_nonneg_right hL (jnormWithin_nonneg ..))

theorem jnorm_clm_comp_of_le (L : F →L[ℝ] G) (hf : ContDiffAt ℝ k f x)
    {r : ℝ} (hL : ‖L‖ ≤ r) :
    jnorm k (fun z => L (f z)) x ≤ r * jnorm k f x :=
  jnormWithin_clm_comp_of_le L uniqueDiffOn_univ (mem_univ _) hf hL

theorem jnormWithin_clm_comp_of_le_one (L : F →L[ℝ] G)
    (hs : UniqueDiffOn ℝ s) (hx : x ∈ s) (hf : ContDiffWithinAt ℝ k f s x)
    (hL : ‖L‖ ≤ 1) :
    jnormWithin k (fun z => L (f z)) s x ≤ jnormWithin k f s x :=
  (jnormWithin_clm_comp_of_le L hs hx hf hL).trans_eq (one_mul _)

theorem jnorm_clm_comp_of_le_one (L : F →L[ℝ] G) (hf : ContDiffAt ℝ k f x)
    (hL : ‖L‖ ≤ 1) :
    jnorm k (fun z => L (f z)) x ≤ jnorm k f x :=
  jnormWithin_clm_comp_of_le_one L uniqueDiffOn_univ (mem_univ _) hf hL

open ContinuousLinearMap

theorem jnormWithin_clm_apply_const {f : E → F →L[ℝ] G}
    (hs : UniqueDiffOn ℝ s) (hx : x ∈ s) (hf : ContDiffWithinAt ℝ k f s x) (c : F) :
    jnormWithin k (fun z => f z c) s x ≤ ‖c‖ * jnormWithin k f s x :=
  jnormWithin_clm_comp_of_le (apply ℝ G c) hs hx hf
    (opNorm_le_bound _ (norm_nonneg _) fun L => (L.le_opNorm _).trans_eq (mul_comm ..))

theorem jnorm_clm_apply_const {f : E → F →L[ℝ] G} (hf : ContDiffAt ℝ k f x) (c : F) :
    jnorm k (fun z => f z c) x ≤ ‖c‖ * jnorm k f x :=
  jnormWithin_clm_apply_const uniqueDiffOn_univ (mem_univ _) hf c

theorem jnormWithin_smul_const {f : E → ℝ}
    (hs : UniqueDiffOn ℝ s) (hx : x ∈ s) (hf : ContDiffWithinAt ℝ k f s x) (c : F) :
    jnormWithin k (fun z => f z • c) s x ≤ ‖c‖ * jnormWithin k f s x :=
  jnormWithin_clm_comp_of_le (toSpanSingleton ℝ c) hs hx hf (norm_toSpanSingleton c).le

theorem jnorm_smul_const {f : E → ℝ} (hf : ContDiffAt ℝ k f x) (c : F) :
    jnorm k (fun z => f z • c) x ≤ ‖c‖ * jnorm k f x :=
  jnormWithin_smul_const uniqueDiffOn_univ (mem_univ _) hf c

/-! ### Products -/

private theorem clm_iter_le (L : F →L[ℝ] G)
    (hs : UniqueDiffOn ℝ s) (hx : x ∈ s) (hf : ContDiffWithinAt ℝ k f s x)
    {i : ℕ} (hi : i ≤ k) {r : ℝ} (h : jnormWithin k (fun z => L (f z)) s x ≤ r)
    (v : Fin i → E) :
    ‖L (iteratedFDerivWithin ℝ i f s x v)‖ ≤ r * ∏ a, ‖v a‖ := by
  have hn : ‖iteratedFDerivWithin ℝ i (L ∘ f) s x‖ ≤ r := jnormWithin_le_iff.mp h i hi
  rw [L.iteratedFDerivWithin_comp_left hf hs hx (Nat.cast_le.mpr hi)] at hn
  exact ContinuousMultilinearMap.le_of_opNorm_le hn v

theorem jnormWithin_prod {p : E → F × G}
    (hs : UniqueDiffOn ℝ s) (hx : x ∈ s) (hp : ContDiffWithinAt ℝ k p s x) :
    jnormWithin k p s x = max (jnormWithin k (fun z => (p z).1) s x)
      (jnormWithin k (fun z => (p z).2) s x) := by
  apply le_antisymm
  · refine jnormWithin_le_iff.mpr fun i hi => ?_
    refine ContinuousMultilinearMap.opNorm_le_bound
      ((jnormWithin_nonneg ..).trans (le_max_left ..)) fun v => ?_
    rw [Prod.norm_def]
    exact max_le (clm_iter_le (fst ℝ F G) hs hx hp hi (le_max_left ..) v)
      (clm_iter_le (snd ℝ F G) hs hx hp hi (le_max_right ..) v)
  · apply max_le
    · exact jnormWithin_clm_comp_of_le_one (fst ℝ F G) hs hx hp
        (opNorm_le_bound _ zero_le_one fun z => (norm_fst_le z).trans_eq (one_mul _).symm)
    · exact jnormWithin_clm_comp_of_le_one (snd ℝ F G) hs hx hp
        (opNorm_le_bound _ zero_le_one fun z => (norm_snd_le z).trans_eq (one_mul _).symm)

theorem jnorm_prod {p : E → F × G} (hp : ContDiffAt ℝ k p x) :
    jnorm k p x = max (jnorm k (fun z => (p z).1) x) (jnorm k (fun z => (p z).2) x) :=
  jnormWithin_prod uniqueDiffOn_univ (mem_univ _) hp

theorem jnormWithin_prodMk {g : E → G}
    (hs : UniqueDiffOn ℝ s) (hx : x ∈ s)
    (hf : ContDiffWithinAt ℝ k f s x) (hg : ContDiffWithinAt ℝ k g s x) :
    jnormWithin k (fun z => (f z, g z)) s x = max (jnormWithin k f s x) (jnormWithin k g s x) :=
  jnormWithin_prod hs hx (hf.prodMk hg)

theorem jnorm_prodMk {g : E → G} (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g x) :
    jnorm k (fun z => (f z, g z)) x = max (jnorm k f x) (jnorm k g x) :=
  jnorm_prod (hf.prodMk hg)

variable {ι : Type*} [Fintype ι] {W : ι → Type*}
  [∀ i, NormedAddCommGroup (W i)] [∀ i, NormedSpace ℝ (W i)]
  {p : E → ∀ i, W i} {r : ℝ}

theorem jnormWithin_apply (hs : UniqueDiffOn ℝ s) (hx : x ∈ s)
    (hp : ContDiffWithinAt ℝ k p s x) (i : ι) :
    jnormWithin k (fun z => p z i) s x ≤ jnormWithin k p s x :=
  jnormWithin_clm_comp_of_le_one (proj i : (∀ j, W j) →L[ℝ] W i) hs hx hp
    (opNorm_le_bound _ zero_le_one fun z => (norm_le_pi_norm z i).trans_eq (one_mul _).symm)

theorem jnorm_apply (hp : ContDiffAt ℝ k p x) (i : ι) :
    jnorm k (fun z => p z i) x ≤ jnorm k p x :=
  jnormWithin_apply uniqueDiffOn_univ (mem_univ _) hp i

theorem jnormWithin_pi_le_iff (hs : UniqueDiffOn ℝ s) (hx : x ∈ s)
    (hp : ContDiffWithinAt ℝ k p s x) (hr : 0 ≤ r) :
    jnormWithin k p s x ≤ r ↔ ∀ i, jnormWithin k (fun z => p z i) s x ≤ r := by
  refine ⟨fun h i => (jnormWithin_apply hs hx hp i).trans h, fun h => ?_⟩
  refine jnormWithin_le_iff.mpr fun j hj => ContinuousMultilinearMap.opNorm_le_bound hr fun v =>
    (pi_norm_le_iff_of_nonneg (mul_nonneg hr (Finset.prod_nonneg fun _ _ => norm_nonneg _))).mpr
      fun i => clm_iter_le (proj i : (∀ j, W j) →L[ℝ] W i) hs hx hp hj (h i) v

theorem jnorm_pi_le_iff (hp : ContDiffAt ℝ k p x) (hr : 0 ≤ r) :
    jnorm k p x ≤ r ↔ ∀ i, jnorm k (fun z => p z i) x ≤ r :=
  jnormWithin_pi_le_iff uniqueDiffOn_univ (mem_univ _) hp hr

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
