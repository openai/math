module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# injectivity of box spaces

A bounded linear operator landing in an ℓ∞ box of a fixed finite-dimensional
fiber extends from any subspace to the whole domain, losing a bounded factor
independent of the index set. We use this form of Hahn-Banach to extend
inverses on Hölder data (the index set needn't carry any topology).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

noncomputable section

abbrev InjectiveBox (ι E : Type*) [NormedAddCommGroup E] : Type _ :=
  lp (fun _ : ι => E) ⊤

namespace InjectiveBox

variable {ι 𝕜 E : Type*} [NormedAddCommGroup E]

lemma norm_apply_le (x : InjectiveBox ι E) (i : ι) : ‖x i‖ ≤ ‖x‖ :=
  lp.norm_apply_le_norm (by simp) x i

lemma norm_le {x : InjectiveBox ι E} {C : ℝ} (hC : 0 ≤ C) (h : ∀ i, ‖x i‖ ≤ C) :
    ‖x‖ ≤ C :=
  lp.norm_le_of_forall_le hC h

def mk (f : ι → E) (h : ∃ C, ∀ i, ‖f i‖ ≤ C) : InjectiveBox ι E :=
  ⟨f, memℓp_infty_iff.mpr <| by
    obtain ⟨C,hC⟩ := h
    exact ⟨C, Set.forall_mem_range.mpr hC⟩⟩

@[simp] lemma mk_apply (f : ι → E) (h) (i : ι) : mk f h i = f i := rfl

variable {X : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]

abbrev proj (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 E] (i : ι) : InjectiveBox ι E →L[𝕜] E :=
  lp.evalCLM 𝕜 (fun _ => E) ⊤ i

def family (f : ι → X →L[𝕜] E) {C : ℝ} (hC : 0 ≤ C) (h : ∀ i, ‖f i‖ ≤ C) :
    X →L[𝕜] InjectiveBox ι E :=
  let lin : X →ₗ[𝕜] InjectiveBox ι E := {
    toFun x := mk (fun i => f i x) ⟨_,fun i => (f i).le_of_opNorm_le (h i) _⟩
    map_add' _ _ := lp.ext <| funext fun i => (f i).map_add _ _
    map_smul' c x := lp.ext <| funext fun i => (f i).map_smul c x }
  lin.mkContinuous C fun x => norm_le (mul_nonneg hC (norm_nonneg x)) fun i =>
    (f i).le_of_opNorm_le (h i) x

@[simp] lemma family_apply (f : ι → X →L[𝕜] E) {C : ℝ} (hC : 0 ≤ C) (h : ∀ i, ‖f i‖ ≤ C)
    (x : X) (i : ι) : family f hC h x i = f i x :=
  rfl

lemma norm_family (f : ι → X →L[𝕜] E) {C : ℝ} (hC : 0 ≤ C) (h : ∀ i, ‖f i‖ ≤ C) :
    ‖family f hC h‖ ≤ C :=
  (family f hC h).opNorm_le_bound hC fun x => norm_le (mul_nonneg hC (norm_nonneg x)) fun i =>
    (f i).le_of_opNorm_le (h i) x

private theorem extendPi {ι : Type*} [Fintype ι] (s : Submodule 𝕜 X)
    (f : s →L[𝕜] (ι → 𝕜)) :
    ∃ g : X →L[𝕜] (ι → 𝕜), ‖g‖ ≤ ‖f‖ ∧ ∀ x : s, g x = f x := by
  have extend_coord (i : ι) : ∃ g : X →L[𝕜] 𝕜, ‖g‖ ≤ ‖f‖ ∧ ∀ x : s, g x = f x i := by
    let F : s →L[𝕜] 𝕜 := (ContinuousLinearMap.proj i).comp f
    obtain ⟨g,hg,e⟩ := exists_extension_norm_eq s F
    refine ⟨g,e.le.trans ?_,hg⟩
    exact F.opNorm_le_bound (norm_nonneg f) fun x =>
      (norm_le_pi_norm (f x) i).trans (f.le_opNorm x)
  choose g h eq using extend_coord
  refine ⟨ContinuousLinearMap.pi g, ?_, fun x => funext fun i => eq i x⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f)
  exact fun x => (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg f) (norm_nonneg x))).mpr
    fun i => (g i).le_of_opNorm_le (h i) x

variable (𝕜 E) [FiniteDimensional 𝕜 E]

abbrev rep : E ≃L[𝕜] (Fin (Module.finrank 𝕜 E) → 𝕜) :=
  (Module.finBasis 𝕜 E).equivFun.toContinuousLinearEquiv

def cost : ℝ := max 1
  (‖(rep 𝕜 E).symm.toContinuousLinearMap‖ * ‖(rep 𝕜 E).toContinuousLinearMap‖)

lemma cost_pos : 0 < cost 𝕜 E := lt_max_of_lt_left zero_lt_one

variable {𝕜 E}

theorem extend_coord (s : Submodule 𝕜 X) (f : s →L[𝕜] E) :
    ∃ g : X →L[𝕜] E, ‖g‖ ≤ cost 𝕜 E * ‖f‖ ∧ ∀ x : s, g x = f x := by
  let e := rep 𝕜 E
  obtain ⟨g,hg,h⟩ := extendPi s (e.toContinuousLinearMap.comp f)
  refine ⟨e.symm.toContinuousLinearMap.comp g, ?_, fun x => ?_⟩
  · apply (ContinuousLinearMap.opNorm_comp_le ..).trans
    apply (mul_le_mul_of_nonneg_left (hg.trans (e.toContinuousLinearMap.opNorm_comp_le f))
      (norm_nonneg _)).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _)
  · change e.symm (g _) = _
    rw [h]
    exact e.symm_apply_apply _

theorem extend (s : Submodule 𝕜 X) (f : s →L[𝕜] InjectiveBox ι E) :
    ∃ g : X →L[𝕜] InjectiveBox ι E, ‖g‖ ≤ cost 𝕜 E * ‖f‖ ∧ ∀ x : s, g x = f x := by
  choose g h eq using fun i => extend_coord s ((proj 𝕜 i).comp f)
  have b (i : ι) : ‖g i‖ ≤ cost 𝕜 E * ‖f‖ :=
    (h i).trans <| mul_le_mul_of_nonneg_left
      (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x =>
        (norm_apply_le (f x) i).trans (f.le_opNorm x)) (cost_pos ..).le
  exact ⟨family g (mul_nonneg (cost_pos ..).le (norm_nonneg _)) b, norm_family ..,
    fun x => lp.ext (funext fun i => eq i x)⟩

end InjectiveBox

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
