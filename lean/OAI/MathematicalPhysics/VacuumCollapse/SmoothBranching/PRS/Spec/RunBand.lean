module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Tempo

/-!
# The energy packet space

We use complex-valued angular-mode data continuous in energy on a fixed closed
band, vanishing at the edges. This is the Banach space in the infinite-dimensional
blocks of the scattering matrix (PRS I.C).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open Set
open scoped FastInstances FastInstances.Normed Tempo

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]

local notation "K" => Icc (1.6 : ℝ) 1.9

private def left : K := ⟨1.6, by constructor <;> norm_num⟩
private def right : K := ⟨1.9, by constructor <;> norm_num⟩

private def boundary : C(K, E) →L[ℂ] E × E :=
  (ContinuousMap.evalCLM ℂ left).prod (ContinuousMap.evalCLM ℂ right)

private structure Backing where
  Space : Type
  [group : NormedAddCommGroup Space]
  [module : NormedSpace ℂ Space]
  copy : Space ≃ₗᵢ[ℂ] (boundary E).toLinearMap.ker

private opaque backing : Backing E :=
  { Space := (boundary E).toLinearMap.ker
    copy := LinearIsometryEquiv.refl ℂ _ }

public section

/-- Energy packet, extended by zero outside the band. -/
def Packet : Type := (backing E).Space

@[no_expose] instance : NormedAddCommGroup (Packet E) := (backing E).group
@[no_expose] instance : NormedSpace ℂ (Packet E) := (backing E).module

namespace Packet

private def copy : Packet E ≃ₗᵢ[ℂ] (boundary E).toLinearMap.ker :=
  (backing E).copy

instance [CompleteSpace E] : CompleteSpace (Packet E) := by
  let : CompleteSpace (boundary E).toLinearMap.ker :=
    (boundary E).isClosed_ker.completeSpace_coe
  exact (copy E).toIsometryEquiv.completeSpace_iff.mpr inferInstance

variable {E}

/-- Restrict to the closed band. -/
def incl : Packet E →L[ℂ] C(K, E) :=
  (boundary E).toLinearMap.ker.subtypeL.comp (copy E).toContinuousLinearEquiv.toContinuousLinearMap

lemma norm_incl (p : Packet E) : ‖incl p‖ = ‖p‖ :=
  (copy E).norm_map p

private lemma bound_incl (p : Packet E) : boundary E (incl p) = 0 :=
  (copy E p).property

private def box : ℝ → K := projIcc _ _ (by norm_num)

@[no_expose] instance : CoeFun (Packet E) (fun _ => ℝ → E) where
  coe p e := incl p (box e)

/-- Evaluation, after extending by zero outside the band. -/
def eval (e : ℝ) : Packet E →L[ℂ] E :=
  (ContinuousMap.evalCLM ℂ (box e)).comp incl

lemma eval_apply (e : ℝ) (p : Packet E) : eval e p = p e := by exact Eq.refl (p e)

lemma incl_apply (p : Packet E) (e : K) : incl p e = p e :=
  congrArg (incl p) (projIcc_of_mem _ e.2).symm

lemma vanish (p : Packet E) {e : ℝ} (he : e ∉ Ioo 1.6 1.9) : p e = 0 := by
  change incl p (projIcc _ _ _ _) = 0
  rcases le_or_gt e 1.6 with h|h
  · rw [projIcc_of_le_left _ h]
    exact congrArg Prod.fst (bound_incl p)
  · rw [projIcc_of_right_le _ (le_of_not_gt fun h' => he ⟨h,h'⟩)]
    exact congrArg Prod.snd (bound_incl p)

lemma norm_apply_le (p : Packet E) (e : ℝ) : ‖p e‖ ≤ ‖p‖ :=
  ((incl p).norm_coe_le_norm _).trans_eq (norm_incl p)

lemma norm_le (p : Packet E) {b : ℝ} : ‖p‖ ≤ b ↔ ∀ e ∈ K, ‖p e‖ ≤ b := by
  refine ⟨fun h _ _ => (norm_apply_le _ _).trans h, fun h => ?_⟩
  have hb := (norm_nonneg _).trans (h _ left.2)
  rw [← norm_incl, ContinuousMap.norm_le _ hb]
  intro e
  rw [incl_apply]
  exact h _ e.2

lemma continuous_eval : Continuous (fun t : Packet E × ℝ => t.1 t.2) :=
  (incl.continuous.comp continuous_fst).eval (continuous_projIcc.comp continuous_snd)

lemma continuous (p : Packet E) : Continuous p :=
  continuous_eval.comp (continuous_const.prodMk continuous_id)

@[simp] lemma zero_apply (e : ℝ) : (0 : Packet E) e = 0 :=
  (eval e).map_zero
@[simp] lemma add_apply (p q : Packet E) (e : ℝ) : (p+q) e = p e + q e :=
  (eval e).map_add p q
@[simp] lemma sub_apply (p q : Packet E) (e : ℝ) : (p-q) e = p e - q e :=
  (eval e).map_sub p q
@[simp] lemma neg_apply (p : Packet E) (e : ℝ) : (-p) e = -p e :=
  (eval e).map_neg p
@[simp] lemma smul_apply (p : Packet E) (c : ℂ) (e : ℝ) : (c • p) e = c • p e :=
  (eval e).map_smul _ _
@[simp] lemma smul_apply_real (p : Packet E) (c : ℝ) (e : ℝ) : (c • p) e = c • p e :=
  (eval e).map_smul_of_tower _ _

lemma ext_band {p q : Packet E} (h : ∀ e ∈ K, p e = q e) : p = q := by
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  apply (norm_le _).mpr
  intro e he
  rw [sub_apply, h _ he, sub_self, norm_zero]

@[ext] lemma ext {p q : Packet E} (h : ∀ e, p e = q e) : p = q :=
  ext_band fun _ _ => h _

private def t (e : K) : ℂ := ((e:ℝ) - 1.6)/0.3

private def extension : E × E →L[ℂ] C(K, E) :=
  let ct : Continuous t :=
    ((Complex.continuous_ofReal.comp continuous_subtype_val).sub continuous_const).div_const _
  { toFun := fun v => ⟨fun e => (1 - t e) • v.1 + t e • v.2,
      ((continuous_const.sub ct).smul continuous_const).add (ct.smul continuous_const)⟩
    map_add' := by
      intro v w
      ext
      simp only [ContinuousMap.coe_mk, Prod.fst_add, Prod.snd_add, ContinuousMap.add_apply,
        smul_add]
      rw [add_add_add_comm]
    map_smul' := by
      intro c v
      ext
      simp only [ContinuousMap.coe_mk, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply,
        ContinuousMap.smul_apply, smul_add]
      rw [smul_comm _ c v.1, smul_comm _ c v.2]
    cont := ContinuousMap.continuous_of_continuous_uncurry _
      (((continuous_const.sub (ct.comp continuous_snd)).smul continuous_fst.fst).add
        ((ct.comp continuous_snd).smul continuous_fst.snd)) }

private lemma boundary_extension (v : E × E) : boundary E (extension v) = v := by
  have l : t left = 0 := by norm_num [t,left]
  have r : t right = 1 := by norm_num [t,right]
  apply Prod.ext
  · change (1 - t left) • v.1 + t left • v.2 = _
    rw [l, sub_zero, one_smul, zero_smul, add_zero]
  · change (1 - t right) • v.1 + t right • v.2 = _
    rw [r, sub_self, zero_smul, one_smul, zero_add]

/-- Project onto packets (remove endpoint values by interpolation). -/
def project : C(K, E) →L[ℂ] Packet E :=
  let P := ContinuousLinearMap.id ℂ _ - extension.comp (boundary E)
  (copy E).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (P.codRestrict _ fun f => by
      change boundary E (f - extension (boundary E f)) = 0
      rw [map_sub, boundary_extension, sub_self])

private lemma incl_project (f : C(K, E)) (h : boundary E f = 0) : incl (project f) = f := by
  have h' : f - extension (boundary E f) = f := by rw [h, map_zero, sub_zero]
  refine Eq.trans ?_ h'
  exact congrArg Subtype.val ((copy E).apply_symm_apply ⟨_, by
    change boundary E (f - extension (boundary E f)) = 0
    rw [h', h]⟩)

lemma project_incl (p : Packet E) : project (incl p) = p := by
  apply (copy E).injective
  exact Subtype.ext (incl_project _ (bound_incl p))

/-- Make a packet from a continuous function vanishing outside the band.
Reads only on the closed band; fallback for discontinuous input. -/
def mk (f : ℝ → E) : Packet E :=
  project (ContinuousMap.mkD (fun e : K => f e) 0)

lemma mk_eq (f : ℝ → E) :
    mk f = project (ContinuousMap.mkD (fun e : K => f e) 0) := by
  exact Eq.refl _

lemma mk_on {f : ℝ → E} (hf : ContinuousOn f K)
    (l : f 1.6 = 0) (r : f 1.9 = 0) {e : ℝ} (he : e ∈ K) : mk f e = f e := by
  have hc : Continuous (fun e : K => f e) := hf.domRestrict
  rw [← incl_apply _ ⟨e,he⟩, mk_eq, ContinuousMap.mkD_of_continuous hc,
    incl_project (E := E) ⟨_,hc⟩ (Prod.ext l r)]
  rfl

lemma mk_apply {f : ℝ → E} (hf : Continuous f)
    (hz : ∀ e ∉ Ioo 1.6 1.9, f e = 0) (e : ℝ) : mk f e = f e := by
  by_cases he : e ∈ Ioo 1.6 1.9
  · exact mk_on hf.continuousOn (hz _ (by simp)) (hz _ (by simp)) ⟨he.1.le, he.2.le⟩
  · rw [vanish _ he, hz _ he]

lemma mk_congr {f g : ℝ → E} (h : EqOn f g K) : mk f = mk g := by
  rw [mk_eq, mk_eq, show (fun e : K => f e) = fun e : K => g e from funext fun e => h e.2]

end Packet
end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec
