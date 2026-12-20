module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.ModuleEvaluation.Affine

/-!
# Evaluating a module at ptOs
-/

@[expose] public section
noncomputable section
open _root_.AlgebraicGeometry CategoryTheory Function OAI.NumberTheory.Transcendence

variable {X : Scheme.{0}} {x : X} {U : X.Opens}

namespace AlgebraicGeometry.Scheme

lemma ptOs_lands (hx : x ∈ U) : (X.ptOs x).Lands U :=
  fun z _ => by
    have : X.fromSpecStalk x z ⤳ x := range_fromSpecStalk.le ⟨z,rfl⟩
    exact this.mem_open U.2 hx

lemma evalSec_ptOs (hx : x ∈ U) :
    (X.ptOs x).evalSec (ptOs_lands hx) = X.𝒪.germ U x ⟨hx⟩ := by
  apply RingHom.ext
  intro s
  obtain ⟨t,rfl⟩ := (X.secEquiv U).surjective s
  rw [pt.evalSec_secEquiv]
  unfold ptOs
  dsimp
  erw [Hom.appLE, fromSpecStalk_app hx, Category.assoc, Category.assoc]
  erw [← Functor.map_comp, (Spec (X.presheaf.stalk x)).presheaf.map_id (Opposite.op ⊤), Category.comp_id]
  exact (Sp.global.symm_apply_apply _).trans (X.secEquiv_apply t x ⟨hx⟩).symm


end AlgebraicGeometry.Scheme

namespace OAI.NumberTheory.Transcendence.ModSh.QC

variable {M : X.Mod} (h : M.QC)

include h

private lemma chart (hu : IsAffineOpen U) (hx : x ∈ U) :
    ∃ e : M.pt (X.ptOs x) ≃ₗ[X.Os x] M x,
      ∀ s : M.Sec U, e (M.secPt _ (Scheme.ptOs_lands hx) s) = s x ⟨hx⟩ := by
  have a := h.isBC_secPt hu _ (Scheme.ptOs_lands hx)
  have b := h.isBC_germ hu x ⟨hx⟩
  conv_lhs at a => rw [Scheme.evalSec_ptOs hx]
  exact ⟨a.liftEquiv b, a.liftEquiv_apply b⟩

lemma exists_ptOsEquiv (x : X) :
    ∃ e : M.pt (X.ptOs x) ≃ₗ[X.Os x] M x,
      ∀ (U : X.Opens) (hx : x ∈ U) (s : M.Sec U),
        e (M.secPt _ (Scheme.ptOs_lands hx) s) = s x ⟨hx⟩ := by
  obtain ⟨V,hV,hv,_⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : X.Opens) from trivial)
  obtain ⟨e,he⟩ := h.chart hV hv
  refine ⟨e,fun U hu s => ?_⟩
  obtain ⟨W,hW,hw,g⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ V ⊓ U from ⟨hv,hu⟩)
  obtain ⟨f,hf⟩ := h.chart hW hw

  have ef : e.toLinearMap = f.toLinearMap := by
    refine (h.isBC_secPt hV _ (Scheme.ptOs_lands hv)).ext (fun t => ?_)
    rw [LinearEquiv.coe_coe, LinearEquiv.coe_coe, he]
    have le : W ≤ V := fun _ hw => (g hw).1
    specialize hf (M.res (homOfLE le) t)
    rw [secPt_res] at hf
    exact hf.symm
  rw [show e = f from LinearEquiv.toLinearMap_injective ef]
  have le : W ≤ U := fun _ hw => (g hw).2
  specialize hf (M.res (homOfLE le) s)
  rw [secPt_res] at hf
  exact hf

def ptOsEquiv (x : X) := (h.exists_ptOsEquiv x).choose

lemma ptOsEquiv_secPt (hx : x ∈ U) (s : M.Sec U) :
    h.ptOsEquiv x (M.secPt _ (Scheme.ptOs_lands hx) s) = s x ⟨hx⟩ :=
  (h.exists_ptOsEquiv x).choose_spec U hx s

end OAI.NumberTheory.Transcendence.ModSh.QC
