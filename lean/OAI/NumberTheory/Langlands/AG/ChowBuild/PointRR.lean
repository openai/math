module

public import OAI.NumberTheory.Langlands.AG.ChowBuild.QTop
public import OAI.NumberTheory.Langlands.AG.ChowDegree

import OAI.NumberTheory.Langlands.AG.QC.PushSpec
import OAI.NumberTheory.Langlands.AG.Locally
import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# The normalization at the point
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace ChowBuild

open Space

variable {k : Type} [Field k]
variable {X Y Z S T U : Space k}


lemma reduced_base : Reduced (pt k) := by
  have : IsReduced (baseAlg k) := inferInstanceAs (IsReduced k)
  have h := (mem_red_iff (X := pt k) (A := baseAlg k) (S := Set.univ) ()).mpr (by simp)
  intro A _
  exact ((pt k).red _).map (fromBase A) h

lemma flat_base (X : Space k) [IsScheme X] : Flat (toPt X) := by
  have h : Flat (toPt X ≫ (ptIso k).hom) :=
    Locally.of_onCharts (fun A _ _ => by
      change (algebraMap k A).Flat
      rw [RingHom.flat_algebraMap_iff]
      infer_instance)
  simpa only [Category.assoc,Iso.hom_inv_id,Category.comp_id] using!
    h.comp ((OpenImm.of_isIso (ptIso k).inv).locally _)

lemma pointSheaf_iso (hr : Reduced X) (x : X.Pt) (hx : ∀ y, x ≤ y) :
    Nonempty (pointSheaf x ≅ QC.unit X) := by
  have := Set.eq_univ_of_forall (fun y => (hx y).mem_closure)
  have : IsIso (redPt x).ι := (Space.isIso_iff_bijective _).mpr fun A =>
    ⟨app_injective _, fun z => ⟨⟨z, by rw [redPt,this]; exact hr z⟩,rfl⟩⟩
  let := QC.hasPush_of_iso (redPt x).ι
  exact ⟨((QC.pullPushAdj (redPt x).ι).rightAdjointUniq
    (QC.pullEquivalence (asIso (redPt x).ι)).toAdjunction).app (QC.unit _)⟩

variable [ChowField k] [ChowBM k] [BMLibrary k] [QP X]
variable [GBasic k]

lemma top_eq_cl (hr : Reduced X) (x : X.Pt) (hx : ∀ y, x ≤ y) :
    topClass X (iDim x) = cl X x := by
  rw [← Cy.classMap_gen, ← G.rr_realize, G.realize_gen, ← G.proj_rr,
    G.cl_iso _ (pointSheaf_iso hr x hx).some]; rfl

variable [Refinement k]

lemma top_pt : topClass (pt k) 0 = ptClass k :=
  (iDim_pt (basePt k)) ▸ top_eq_cl reduced_base (basePt k) (fun y => (eq_basePt y).ge)

lemma rrClass_pt : rrClass (pt k) = ptClass k := by
  have hg : rrClass (pt k) ∈ grade (pt k) 0 := by
    rw [← ptDeg_spec (rrClass (pt k))]
    exact Submodule.smul_mem _ _ (ptClass_grade k)
  rw [← top_pt, topClass, (CycleAPI.split _).proj_self hg]

end ChowBuild
end OAI.NumberTheory.Langlands.AG
