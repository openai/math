module

public import OAI.NumberTheory.Langlands.AG.CapBundle

import OAI.NumberTheory.Langlands.AG.PairOct

/-!
# Elementary bundle and Koszul rules
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG


open Mesh
open scoped TensorProduct

variable {k : Type} [Field k] {X : Space k}

namespace WPerf

lemma Triangle.iso_right {P Q R R' : WPerf X} (h : P.Triangle Q R) (e : R'.Iso R) :
    P.Triangle Q R' := by
  obtain ⟨i,d⟩ := iso_iff_cd.mp e
  exact triangle_iff_cd.mpr ((triangle_iff_cd.mp h).resolve
    (CD.resolution_self P.perf_cd) (CD.resolution_self Q.perf_cd)
    ⟨R'.perf_cd,i,fun _ x => (d x).qi⟩)

variable (L M : QC.Line X) (a : L.sheaf.Sec) (b : M.sheaf.Sec)

/-- Apply octahedral triangle to O → L → L tensor M. -/
lemma triangle_tensor_kosz :
    Triangle (kosz L a) (kosz (L.mul M) (a.tensor b)) ((kosz M b).tensor (bundle L.bund)) := by
  have h := @triangle_pair_comp k _ X _ _ _ _
    (Bund.unit X).bun L.bund.bun (L.mul M).bund.bun
    (QC.mdHom a.hom) (QC.mdHom (b.right L.sheaf))
  have e : QC.mdHom a.hom ≫ QC.mdHom (b.right L.sheaf) =
      QC.mdHom (a.tensor b).hom := by
    change QC.mdHom (a.hom ≫ b.right L.sheaf) = _
    rfl
  rw [e] at h
  refine h.iso_right (tensor_pair (QC.cross (QC.tensorLid _)) (QC.cross (QC.tensorComm ..))
    _ _ ?_)
  intro A x c m
  change A at c
  change (c • m) ⊗ₜ[A] b.eval x = m ⊗ₜ[A] (c • b.eval x)
  rw [TensorProduct.tmul_smul,TensorProduct.smul_tmul']

end WPerf


namespace WK

lemma bundle_ses (E F G : Bund X)
    (a : E.obj ⟶ F.obj) (b : F.obj ⟶ G.obj)
    (h : ∀ ⦃A⦄ (x : X A), Function.Injective (a.app x) ∧
      Function.Exact (a.app x) (b.app x) ∧ Function.Surjective (b.app x)) :
    bundle F = bundle E + bundle G := by
  have t : MD.SES E.obj.md F.obj.md G.obj.md :=
    ⟨QC.mdHom a,QC.mdHom b,h⟩
  obtain ⟨_,r,_,q⟩ := t.triangle 0
  refine of_triangle _ _ _ (WPerf.triangle_iff_cd.mpr (r.resolve ?_ ?_ ?_))
  · exact CD.resolution_self (WPerf.perf_cd _)
  · exact CD.resolution_self (WPerf.perf_cd _)
  · exact (CD.resolution_self (WPerf.perf_cd _)).of_trans q

variable (k)

lemma koszAPI : KoszAPI k where
  bundle_tensor E F := by
    rw [bundle,bundle,bundle,mul_of]
    symm
    exact of_iso (WPerf.tensor_module (QC.cross (Iso.refl _))) _ _
  kosz_iso L M a b e h _ _ _ := by
    rw [← WK.mul_one (kosz ..),← bundle_unit,kosz,bundle,mul_of]
    refine of_iso (WPerf.tensor_pair (QC.cross (QC.tensorRid _))
      (QC.cross (QC.tensorRid _ ≪≫ e)) _ _ ?_) _ _
    intro A x c d
    subst b
    change A at c d
    change ((d*c) • (e.hom.app x (a.eval x))) =
      e.hom.app x (d • (c • a.eval x))
    rw [mul_smul,e.hom.app_smul,e.hom.app_smul]
  kosz_tensor L M a b _ _ _ _ := by
    rw [WK.mul_comm _ Set.inter_subset_left,kosz,kosz,kosz,bundle,mul_of]
    exact of_triangle _ _ _ (WPerf.triangle_tensor_kosz ..)

end WK
end OAI.NumberTheory.Langlands.AG
