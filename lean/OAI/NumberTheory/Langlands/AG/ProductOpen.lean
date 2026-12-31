module

public import OAI.NumberTheory.Langlands.AG.SpacePoint
public import OAI.NumberTheory.Langlands.AG.Limits
import OAI.NumberTheory.Langlands.AG.PointEq
import Mathlib.RingTheory.Spectrum.Prime.Chevalley

/-!
# Projections from a product over a field

No geometric assumptions on either space. Use openness on affine schemes
and the definition of the topology.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG
open Space CategoryTheory
open scoped TensorProduct

variable {k : Type} [Field k]

lemma isOpenMap_prod_fst (X Y : Space k) :
    IsOpenMap (ptMap (prod.fst (X := X) (Y := Y))) := by
  intro s hs
  rw [pt_isOpen]
  intro A x
  apply isOpen_iff_mem_nhds.mpr
  rintro p ⟨w, hw, e⟩
  induction w using Pt.inductionOn with
  | _ B z q =>
    rw [ptMap_point] at e
    obtain ⟨D, φ, ψ, r, rfl, rfl, e'⟩ := (point_eq_iff ..).mp e.symm
    let C := CommAlgCat.of k (A ⊗[k] B)
    let i : A ⟶ C := CommAlgCat.ofHom Algebra.TensorProduct.includeLeft
    let j : B ⟶ C := CommAlgCat.ofHom Algebra.TensorProduct.includeRight
    let g : C ⟶ D := CommAlgCat.ofHom
      (Algebra.TensorProduct.lift φ.hom ψ.hom (fun _ _ => Commute.all ..))
    have eg : i ≫ g = φ :=
      congrArg CommAlgCat.ofHom
        (Algebra.TensorProduct.lift_comp_includeLeft φ.hom ψ.hom (fun _ _ => Commute.all ..))
    have fg : j ≫ g = ψ :=
      congrArg CommAlgCat.ofHom
        (Algebra.TensorProduct.lift_comp_includeRight φ.hom ψ.hom (fun _ _ => Commute.all ..))
    let w : (X ×ₛ Y) C := (X.map i x, Y.map j z.2)
    have m : (X ×ₛ Y).map g w = (X ×ₛ Y).map ψ z :=
      Prod.ext (by
        change X.map g (X.map i x) = _
        rw [← X.map_comp, eg]
        exact e') (by
        change Y.map g (Y.map j z.2) = Y.map ψ z.2
        rw [← Y.map_comp, fg])

    have op : IsOpenMap (primeMap i) :=
      PrimeSpectrum.isOpenMap_comap_algebraMap_tensorProduct_of_field
    refine mem_nhds_iff.mpr ⟨_, ?_, op _ (hs.preimage (continuous_point w)), ?_⟩
    · rintro _ ⟨q, hq, rfl⟩
      refine ⟨_, hq, ?_⟩
      rw [ptMap_point]
      exact point_map _ _ _
    · refine ⟨primeMap g r, ?_, by rw [← primeMap_comp, eg]⟩
      rw [Set.mem_preimage, ← point_map, m, point_map]
      exact hw

lemma isOpenMap_of_pb_prod {X Y P : Space k} {a : P ⟶ X} {b : P ⟶ Y}
    (sq : IsPullback a b X.toPt Y.toPt) :
    IsOpenMap (ptMap a) := by
  let e := IsPullback.isoIsPullback _ _ sq (prod.isPullback ..)
  have ha : ptMap a = ptMap prod.fst ∘ ptHomeo e := by
    funext x
    change _ = ptMap _ (ptMap e.hom x)
    rw [← ptMap_comp, IsPullback.isoIsPullback_hom_fst]
  rw [ha]
  exact (isOpenMap_prod_fst X Y).comp (ptHomeo e).isOpenMap

lemma isOpenMap_prod_snd (X Y : Space k) :
    IsOpenMap (ptMap (prod.snd (X := X) (Y := Y))) :=
  isOpenMap_of_pb_prod (prod.isPullback ..).flip

end OAI.NumberTheory.Langlands.AG
