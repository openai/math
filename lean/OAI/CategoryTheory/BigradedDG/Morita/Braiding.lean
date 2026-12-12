import OAI.CategoryTheory.BigradedDG.Morita.OppositeKernels
import OAI.CategoryTheory.PointedTensorProduct

/-!
The associator and braiding act naturally on algebra morphism classes and on their pointed
representatives.
-/

namespace OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory MonoidalCategory
open DG OAI.Algebra.BigradedComplex BigradedDG Pointed

variable {A B C D : Morita.DGAlgebra}

def opposite (f : AlgebraMorphismClass A B) : AlgebraMorphismClass A.op B.op :=
  f.asPointedFunctor.op.onBasepointEnd

lemma opposite_mapsTo (f : AlgebraMorphismClass A B) :
    f.opposite.asPointedFunctor = f.asPointedFunctor.op := by
  apply PointedFunctor.onBasepointEnd_injective_from_alg
  erw [PointedFunctor.onBasepointEnd_asPointedFunctor]
  rfl

lemma opposite_comp (f : AlgebraMorphismClass A B) (g : AlgebraMorphismClass B C) :
    (f ≫ₜ g).opposite = f.opposite ≫ₜ g.opposite := by
  apply asPointedFunctor_bijective.injective
  erw [asPointedFunctor_comp, opposite_mapsTo, opposite_mapsTo, opposite_mapsTo,
      asPointedFunctor_comp, PointedFunctor.op_compose]

lemma opposite_id (A) : (id A).opposite = id A.op := by
  apply asPointedFunctor_bijective.injective
  erw [opposite_mapsTo, asPointedFunctor_id, PointedFunctor.op_unit, asPointedFunctor_id]

lemma IsIso.opposite_isIso {f : AlgebraMorphismClass A B} (h : f.IsIso) : f.opposite.IsIso := by
  refine (isIso_iff _).mpr ⟨h.inv.opposite, ?_, ?_⟩
  · rw [← opposite_comp, h.left, opposite_id]
  · rw [← opposite_comp, h.right, opposite_id]

lemma opposite_ofMorphism {F : AlgebraMorphism A B} (r : RightAdjoint F) :
    F.algebraClass.opposite = r.opposite.algebraClass := by
  apply asPointedFunctor_bijective.injective
  erw [asPointedFunctor_ofMorphism, opposite_mapsTo, asPointedFunctor_ofMorphism,
      PointedFunctor.op_pointedFunctor r]

lemma opposite_onCohomology (f : AlgebraMorphismClass A B) (x : A.cohomHom () ()) :
    f.opposite.onCohomology (Morita.opposite A x) = Morita.opposite B (f.onCohomology x) := by
  induction f using ind with | ofAlgebraClass F =>
  rw [opposite_ofMorphism F.rightAdjointData]
  exact F.rightAdjointData.opposite_h x

lemma opposite_algebraMap (f : AlgebraMorphismClass A B) (x : AlgebraCohomology A) :
    f.opposite.algebraMap (toEnd x.val) = toEnd (f.algebraMap x).val :=
  opposite_onCohomology f x.val

lemma asPointedFunctor_ofFunctor (f : DGFunctor A B) :
    (ofFunctor f).asPointedFunctor = PointedFunctor.strict (alg A) (alg B) f (by rfl) :=
  asPointedFunctor_ofMorphism _

lemma opposite_ofFunctor (f : A ⟶ B) :
    (ofFunctor f).opposite = ofFunctor (A := A.op) (B := B.op) (DGCat.opp.map (X := A.toCategory)
        (Y := B.toCategory) f) := by
  apply asPointedFunctor_bijective.injective
  rw [opposite_mapsTo, asPointedFunctor_ofFunctor, asPointedFunctor_ofFunctor]
  exact PointedFunctor.op_strict (X := alg A) (Y := alg B) f (by rfl)

open DGCat in
private lemma ofFunctor_pointed {X Y : PointedCategory} (f : X.dgc ⟶ Y.dgc)
    (h : f.obj X.basepoint = Y.basepoint) (g : Morita.DGFunctor X.basepointEnd Y.basepointEnd)
    (m : HEq (g.map () ()) (f.map X.basepoint X.basepoint)) :
    (PointedFunctor.strict X Y f h).onBasepointEnd = ofFunctor g := by
  have corner (Z : PointedCategory) :
      Z.basepointInclusion = PointedFunctor.strict (alg Z.basepointEnd) Z (Z.A.inclusionFunctor _) rfl :=
    rfl
  apply PointedFunctor.onBasepointEnd_eq
  erw [corner, corner, asPointedFunctor_ofFunctor, ← PointedFunctor.strict_comp,
      ← PointedFunctor.strict_comp]
  apply PointedFunctor.strict_congr
  rcases Y with ⟨y, j⟩
  change X.dgc ⟶ y.dgCategory at f
  change (f : X.dgc ⟶ y.dgCategory).obj X.basepoint = j at h
  subst j
  apply DGFunctor.ext' (by rfl)
  rintro ⟨⟩ ⟨⟩
  exact m

def braiding (A B : Morita.DGAlgebra) : AlgebraMorphismClass (A ▪ B) (B ▪ A) :=
  ofFunctor (β_ A B).hom

def associator (A B C : Morita.DGAlgebra) : AlgebraMorphismClass ((A ▪ B) ▪ C) (A ▪ (B ▪ C)) :=
  ofFunctor (α_ A B C).hom

lemma braiding_pointed (X Y : PointedCategory) :
    (PointedFunctor.braid X Y).onBasepointEnd = braiding X.basepointEnd Y.basepointEnd := by
  rw [PointedFunctor.braid_strict]
  apply ofFunctor_pointed; rfl

lemma associator_pointed (X Y Z : PointedCategory) :
    (PointedFunctor.rassociate X Y Z).onBasepointEnd = associator X.basepointEnd Y.basepointEnd
      Z.basepointEnd := by
  rw [PointedFunctor.rassociate_strict]
  apply ofFunctor_pointed; rfl

lemma braiding_natural (f : AlgebraMorphismClass A C) (g : AlgebraMorphismClass B D) :
    f.tensor g ≫ₜ braiding C D = braiding A B ≫ₜ g.tensor f := by
  have h :=
    congrArg PointedFunctor.onBasepointEnd (PointedFunctor.braid_nat f.asPointedFunctor
        g.asPointedFunctor)
  simp only [PointedFunctor.onBasepointEnd_compose, PointedFunctor.onBasepointEnd_tensor,
      PointedFunctor.onBasepointEnd_asPointedFunctor, braiding_pointed] at h
  exact h

lemma braiding_twice (A B) :
    braiding A B ≫ₜ braiding B A = id _ := by
  have h := congrArg PointedFunctor.onBasepointEnd (PointedFunctor.braid_braid (alg A) (alg B))
  simp only [PointedFunctor.onBasepointEnd_compose, PointedFunctor.onBasepointEnd_unit,
      braiding_pointed] at h
  exact h

lemma associator_natural {E F : Morita.DGAlgebra} (f : AlgebraMorphismClass A D)
    (g : AlgebraMorphismClass B E) (k : AlgebraMorphismClass C F) :
    (f.tensor g).tensor k ≫ₜ associator D E F = associator A B C ≫ₜ f.tensor (g.tensor k) := by
  have h :=
    congrArg PointedFunctor.onBasepointEnd (PointedFunctor.rassociate_nat f.asPointedFunctor
        g.asPointedFunctor k.asPointedFunctor)
  simp only [PointedFunctor.onBasepointEnd_compose, PointedFunctor.onBasepointEnd_tensor,
      PointedFunctor.onBasepointEnd_asPointedFunctor, associator_pointed] at h
  exact h

lemma IsIso.tensor {f : AlgebraMorphismClass A B} {g : AlgebraMorphismClass C D} (i : f.IsIso)
    (j : g.IsIso) :
    (f.tensor g).IsIso :=
  (isIso_iff _).mpr ⟨i.inv.tensor j.inv, by rw [← tensor_comp, i.left, j.left, tensor_id],
    by rw [← tensor_comp, i.right, j.right, tensor_id]⟩

private lemma left_braiding_eq_right (X Y : PointedCategory) :
    PointedFunctor.fst X Y ≫ᵥ PointedFunctor.braid X Y = PointedFunctor.snd Y X := by
  have u : PointedFunctor.runit X ≫ᵥ PointedFunctor.braid X atObjectUnit = PointedFunctor.lunit X :=
    ((PointedFunctor.presents_runit X).compose (PointedFunctor.presents_braid ..)).eq (PointedFunctor.presents_lunit X)
      (rightUnitor_inv_braiding X.marked)
  rw [PointedFunctor.fst_eq, PointedFunctor.assoc, PointedFunctor.braid_nat, ← PointedFunctor.assoc,
      u, PointedFunctor.snd_eq]

lemma first_braiding (A B) :
    (includeLeft A B).algebraClass ≫ₜ braiding A B = (includeRight B A).algebraClass := by
  have h := congrArg PointedFunctor.onBasepointEnd (left_braiding_eq_right (alg A) (alg B))
  rw [PointedFunctor.onBasepointEnd_compose, PointedFunctor.onBasepointEnd_fst,
      PointedFunctor.onBasepointEnd_snd, braiding_pointed] at h
  exact h

lemma last_braiding (A B) :
    (includeRight A B).algebraClass ≫ₜ braiding A B = (includeLeft B A).algebraClass := by
  rw [← first_braiding, assoc, braiding_twice, comp_id]

end

end OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass
