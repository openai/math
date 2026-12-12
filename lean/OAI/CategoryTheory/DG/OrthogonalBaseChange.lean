import OAI.CategoryTheory.DG.OrthogonalGenerators
import OAI.CategoryTheory.DG.PointedEndomorphisms
import OAI.CategoryTheory.DG.SeamRigidity
import OAI.Geometry.ExoticSphere.SlotAction.TensorGenerators

/-!
Orthogonal generators reduce two-sided base change to a square of endomorphism algebras and detect
vanishing of cross terms.
-/

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace CategoryTheory.DG

open DG _root_.CategoryTheory

variable {A B C D : DG.DGCat}
variable {s : A ⟶ B} {t : A ⟶ C} {i : B ⟶ D} {j : C ⟶ D}
variable [BarBaseChange]

theorem TwoSidedBeckChevalley.vanish
    (w : TwoSidedBeckChevalley s t i j) {M : Type} (g : M → A.Obj)
    (gen : A.bundled.Generates g)
    (orth : Pairwise (fun x y => A.bundled.Orthogonal (g x) (g y)))
    (b : B.Obj) (c : C.Obj)
    (h : ∀ x, B.bundled.Orthogonal b (s.obj (g x)) ∨ C.bundled.Orthogonal (t.obj (g x)) c) :
    D.bundled.Orthogonal (i.obj b) (j.obj c) :=
  ⟨w.fst.orth_vanish g gen (fun _ _ n => (orth n).1) b c
    (fun x => (h x).imp And.left And.left),
   w.snd.orth_vanish g gen (fun _ _ n => (orth n).1) c b
    (fun x => (h x).symm.imp And.right And.right)⟩

open GraphBaseChange

theorem TwoSidedBeckChevalley.baseChange_of_orthogonal_generators
    (w : TwoSidedBeckChevalley s t i j) {M : Type} (g : M → A.Obj)
    (gen : A.bundled.Generates g)
    (orth : Pairwise (fun x y => A.bundled.Orthogonal (g x) (g y)))
    {a : A.Obj} (o : M) (e : g o = a)
    {b : B.Obj} {c : C.Obj} {d : D.Obj}
    (hs : s.obj a = b) (ht : t.obj a = c) (hi : i.obj b = d) (hj : j.obj c = d)
    (h : ∀ x, x ≠ o →
      B.bundled.Orthogonal b (s.obj (g x)) ∨ C.bundled.Orthogonal (t.obj (g x)) c)
    (sq : mapEndAlg s hs ≫ mapEndAlg i hi = mapEndAlg t ht ≫ mapEndAlg j hj) :
    DerivedBimodule.TwoSidedBaseChange sq :=
  ⟨w.fst.orth_endAlgebra g gen (fun _ _ n => (orth n).1) o e hs ht hi hj
    (fun x n => (h x n).imp And.left And.left) sq,
   w.snd.orth_endAlgebra g gen (fun _ _ n => (orth n).1) o e ht hs hj hi
    (fun x n => (h x n).symm.imp And.right And.right) sq.symm⟩

end CategoryTheory.DG

namespace Geometry.ExoticSphere.SlotAction

open OAI.CategoryTheory.DG GluingSquare
variable [BarBaseChange] {Y : SplitDiagram (TermContext Color) DGCat} {b : Bool}

theorem GluingSquare.generatorsCompatible (w : TwoSidedBeckChevalley (toSlots Y b) (toVertices Y b)
      (fromSlots Y b) (fromVertices Y b)) :
    GeneratorsCompatible Y b :=
  fun _ g => w.swap.vanish g

theorem GluingSquare.atVacuumDiagram (w : TwoSidedBeckChevalley (toSlots Y b) (toVertices Y b)
      (fromSlots Y b) (fromVertices Y b))
    (h : HasGeneratingFamily Y b) :
    DerivedBimodule.TwoSidedBaseChange (square Y.contextPoints.endAlgebra b) := by
  obtain ⟨_, g, o, gen, orth, e, k⟩ := h
  exact w.baseChange_of_orthogonal_generators g gen orth o e
    (Y.map_distinguishedObj ((Incidences' b).act Bands' (total_incidenceToSlots b)))
    (Y.map_distinguishedObj ((Incidences' b).act (Vertices' b) (total_left b)))
    (Y.map_distinguishedObj (Bands'.act (Ambient b) (total_stack b)))
    (Y.map_distinguishedObj ((Vertices' b).act (Ambient b) (total_glueVertices b)))
    (fun x n => (k x n).symm.imp CategoryTheory.BigradedDG.Morita.BundledCategory.Orthogonal.symm CategoryTheory.BigradedDG.Morita.BundledCategory.Orthogonal.symm)
    (square Y.contextPoints.endAlgebra b)

end Geometry.ExoticSphere.SlotAction

end

end OAI
