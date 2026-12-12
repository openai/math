import OAI.CategoryTheory.GroupoidCoefficients.DifferentialAlgebras
import OAI.CategoryTheory.GroupoidCoefficients.LabelledWords
import OAI.RepresentationTheory.Graded.MatrixTensor

/-!
An equivariant differential graded algebra and its maps induce a category and compatible base change
functors.
-/

namespace OAI.CategoryTheory.GroupoidCoefficients

noncomputable section

set_option genInjectivity false

open scoped Classical
open Function

open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Graded OAI.RepresentationTheory.Algebraic
  BigradedDG
open _root_.CategoryTheory DG DGCat
open OAI.Geometry.Skein.EnhancedSewing

variable {I J K : Type} {h : PhaseMode}

namespace LabelledWord

def pushAlign (x : LabelledWord h I) (f : I → J) :
    IdentifiesRep (pullCoordinates f) x.representation (x.push f).representation where
  idx := Equiv.refl x.cols
  m _ _ _ := rfl

def eraseAlign (x : LabelledWord h I) :
    IdentifiesRep (.id _) x.representation x.erase.representation where
  idx := Equiv.refl x.cols
  m _ _ _ := rfl

def eraseP (x : IndexedWord h I) : IndexedWord .bare I :=
  ⟨x.1.erase, x.2⟩

end LabelledWord

abbrev LabelledDGA (h : PhaseMode) (I : Type) :=
  GroupoidCoefficients.EquivariantDGA (LabelledWord.gaugeGroup h I)

namespace EquivariantDGA

variable (A : LabelledDGA h I) {B : LabelledDGA h J} {C : LabelledDGA h K}

abbrev indexedCategory : Morita.IndexedCategory (LabelledWord h I) :=
  A.equivariantStructure.homCategory LabelledWord.representation

abbrev dgCategory : DGCat := A.indexedCategory.toCategory

abbrev forgetGauge :
    EntryTest A.dgCategory (Cochain.bundle A.dg.toComplex) (LabelledWord.IndexedWord h I) :=
  A.equivariantStructure.entryTest LabelledWord.representation

variable {x y : LabelledWord h I}

def matrix (u : A.dgCategory.homComplex x y) : Matrix y.cols x.cols A.A :=
  (show x.representation.hom y.representation A.ρ from u).val

theorem matrix_ext {u v : A.dgCategory.homComplex x y}
    (h : ∀ i j, A.matrix u i j = A.matrix v i j) :
    u = v := Subtype.ext (Matrix.ext h)

variable {A} {f : I → J} {g : J → K} {E : LabelledDGA .bare I}

namespace Map

def post (m : A.Map B (pullCoordinates f)) : A.dgCategory ⟶ B.dgCategory :=
  A.equivariantStructure.mapHomCategory B.equivariantStructure _ (fun x :
      LabelledWord h I => x.pushAlign f) m.dmap m.intertwine

def mapCategory (m : A.Map E (.id _)) : A.dgCategory ⟶ E.dgCategory :=
  A.equivariantStructure.mapHomCategory E.equivariantStructure _ (fun x :
      LabelledWord h I => x.eraseAlign) m.dmap m.intertwine

open OAI.RepresentationTheory.Graded.EntryTest

theorem post_matrix (m : A.Map B (pullCoordinates f)) (u : A.dgCategory.homComplex x y)
    (i : y.cols) (j : x.cols) :
    B.matrix (chainMap (homMap m.post x y) u) i j = m.h (A.matrix u i j) := rfl

theorem post_evaluated (m : A.Map B (pullCoordinates f)) :
    A.forgetGauge.Witness B.forgetGauge m.post m.dmap.chainCompatible.map
      (fun x => LabelledWord.pushP x f) :=
  A.equivariantStructure.mapHomCategory_witness B.equivariantStructure _
    (fun x : LabelledWord h I => x.pushAlign f) m.dmap m.intertwine

theorem mapCategory_evaluated (m : A.Map E (.id _)) :
    A.forgetGauge.Witness E.forgetGauge m.mapCategory m.dmap.chainCompatible.map
      LabelledWord.eraseP :=
  A.equivariantStructure.mapHomCategory_witness E.equivariantStructure _
    (fun x : LabelledWord h I => x.eraseAlign) m.dmap m.intertwine

abbrev coeff {D : LabelledDGA h I} (m : A.Hom D) : A.dgCategory ⟶ D.dgCategory :=
  post (f := fun i => i) m

theorem post_id (A : LabelledDGA h I) (f : I → I)
    (m : A.Map A (pullCoordinates f)) (e : ∀ i, f i = i) (hm : ∀ a, m.h a = a) :
    m.post = 𝟙 A.dgCategory := by
  obtain rfl : f = fun i => i := funext e
  exact m.post_evaluated.ext (Witness.id _) (fun _ => rfl)
    (CochainMap.eq_of_apply_eq hm) (fun _ => rfl)

theorem post_comp {u : I → K} (m : A.Map B (pullCoordinates f))
    (n : B.Map C (pullCoordinates g)) (l : A.Map C (pullCoordinates u))
    (e : ∀ i, g (f i) = u i) (h : ∀ a, n.h (m.h a) = l.h a) :
    m.post ≫ n.post = l.post := by
  obtain rfl : g ∘ f = u := funext e
  exact (m.post_evaluated.comp n.post_evaluated).ext l.post_evaluated (fun _ => rfl)
    (CochainMap.eq_of_apply_eq h) (fun _ => rfl)

theorem post_square {J' : Type} {B' : LabelledDGA h J'} {u : I → J'} {v : J' → K}
    (m : A.Map B (pullCoordinates f)) (n : B.Map C (pullCoordinates g))
    (l : A.Map B' (pullCoordinates u)) (p : B'.Map C (pullCoordinates v))
    (e : ∀ i, g (f i) = v (u i)) (h : ∀ a, n.h (m.h a) = p.h (l.h a)) :
    m.post ≫ n.post = l.post ≫ p.post := by
  let q : A.Map C (pullCoordinates (v ∘ u)) := p.comp l
  exact (m.post_comp n q e h).trans (l.post_comp p q (fun _ => rfl) (fun _ => rfl)).symm

theorem mapCategory_square {F : LabelledDGA .bare J}
    (m : A.Map B (pullCoordinates f)) (n : E.Map F (pullCoordinates f))
    (l : A.Map E (.id _)) (p : B.Map F (.id _))
    (h : ∀ a, p.h (m.h a) = n.h (l.h a)) :
    m.post ≫ p.mapCategory = l.mapCategory ≫ n.post :=
  (m.post_evaluated.comp p.mapCategory_evaluated).ext
    (l.mapCategory_evaluated.comp n.post_evaluated)
    (fun _ => rfl) (CochainMap.eq_of_apply_eq h) (fun _ => rfl)

end Map

end EquivariantDGA

end

end OAI.CategoryTheory.GroupoidCoefficients
