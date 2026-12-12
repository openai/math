import OAI.CategoryTheory.DG.DiagonalDiagram
import OAI.CategoryTheory.DG.LabelReflection

/-!
The double opposite equivalence turns a comparison from an opposite category into one to an opposite
category.
-/

/-! ## Rotating a comparison with an opposite -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory
open Functor.OplaxMonoidal
open _root_.OAI.CategoryTheory.DG.DGCat

attribute [local instance] DGCat.relativeDK

namespace DGCat

variable {A A' B B' : DG.DGCat}

/-- Rotate a comparison from the opposite. -/
def rotate (f : opp.obj A ⟶ B) : A ⟶ opp.obj B :=
  opInvolution.step A ≫ opp.map f

lemma rotate_dk {f : opp.obj A ⟶ B} (h : DKEquivalence f) : DKEquivalence (rotate f) :=
  WeakEq.comp (WeakEq.iso (opInvolution.step A)) h.opp

instance (f : opp.obj A ⟶ B) [IsIso f] : IsIso (rotate f) := by
  unfold rotate
  infer_instance

lemma rotate_sq {a : A ⟶ A'} {b : B ⟶ B'}
    {f : opp.obj A ⟶ B} {g : opp.obj A' ⟶ B'} (sq : opp.map a ≫ g = f ≫ b) :
    a ≫ rotate g = rotate f ≫ opp.map b := by
  unfold rotate
  erw [assoc, opInvolution.natural_assoc, ← opp.map_comp, sq, opp.map_comp]

private lemma opInvolution_split (rt : MonoidalInvolution DG.DGCat) {A B D : DG.DGCat}
    (f : D ⟶ A ⊗ B) :
    rt.step D ≫ rt.R.map (rt.R.map f ≫ δ rt.R _ _) ≫ δ rt.R _ _ =
      f ≫ (rt.step A ⊗ₘ rt.step B) := by
  erw [rt.R.map_comp, assoc, ← rt.natural_assoc, rt.tensor]

private lemma opInvolutionUnit (rt : MonoidalInvolution DG.DGCat) {A : DG.DGCat}
    (f : A ⟶ 𝟙_ DG.DGCat) :
    rt.step A ≫ rt.R.map (rt.R.map f ≫ η rt.R) ≫ η rt.R = f := by
  erw [rt.R.map_comp, assoc, ← rt.natural_assoc, rt.unital, comp_id]

end DGCat

variable {V W : Type} {j : V → W} {loose : Bool}
  {A : AlgebraDiagram V DG.DGCat} {B : AlgebraDiagram W DG.DGCat}
  {X : ModuleDiagram A loose} {Y : ModuleDiagram B loose}

def AlgebraDiagram.opOp (A : AlgebraDiagram V DG.DGCat) : A.Hom A.op.op where
  app x := opInvolution.step (A.obj x)
  maps := {
    nat f := opInvolution.natural (A.map f)
    split p := opInvolution_split opInvolution (A.split p)
    unit v := opInvolutionUnit opInvolution (A.unit v)
  }

def ModuleDiagram.opOp (X : ModuleDiagram A loose) : ModuleDiagram.Map A.opOp X X.op.op where
  app x := opInvolution.step (X.obj x)
  maps := {
    nat f := opInvolution.natural (X.map f)
    split p := opInvolution_split opInvolution (X.split p)
  }

def AlgebraDiagram.Map.rotate (a : AlgebraDiagram.Map j A.op B) : AlgebraDiagram.Map j A B.op :=
  A.opOp.comp a.op

def ModuleDiagram.Map.rotate {a : AlgebraDiagram.Map j A.op B} (f : ModuleDiagram.Map a X.op Y) :
    ModuleDiagram.Map a.rotate X Y.op :=
  X.opOp.comp f.op

end

end OAI.CategoryTheory.DG
