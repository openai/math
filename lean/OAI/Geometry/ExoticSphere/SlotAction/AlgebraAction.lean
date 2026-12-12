import OAI.CategoryTheory.DG.DerivedBimodule.BaseChange
import OAI.CategoryTheory.DG.DerivedSplitExtension
import OAI.Geometry.ExoticSphere.BigradedTrace.GenericLocalization
import OAI.Geometry.ExoticSphere.Charge.SewingData
import OAI.Geometry.ExoticSphere.SlotAction.PlacementSquare

/-!
Slot and vertex algebra maps commute with restoration of the omitted pieces.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false

namespace SlotAction

open _root_.CategoryTheory
open OAI.CategoryTheory.DG hiding Slot live
open OAI.Geometry.ExoticSphere.Incidence
open _root_.OAI.Geometry.ExoticSphere.SlotAction.Incidence
open BigradedTrace

structure AlgebraAction (A : SignedColor → CategoryTheory.BigradedDG.Morita.DGAlgebra)
    (B : Bool → CategoryTheory.BigradedDG.Morita.DGAlgebra) where
  X : SplitDiagram (TermContext Color) CategoryTheory.BigradedDG.Morita.DGAlgebra
  segal : X.Segal
  label (c : SignedColor) : DerivedHom ((GluingSquare.signedColor X).obj ctx⟦c⟧) (A c)
  iso (c) : IsIso (label c)
  endomorphismIso (b : Bool) : DerivedHom (X.obj (GluingSquare.Ambient b).ctx) (B b)
  ambientIso (b) : IsIso (endomorphismIso b)

attribute [instance] AlgebraAction.iso AlgebraAction.ambientIso

namespace AlgebraAction

variable {A : SignedColor → CategoryTheory.BigradedDG.Morita.DGAlgebra}
  {B : Bool → CategoryTheory.BigradedDG.Morita.DGAlgebra} (S : AlgebraAction A B)

def vertexAlgebras : LabeledDiagram A where
  diagram := GluingSquare.signedColor S.X
  segal := S.segal.pull _
  label := S.label
  iso := S.iso

set_option backward.isDefEq.respectTransparency false

def slot (b) (s : Slot) : DerivedHom (A .band) (B b) :=
  inv (S.label .band) ≫ ho (GluingSquare.runBandInclusion S.X b s) ≫ S.endomorphismIso b

def vertexMap (b) (i : SlotAction.live b) : DerivedHom (A (vertex i)) (B b) :=
  inv (S.label (vertex i)) ≫ ho (GluingSquare.runVertexInclusion S.X b i) ≫ S.endomorphismIso b

def restore : DerivedHom (B false) (B true) :=
  inv (S.endomorphismIso false) ≫ ho (GluingSquare.runRestore S.X) ≫ S.endomorphismIso true

def BC : Prop := ∀ b, DerivedBimodule.TwoSidedBaseChange (GluingSquare.square S.X b)

end AlgebraAction

open Decomposition Skein.EnhancedSewing Charge.Collar

variable {r : HeightSplitting} {P : SeamDecomposition r} {m : AnnularWords.Models}
  {R : PhasedCategories} {k : CylinderOps} {H : CategoryTheory.BigradedDG.Morita.PerfectHulls}
    {pin : CategoryTheory.BigradedDG.Morita.DegreeZeroClass (AnnularWords.vacuumEnd m R) ()}
  {F : CollarData H k pin P}
  {O : WestComplement P} {w : Slot → Sweep.TorusCollar m r.positiveBoundary}

namespace InterpretedAction

variable (S : OmissionDiagram F O w)

def targets : Bool → CategoryTheory.BigradedDG.Morita.DGAlgebra
  | true => S.full.algebra
  | false => S.omitted.algebra

def slot (s : Slot) :
    (b : Bool) → CategoryTheory.BigradedDG.Morita.AlgebraMorphism F.annular.algebra (targets S b)
  | true => S.full.slot s
  | false => S.omitted.slot s

def view :
    (b : Bool) → (i : SlotAction.live b) → CategoryTheory.BigradedDG.Morita.AlgebraMorphism
      (F.v i).algebra (targets S b)
  | true, i => S.full.v _ i.prop
  | false, i => S.omitted.v _ i.prop

end InterpretedAction

set_option backward.isDefEq.respectTransparency false in
structure InterpretedAction (st : GenericLocalization F) (S : OmissionDiagram F O w) where
  algebraAction : AlgebraAction (genericTargets F) (InterpretedAction.targets S)
  anchor : algebraAction.vertexAlgebras = st.generic
  slots (b s) : DerivedBimodule.Represents (algebraAction.slot b s) (InterpretedAction.slot S s b)
  vertices (b i) : DerivedBimodule.Represents (algebraAction.vertexMap b i) (InterpretedAction.view S b i)
  restoration : DerivedBimodule.Represents algebraAction.restore S.restore

end SlotAction

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace SlotAction.AlgebraAction

open OAI.CategoryTheory.DG hiding Slot live
open OAI.Geometry.ExoticSphere.Incidence
open _root_.OAI.Geometry.ExoticSphere.SlotAction.Incidence _root_.CategoryTheory Category BigradedTrace GluingSquare

variable {A A' : SignedColor → CategoryTheory.BigradedDG.Morita.DGAlgebra}
  {B B' : Bool → CategoryTheory.BigradedDG.Morita.DGAlgebra}
variable (S : AlgebraAction A B)

theorem low (b) (s : Slot) :
    S.slot b s =
      S.vertexAlgebras.leg (lo s) trivial (Decomposition.low s).2 ≫ S.vertexMap b (lower b s) := by
  rw [slot, GluingSquare.bandInclusion_low, vertexMap, LabeledDiagram.leg, LabeledDiagram.run]
  dsimp only [vertexAlgebras]
  simp only [ho_comp, assoc, IsIso.hom_inv_id_assoc]

theorem high (b) (s : Slot) (h) :
    S.slot b s =
      (S.vertexAlgebras.turn (Decomposition.flipSlot s) ≫ S.vertexAlgebras.leg (hi s) trivial
          (Decomposition.high s).2) ≫
        S.vertexMap b (upper b s h) := by
  rw [slot, GluingSquare.bandInclusion_high _ _ _ h, vertexMap, LabeledDiagram.leg,
      LabeledDiagram.turn, LabeledDiagram.run, LabeledDiagram.run]
  dsimp only [vertexAlgebras]
  simp only [ho_comp, assoc, IsIso.hom_inv_id_assoc]

theorem slot_restore (s : Slot) :
    S.slot false s ≫ S.restore = S.slot true s := by
  simp only [slot, AlgebraAction.restore, assoc, IsIso.hom_inv_id_assoc]
  rw [← runBandInclusion_restore, ho_comp, assoc]

theorem vertexMap_restore (i : SlotAction.live false) :
    S.vertexMap false i ≫ S.restore = S.vertexMap true ⟨i, trivial⟩ := by
  simp only [vertexMap, AlgebraAction.restore, assoc, IsIso.hom_inv_id_assoc]
  rw [← runVertexInclusion_restore, ho_comp, assoc]

variable (T : AlgebraAction A' B') (f : DerivedHom S.X T.X)

def dim (c) : DerivedHom (A c) (A' c) :=
  inv (S.label c) ≫ SplitDiagram.derivedEval (atom c).ctx f ≫ T.label c

def ambientMap (b) : DerivedHom (B b) (B' b) :=
  inv (S.endomorphismIso b) ≫ SplitDiagram.derivedEval (Ambient b).ctx f ≫ T.endomorphismIso b

private lemma interchange {x y : ContextPresentation Color} {g : x.toInputs ⟶ y.toInputs}
    (h : Inputs.Total g) {a b c d : Ho CategoryTheory.BigradedDG.Morita.DGAlgebra}
    (i : Ho.of (S.X.obj x.ctx) ⟶ a) (j : Ho.of (S.X.obj y.ctx) ⟶ b)
    (k : Ho.of (T.X.obj x.ctx) ⟶ c) (l : Ho.of (T.X.obj y.ctx) ⟶ d)
    [IsIso i] [IsIso j] [IsIso k] :
    (inv i ≫ SplitDiagram.derivedEval x.ctx f ≫ k) ≫ (inv k ≫ ho (T.X.totalMap x y h) ≫ l) =
      (inv i ≫ ho (S.X.totalMap x y h) ≫ j) ≫ (inv j ≫ SplitDiagram.derivedEval y.ctx f ≫ l) := by
  simp only [assoc, IsIso.hom_inv_id_assoc, SplitDiagram.totalMap,
      SplitDiagram.derivedEval_natural_assoc]

theorem dim_slot (b s) :
    S.dim T f .band ≫ T.slot b s = S.slot b s ≫ S.ambientMap T f b := by
  exact interchange S T f (total_bandInclusion b s) (S.label .band) (S.endomorphismIso b) _ _

theorem dim_vertexMap (b) (i : SlotAction.live b) :
    S.dim T f (vertex i) ≫ T.vertexMap b i = S.vertexMap b i ≫ S.ambientMap T f b := by
  exact interchange S T f (total_vertexInclusion b i) (S.label _) (S.endomorphismIso b) _ _

theorem ambientMap_restore :
    S.ambientMap T f false ≫ T.restore = S.restore ≫ S.ambientMap T f true := by
  exact interchange S T f total_restore (S.endomorphismIso _) (S.endomorphismIso _) _ _

end SlotAction.AlgebraAction

end

end OAI.Geometry.ExoticSphere
