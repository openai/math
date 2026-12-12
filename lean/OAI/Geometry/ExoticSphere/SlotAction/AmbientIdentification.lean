import OAI.Geometry.ExoticSphere.SlotAction.AmbientComparison
import OAI.Geometry.ExoticSphere.SlotAction.DiagramLocalization
import OAI.Geometry.ExoticSphere.SlotAction.VacuumPlacements

/-!
Vacuum identifications on the ambient pieces assemble the localized algebra comparison.
-/

/-! ## `LocalizedAlgebraComparison` construction for an `SlotGeometry` -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace SlotAction

open OAI.CategoryTheory.DG hiding HasSlots.Slot live
open _root_.OAI.Geometry.ExoticSphere.SlotAction.Incidence _root_.CategoryTheory BigradedTrace Charge.Collar GluingSquare
open Skein.EnhancedSewing Sweep Decomposition

variable {r : HeightSplitting} {P : SeamDecomposition r} {O : WestComplement P}
  {R : PhasedCategories} {D : CylinderOps} {H : CategoryTheory.BigradedDG.Morita.PerfectHulls}
  {pin : CategoryTheory.BigradedDG.Morita.DegreeZeroClass
      (AnnularWords.vacuumEnd AnnularWords.models R) ()}
  {X : SplitDiagram (TermContext Color) DGCat}
  (k : GeometricRealization X R .lifted (CollarSlots.chamber O))

namespace GeometricRealization

variable (F : CollarData H D pin P)

def compareOrdinary : ∀ c, DerivedHom (rawTargets F c)
    ((GluingSquare.signedColor X.contextPoints.endAlgebra).obj ctx⟦c⟧)
  | .band => k.label .band
  | .vertex i _ => k.label (.vertex i)

instance (c) : IsIso (k.compareOrdinary F c) := by
  cases c with
  | band => exact show IsIso (k.label .band) from inferInstance
  | vertex i => exact show IsIso (k.label (.vertex i)) from inferInstance

abbrev ambientMap (b) :
    DerivedHom (ambientAlgebras O R b) (X.contextPoints.endAlgebra.obj (Ambient b).ctx) :=
  k.label (.ambient b)

instance (b) : IsIso (k.ambientMap b) := show IsIso (k.label _) from inferInstance

def algebraAction (h : X.Segal) : AlgebraAction (rawTargets F) (ambientAlgebras O R) where
  X := X.contextPoints.endAlgebra
  segal := X.contextPoints.segal_endAlgebra h
  label c := inv (k.compareOrdinary F c)
  iso _ := IsIso.inv_isIso
  endomorphismIso b := inv (k.ambientMap b)
  ambientIso _ := IsIso.inv_isIso

end GeometricRealization

structure RealizesPlacements (W : SlotGeometry O) : Prop where
  segal : X.Segal
  joint (b s) : k.RepresentsAction .band (.ambient b) (total_bandInclusion b s) (W.site b s)
  pier (b) (i : SlotAction.live b) :
    k.RepresentsAction (.vertex i) (.ambient b) (total_vertexInclusion b i) (W.toSlotAtlas.vertexEmb b i i.prop)
  restore : k.RepresentsAction (.ambient false) (.ambient true) total_restore O.inclusion

variable {W : SlotGeometry O} {F : CollarData H D pin P} {S : GluingSquare.Denominators X}
  (p : DiagramLocalization X S)

structure VertexIdentification (F : CollarData H D pin P) where
  label (c) : DerivedHom ((signedColor p.V.contextPoints.endAlgebra).obj ctx⟦c⟧) (genericTargets F c)
  iso (c) : IsIso (label c)

def VertexIdentification.vertexAlgebras {p : DiagramLocalization X S}
    (t : VertexIdentification p F) :
    LabeledDiagram (genericTargets F) where
  diagram := signedColor p.V.contextPoints.endAlgebra
  segal := (p.V.contextPoints.segal_endAlgebra p.segal).pull _
  label := t.label
  iso := t.iso

def VertexIdentification.localizationMap {p : DiagramLocalization X S}
    (t : VertexIdentification p F) (c) :
    DerivedHom (rawTargets F c) (genericTargets F c) :=
  inv (inv (k.compareOrdinary F c)) ≫ ho (p.localizeVertexVacuum.app ctx⟦c⟧) ≫ t.label c

structure CompatibleIdentification (st : GenericLocalization
      F) extends VertexIdentification p F where
  anchor : toVertexIdentification.vertexAlgebras = st.generic
  slotOperation : DerivedBimodule.Represents (toVertexIdentification.localizationMap k .band) (F.annular.slot.endMap emptyTangle)
  placement (i) : DerivedBimodule.Represents (toVertexIdentification.localizationMap k (vertex i)) ((F.v i).vertex.endMap emptyTangle)

structure AmbientIdentification (q : LocalizedAmbient F W) where
  ambientMap (b) : DerivedHom (q.field b) (p.V.contextPoints.endAlgebra.obj (Ambient b).ctx)
  iso (b) : IsIso (ambientMap b)
  rinse (b) : DerivedBimodule.quasiFunctorClass (k.ambientMap b ≫ ho (p.localizeVacuum.app (Ambient b).ctx)) =
    CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.comp (q.localizeAmbient b).algebraClass (DerivedBimodule.quasiFunctorClass (ambientMap b))

attribute [instance] AmbientIdentification.iso

namespace AmbientIdentification

variable {q : LocalizedAmbient F W} {p k}

variable (book : AmbientIdentification k p q)

def algebraAction (t : VertexIdentification p F) : AlgebraAction (genericTargets F) q.field where
  X := p.V.contextPoints.endAlgebra
  segal := p.V.contextPoints.segal_endAlgebra p.segal
  label := t.label
  iso := t.iso
  endomorphismIso b := inv (book.ambientMap b)
  ambientIso _ := IsIso.inv_isIso

variable (reg : RealizesPlacements k W) {st : GenericLocalization F}
  (t : CompatibleIdentification k p st)

private abbrev localizationMap :
    DerivedHom (k.algebraAction F reg.segal).X (book.algebraAction t.toVertexIdentification).X :=
  ho p.localizeVacuum

lemma dim (c) :
    (k.algebraAction F reg.segal).dim (book.algebraAction t.toVertexIdentification)
      (book.localizationMap reg t) c =
      t.localizationMap k c := by
  change (inv (inv (k.compareOrdinary _ _))) ≫
    SplitDiagram.derivedEval (atom c).ctx (ho p.localizeVacuum) ≫ t.label c = _
  rw [SplitDiagram.derivedEval_ho]
  erw [p.localizeVacuum_signedColor ctx⟦c⟧]
  rfl

lemma representsLocalization (b) :
    DerivedBimodule.Represents
      ((k.algebraAction F reg.segal).ambientMap (book.algebraAction t.toVertexIdentification)
          (book.localizationMap reg t) b)
      (q.localizeAmbient b) := by
  change _ = DerivedBimodule.quasiFunctorClass (inv (inv (k.ambientMap b)) ≫
    SplitDiagram.derivedEval (Ambient b).ctx (ho p.localizeVacuum) ≫ inv (book.ambientMap b))
  rw [SplitDiagram.derivedEval_ho, IsIso.inv_inv, ← Category.assoc,
      DerivedBimodule.quasiFunctorClass_comp, book.rinse,
      CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.assoc,
      ← DerivedBimodule.quasiFunctorClass_comp, IsIso.hom_inv_id, DerivedBimodule.quasiFunctorClass_id, CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.comp_id]

def localizedAlgebraComparison : LocalizedAlgebraComparison st q where
  unlocalized := k.algebraAction F reg.segal
  localized := book.algebraAction t.toVertexIdentification
  anchor := t.anchor
  localizationMap := book.localizationMap reg t
  joint b s := by
    change DerivedBimodule.Represents (inv (inv (k.compareOrdinary F .band)) ≫
        ho (runBandInclusion X.contextPoints.endAlgebra b s) ≫
      inv (k.ambientMap b)) _
    rw [IsIso.inv_inv]
    exact (reg.joint b s).denote X.contextPoints
  pier b i := by
    change DerivedBimodule.Represents (inv (inv (k.compareOrdinary F (vertex i))) ≫
        ho (runVertexInclusion X.contextPoints.endAlgebra b i) ≫
      inv (k.ambientMap b)) _
    rw [IsIso.inv_inv]
    exact (reg.pier b i).denote X.contextPoints
  inc := by
    change DerivedBimodule.Represents (inv (inv (k.ambientMap false)) ≫
        ho (runRestore X.contextPoints.endAlgebra) ≫
      inv (k.ambientMap true)) _
    rw [IsIso.inv_inv]
    exact reg.restore.denote X.contextPoints
  slotOperation := by rw [book.dim reg t]; exact t.slotOperation
  placement i := by rw [book.dim reg t]; exact t.placement _
  ambient := book.representsLocalization reg t

end AmbientIdentification
end SlotAction

end

end OAI.Geometry.ExoticSphere
