import OAI.Geometry.ExoticSphere.SlotAction.ChargeCompatibility
import OAI.Geometry.ExoticSphere.SlotAction.VertexIdentification
import OAI.Geometry.Skein.Collar.AtlasAction
import OAI.Geometry.Skein.Collar.LocalizedEvaluation

/-!
Localizing the two sewing comparisons preserves the distinguished vacuum classes.
-/

/-! Packaging of the localized sewing. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
set_option maxHeartbeats 50000

namespace Charge.Sewing

open SlotAction SlotAction.GluingSquare OAI.CategoryTheory.DG _root_.CategoryTheory Category Limits
open SlotActions Skein.EnhancedSewing Decomposition Collar CollarSlots Sweep BigradedTrace

variable {r : HeightSplitting} {P : SeamDecomposition r} {O : WestComplement P}
variable {H : CategoryTheory.BigradedDG.Morita.PerfectHulls} {D : CylinderOps}
section
variable {R : PhasedCategories} {pin : CategoryTheory.BigradedDG.Morita.DegreeZeroClass
    (AnnularWords.vacuumEnd AnnularWords.models R) ()}

structure LocalizedSewing {X : SplitDiagram (TermContext Color) DGCat} {F : CollarData H D pin P}
    (st : GenericLocalization F) (k : GeometricRealization X R .lifted (chamber O))
    {W : SlotGeometry O} (q : LocalizedAmbient F W) where
  sewingDiagram : LocalizedAlgebraComparison st q
  action : q.TensorGenerators
  regular (b) : (sewingDiagram.sideSystem action b).Regular
  row_compatible (b) (x : SlotAtlas.VertexWires b P) :
    ((q.localization b).perfectCategory H).Isomorphic
      (((q.localization b).toPerfect H).obj (W.zeroWidthWire b D x))
      (action.tuple b (fun i => ((F.v i).vertex.toPerfect H).obj (x i)))
  vacuum_block (t : TorusLines F.annular) (vertexBlockHyp : ∀ i, (F.v i).BlockLaws t) :
    CompatibleLocalization (sewingDiagram.matchedSystems action) (sewingDiagram.interpretedAction action) k t

variable {F : CollarData H D pin P} {st : GenericLocalization F}
variable {X : SplitDiagram (TermContext Color) DGCat} {k : GeometricRealization X R .lifted
    (chamber O)}
variable {W : SlotGeometry O} {q : LocalizedAmbient F W}

abbrev LocalizedSewing.omissionDiagram (t : LocalizedSewing st k q) :=
  t.sewingDiagram.matchedSystems t.action

abbrev LocalizedSewing.baseChange (t : LocalizedSewing st k q) :=
  t.sewingDiagram.interpretedAction t.action

end

variable {S : Skein.SpatialAlgebra.PhasePair} {R : S.Reflection}
variable {pin : CategoryTheory.BigradedDG.Morita.DegreeZeroClass
    (AnnularWords.vacuumEnd AnnularWords.models R.diskAction) ()}
variable {m : PlacementData AnnularWords.models P}
  {j : ForgetPhase R.diskAction AnnularWords.models P}

variable (M : Skein.Collar.EquivariantModel R) (W : SlotGeometry O)
variable (rho : SweepCompatibility D pin) (g : PhasedTangles.GeneratedByRetracts R.diskAction D
    W.toSlotAtlas)

variable (s : PhasedActions H D pin m j)
variable {sp : VacuumCharge (signedColor (M.restrictedDiagram W.toSlotAtlas .lifted)) bandContext}
variable (p : DiagramLocalization (M.restrictedDiagram W.toSlotAtlas .lifted) sp.denominators)
variable (lamp : LocalizedAction (M.realization W.toSlotAtlas .lifted) sp p.localizeVertices s.lit)
variable (localization : CategoryTheory.BigradedDG.Morita.FractionCalculus)

open Skein.Collar.EquivariantModel

include lamp in
lemma vacuum_compatible :
    (markedClass R pin).mapMarked ((M.realization W.toSlotAtlas .lifted).k .band) = sp.cell := by
  have e : markedClass R pin =
      BasedEnd₀.mk (A := s.lit.raw.slots.dgCategory) _ s.lit.raw.t :=
    (BasedEnd₀.ext_mk ..).mpr (CategoryTheory.BigradedDG.Morita.DegreeZeroEnd.unique s.mark_agrees.symm)
  rw [e]
  exact lamp.cell

variable [HasOreLocalization] [HasCofFactorization DGCat] [HasColimitsOfSize.{0, 0} DGCat]
  [CofCategory DGCat] [LeftProper DGCat] [HasDGLocalization] [BarBaseChange]
  [HasSegalReplacements] [BarGluing.HasBarGluing] [DerivedBimodule.HasCofModel
      CategoryTheory.BigradedDG.Morita.DGAlgebra]
variable (raw : ∀ b, GluingSquare.BeckChevalley (M.restrictedDiagram W.toSlotAtlas .lifted) b)

def ofGridBaseChange :
    LocalizedSewing (lamp.comparisonSystem s p localization) (M.realization W.toSlotAtlas .lifted)
      (W.localizedAmbient rho s.geometricLocalization) := by
  have cell := vacuum_compatible M W s p lamp
  let flow (b) :=
    (EvaluationSpan.nonempty M W b rho g p lamp.power localization lamp.power.turnInvariant
        cell).some
  let label := localLabel s.geometricLocalization flow
  let bill := lamp.compatibleIdentification s p localization
  let d := lamp.compatibleTensors s (fun b => (flow b).hinge s.geometricLocalization)
  have reg := M.realizesAtlas W
  exact {
    sewingDiagram := label.localizedAlgebraComparison reg bill
    action := d.tensorGenerators
    regular := d.regular _
    row_compatible := d.thinObject_eq_tuple
    vacuum_block := LocalizedAction.compatibleLocalization s p lamp localization label reg bill d
      (fun b => M.exact_localizedSquare W b rho p lamp.power localization lamp.power.turnInvariant cell (raw b)) }

end Charge.Sewing

end

end OAI.Geometry.ExoticSphere
