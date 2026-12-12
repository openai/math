import OAI.CategoryTheory.DG.DerivedBimodule.PointedRetract
import OAI.CategoryTheory.DG.DerivedBimodule.Totalization
import OAI.CategoryTheory.HorizontalBar.RestrictionModels
import OAI.Geometry.ExoticSphere.HorizontalDescent.HandleAscent
import OAI.Geometry.ExoticSphere.HorizontalDescent.HorizontalComparison
import OAI.Geometry.ExoticSphere.HorizontalDescent.SlotBridges
import OAI.Geometry.ExoticSphere.JetCharts.TensorBases
import OAI.Geometry.ExoticSphere.RestorationSquare.AdjointNilpotence

/-!
The marked incidence and extension maps give the restoration crossing and the horizontal comparison.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace HorizontalDescent
open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex Incidence
open OAI.CategoryTheory.DG hiding HasSlots.Slot Seam
open BigradedTrace SlotAction TileDiagram OAI.CategoryTheory.HorizontalBar.BimoduleClass
open scoped OAI.CategoryTheory.HorizontalBar.Whiskering OAI.CategoryTheory.DG.Ho

open OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG.DerivedBimodule
open scoped OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass
open Morita.AlgebraMorphismClass (assoc comp_algebraMap ofMorphism_comp tensorPower_var)
attribute [local irreducible] Morita.QuasiFunctor.compose Morita.Bimodule.comp Morita.includeLeft
  Morita.includeRight Morita.tensorMapFamily Morita.includeFactor

namespace TileDiagram
variable {v : Set Seam} {A : VertexColor false v → Morita.DGAlgebra} {B : Band} {tile : ℕ → Tile}

open Manifold.TorusGluing in
lemma unsigned_turnAction (X : SplitDiagram (TermContext (VertexColor false v)) Morita.DGAlgebra)
    (t : TorusMatrix) (h : false = false → t = 1) :
    turnAction X t h = 𝟙 _ := by
  have := h rfl
  subst t
  exact turnAction_one _

lemma leg_entry (x : LabeledDiagram A) (χ : SlotTurns) (C : ActionLayout B tile)
    (h : ∀ n, (evaluation x χ).Admissible (tile n))
    (i : Seam) (g : i ∈ (tile 0).vertices)
    (s : Slot) (k : s ∈ B.slots) (n : B.endpoint s = i) (l : Incident i s) :
    slotInclusion x χ s k ≫ ((evaluation x χ).moduleAction C h).leg =
      x.leg i ((h 0).vertices_sub g) ⟨s, l⟩ ≫ inv (x.label _) ≫
      ho ((evaluation x χ).vertexInclusion (h 0) g) := by

  subst i
  rw [Evaluation.leg, slotInclusion, _root_.CategoryTheory.Category.assoc, ←ho_comp,
    (evaluation x χ).map_rowInclusion_at_endpoint (C.contractBand 1) (h 0) g (onBand k) (C.side 1 k 0 (by decide))]
  erw [unsigned_turnAction, _root_.CategoryTheory.Category.id_comp, ho_comp]
  rw [LabeledDiagram.leg, LabeledDiagram.run, _root_.CategoryTheory.Category.assoc,
      _root_.CategoryTheory.Category.assoc, IsIso.hom_inv_id_assoc]
  rfl

end TileDiagram

namespace HandleAscent

open Restoration.OmittedFactor SlotPartition RestorationSquare

open OAI.CategoryTheory.BigradedDG
open Decomposition Skein.EnhancedSewing AnnularWords Charge.Collar JetBounds AxisComparison
open OAI.CategoryTheory.DG.DerivedBimodule

variable {x : HeightSplitting} {P : SeamDecomposition x} {M : Models}
variable {R : PhasedCategories} {b : CylinderOps} {H : Morita.PerfectHulls}
  {pin : Morita.DegreeZeroClass (vacuumEnd M R) ()}
variable {F : CollarData H b pin P}
variable {r : SlotEstimate F.annular.algebra} {l : Morita.JetLocalizations}
variable {d : InvertFirstJet r} {g : VertexCharts F r l}
variable {k : GenericLocalization F} {s : PantsLocalizations g d}
  {w : CompatibleActions F.annular.turn d}
variable {t : FurtherLocalization k s w}
variable (p : ActionComparison t)

lemma leg (i : Incidence.Seam) (h : i.val < 6) (a : Decomposition.IncidentSlots i) :
    RestorationSquare.slotMap s i h a = d.estimate.holonomy.algebraClass ≫ₜ quasiFunctorClass
      (p.classic.leg i h a) := by
  erw [RestorationSquare.slotMap, p.join_classic i h, p.classic.legInclusion_join i h a]

abbrev lowerClass := ofBimodule (lowerBimodule p)

lemma leftH (i : HandleSeams) (j : Decomposition.IncidentSlots i) (k : j.val ∈ centralSlots) :
    slotInclusion p.classic .identity (D := centralBand.flip) j.val k ≫ (lowerClass p).left =
      p.classic.leg i (handleSeam_lt_six i) j ≫ includeLowerSource p i := by
  rw [lowerClass, left_ofBimodule]
  let pan := LabeledEvaluation.handleColors p.classic
  exact leg_entry p.classic .identity (lowerBimoduleLayout.left 0) (pan.admits lowerLayout · 0)
    i i.property j.val k
    ((lowerVertex_touches i.property j.val).mp j.property) j.property

lemma rightH (i : HandleSeams) (j : Decomposition.IncidentSlots i) (k : j.val ∈ crossSlots) :
    slotInclusion p.classic .identity (D := crossBand) j.val k ≫ (lowerClass p).right =
      p.classic.leg i (handleSeam_lt_six i) j ≫ includeLowerSource p i := by
  rw [lowerClass, right_ofBimodule]
  exact leg_entry p.classic .identity (lowerBimoduleLayout.right 0)
    ((LabeledEvaluation.handleColors p.classic).admits lowerLayout 0)
    i i.property j.val k
    ((lowerVertex_touches i.property j.val).mp j.property) j.property

variable [CategoryTheory.HorizontalBar.HasUniversalBars]

lemma rightA (i : OmittedSlots) (h : i.val ∈ centralSlots) :
    slotInclusion p.classic .mirror (D := centralBand) i.val h ≫ (centralClass p).right =
      p.classic.leg 3 (by decide) i := by
  let c := centralPartition.vertexMarking p.classic central_allowed
  rw [centralClass_right, VertexPartition.at_vertexClass, right_rename, right_ofBimodule]
  erw [←cancel_mono c.hom,
    _root_.CategoryTheory.Category.assoc (slotInclusion ..), _root_.CategoryTheory.Category.assoc (CategoryTheory.HorizontalBar.Bimodule.legR _)]
  change _ ≫ _ ≫ c.inv ≫ c.hom = _
  rw [Iso.inv_hom_id, _root_.CategoryTheory.Category.comp_id]
  exact leg_entry p.classic .mirror (centralPartition.bimoduleLayout.right 0)
    (centralPartition.admits (evaluation p.classic .mirror) central_allowed 0)
    3 rfl i.val h (centralPartition.right h) i.property

lemma inter (s) (k : s ∈ crossSlots) :
    d.estimate.holonomy.algebraClass ≫ₜ quasiFunctorClass (slotInclusion p.classic .identity
        (D := crossBand) s k) ≫ₜ
      quasiFunctorClass (CategoryTheory.HorizontalBar.evalOne (bandMap p .identity crossBand)) =
    d.estimate.slotMap.algebraClass ≫ₜ quasiFunctorClass (slotInclusion t.labeledDiagram .identity
        (D := crossBand.flip) s k) := by
  rw [←quasiFunctorClass_comp, low_slot, quasiFunctorClass_comp, ←p.c, ←assoc, ←ofMorphism_comp]
  rfl

variable [CategoryTheory.HorizontalBar.RealizationBaseChange] [HasCofModel Morita.DGAlgebra]

variable (f : CentralBridgeFamily p)

def mapToCentral :
    DerivedHom (Morita.tensorPower d.estimate.parameters OmittedSlots) (centralSource s) :=
  f.comparison.sourceMark.inv ≫ CategoryTheory.HorizontalBar.evalOne f.comparison.left ≫
    (centralClass p).right

def mapToLower :
    DerivedHom (Morita.tensorPower d.estimate.parameters OmittedSlots) (lowerBimodule p).vertex :=
  f.comparison.sourceMark.inv ≫ CategoryTheory.HorizontalBar.evalOne f.comparison.right ≫
    (lowerClass p).left

lemma spur_mapToCentral (i : OmittedSlots) :
    (Morita.includePowerFactor d.estimate.parameters i).algebraClass ≫ₜ quasiFunctorClass
      (mapToCentral p f) = RestorationSquare.slotMap s 3 (by decide) i := by
  have h := (centralSlots_iff _).mpr i.property
  rw [mapToCentral, ←_root_.CategoryTheory.Category.assoc, quasiFunctorClass_comp, ←assoc]
  erw [f.in_left i h]
  rw [assoc, ←quasiFunctorClass_comp, rightA, leg p]

lemma spur_mapToLower (i : OmittedSlots) (h : i.val ∈ centralSlots) :
    (Morita.includePowerFactor d.estimate.parameters i).algebraClass ≫ₜ quasiFunctorClass
      (mapToLower p f) =
      d.estimate.holonomy.algebraClass ≫ₜ quasiFunctorClass (slotInclusion p.classic .identity
          (D := centralBand.flip) i.val h) ≫ₜ
        quasiFunctorClass (lowerClass p).left := by
  rw [mapToLower, ←_root_.CategoryTheory.Category.assoc, quasiFunctorClass_comp, ←assoc]
  erw [f.in_right i h, assoc]
  rfl

abbrev includeUpper (t : FurtherLocalization k s w) (i : RemainingSeams) :=
  quasiFunctorClass (RestorationBars.upperVertexMap t.labeledDiagram i i.property)

variable {U : Morita.DGAlgebra}
    (u : Morita.AlgebraMorphismClass (lowerBimodule p).vertex U) (v : Morita.AlgebraMorphismClass
        (RestorationBars.upperBimodule t.labeledDiagram).vertex U)

structure CompatibleAtSlot (slot : Slot) (c : Morita.AlgebraMorphismClass d.estimate.parameters U) :
    Prop where
  lowerLeg (i : HandleSeams) (h : Incident i slot) :
    RestorationSquare.slotMap s i (handleSeam_lt_six i) ⟨slot, h⟩ ≫ₜ quasiFunctorClass (includeLowerSource p i) ≫ₜ u = c
  upperLeg (i : RemainingSeams) (h : Incident i slot) :
    targetSlotMap s i ⟨slot, h⟩ ≫ₜ includeUpper t i ≫ₜ v = c

  centralLeg (h : Incident 3 slot) :
    (Morita.includePowerFactor d.estimate.parameters (⟨slot, h⟩ : OmittedSlots)).algebraClass ≫ₜ quasiFunctorClass (mapToLower p f) ≫ₜ u = c

lemma to_centralSlot (s) (k : s ∈ centralSlots) : ∃ c, CompatibleAtSlot p f u v s c := by
  refine ⟨d.estimate.holonomy.algebraClass ≫ₜ quasiFunctorClass (slotInclusion p.classic .identity
        (D := centralBand.flip) s k) ≫ₜ
    quasiFunctorClass (lowerClass p).left ≫ₜ u, ?_⟩
  constructor
  · intro i h
    rw [leg p, assoc, ←assoc (quasiFunctorClass _), ←quasiFunctorClass_comp]
    erw [←leftH p i ⟨s, h⟩ k, quasiFunctorClass_comp, assoc (quasiFunctorClass _)]
  · rintro ⟨i, g⟩ h
    rcases (show Incident i s from h) with rfl | rfl
    · exact ((not_lt_of_gt (centralSlot_lo _ k)) g).elim
    · exact ((show hi s ≠ 3 from Fin.ne_of_gt g) ((centralSlot_iff s).mp k)).elim
  · intro h
    rw [←assoc, spur_mapToLower p f ⟨s, h⟩ k, assoc, assoc]

lemma to_upperSlot (slot) (k : slot ∈ upperSlots) : ∃ c, CompatibleAtSlot p f u v slot c := by
  refine ⟨targetSlotMap s (hi slot) ⟨slot, Or.inr rfl⟩ ≫ₜ
    includeUpper t ⟨hi slot, upperSlot_hi _ k⟩ ≫ₜ v, ?_⟩
  constructor
  · rintro ⟨i, h⟩ d
    obtain rfl : lo slot = i := (lowerVertex_touches h slot).mp d
    exact (not_lt_of_gt (upperSlot_lo _ k) h).elim

  · rintro ⟨i, g⟩ h
    rcases (show Incident i slot from h) with rfl | rfl
    · erw [←assoc, RestorationBars.upperSlot_comparison t slot k, assoc]
    · rfl
  · intro h
    have e : slotType slot = .central := (centralSlots_iff slot).mpr h
    have : SlotType.upper = .central := (show slotType slot = .upper from k).symm.trans e
    contradiction

def Balanced : Prop :=
  quasiFunctorClass (lowerClass p).right ≫ₜ u =
    quasiFunctorClass (CategoryTheory.HorizontalBar.evalOne (bandMap p .identity crossBand)) ≫ₜ
      quasiFunctorClass (ofBimodule (RestorationBars.upperBimodule t.labeledDiagram)).left ≫ₜ v

lemma to_crossSlot (slot) (k : slot ∈ crossSlots) (b : HandleAscent.Balanced p u v) :
    ∃ c, CompatibleAtSlot p f u v slot c := by
  refine ⟨d.estimate.holonomy.algebraClass ≫ₜ quasiFunctorClass (slotInclusion p.classic .identity
        (D := crossBand) slot k) ≫ₜ
    quasiFunctorClass (lowerClass p).right ≫ₜ u, ?_⟩
  constructor
  · intro i h
    rw [leg p, assoc, ←assoc (quasiFunctorClass _), ←quasiFunctorClass_comp]
    erw [←rightH p i ⟨slot, h⟩ k, quasiFunctorClass_comp, assoc (quasiFunctorClass _)]
  · rintro ⟨i, g⟩ h
    rcases (show Incident i slot from h) with rfl | rfl
    · exact (not_lt_of_gt (crossSlot_lo _ k) g).elim
    rw [b, ←assoc (quasiFunctorClass _) (quasiFunctorClass
          (CategoryTheory.HorizontalBar.evalOne _)), ←assoc d.estimate.holonomy.algebraClass]
    erw [inter p slot k]
    erw [←assoc, ←RestorationBars.crossSlot_comparison t slot k]
    simp only [assoc]

  · intro h
    have e : slotType slot = .central := (centralSlots_iff slot).mpr h
    have : SlotType.cross = .central := (show slotType slot = .cross from k).symm.trans e
    contradiction

lemma channels (b : HandleAscent.Balanced p u v) (s) :
    ∃ c, CompatibleAtSlot p f u v s c := by
  cases h : slotType s with
  | central => exact to_centralSlot p f u v s h
  | cross => exact to_crossSlot p f u v s h b
  | upper => exact to_upperSlot p f u v s h

omit [CategoryTheory.HorizontalBar.HasUniversalBars]
  [CategoryTheory.HorizontalBar.RealizationBaseChange] [HasCofModel Morita.DGAlgebra] in
lemma routes_eq {A B : Morita.DGAlgebra} (a : Morita.CommutativeAntidiagonal A)
    (b : Morita.CommutativeAntidiagonal B)
    {u v : Morita.AlgebraMorphismClass (Morita.tensorPower A OmittedSlots) B}
    (h : ∀ i, (Morita.includePowerFactor A i).algebraClass ≫ₜ u =
        (Morita.includePowerFactor A i).algebraClass ≫ₜ v) : u = v := by
  have e : u.algebraMap = v.algebraMap := by
    refine JetCharts.tensorProduct_hom_ext fun i => DFunLike.ext _ _ fun x => ?_
    change u.algebraMap ((Morita.includePowerFactor A i).algebraClass.algebraMap x) =
      v.algebraMap ((Morita.includePowerFactor A i).algebraClass.algebraMap x)
    rw [←comp_algebraMap, h, comp_algebraMap]
  exact EvenSource.path_of_eq_cohomology _ (a.tensorPower OmittedSlots).upper b.vanishesBelow
    (fun x => DFunLike.congr_fun e x)

lemma mapToCentral_eq_distinguished :
    quasiFunctorClass (mapToCentral p f) = distinguishedSeamMap s := by
  apply routes_eq d.estimate.mild (s.chart 3 (by decide)).mild
  intro i
  rw [spur_mapToCentral, distinguishedSeamMap, ←assoc, tensorPower_var, assoc]
  rfl

end HandleAscent
end HorizontalDescent

end

end OAI.Geometry.ExoticSphere

/-! ## The horizontal crossing -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace HorizontalDescent.HandleAscent
open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex Incidence
open OAI.CategoryTheory.DG hiding HasSlots.Slot
open BigradedTrace SlotAction TileDiagram OAI.CategoryTheory.HorizontalBar.BimoduleClass
open scoped OAI.CategoryTheory.HorizontalBar.Whiskering OAI.CategoryTheory.DG.Ho

open OAI.CategoryTheory.BigradedDG
open Decomposition Skein.EnhancedSewing AnnularWords Charge.Collar JetBounds AxisComparison
open OAI.CategoryTheory.DG.DerivedBimodule

variable {x : HeightSplitting} {P : SeamDecomposition x} {M : Models}
variable {R : PhasedCategories} {b : CylinderOps} {H : Morita.PerfectHulls}
  {pin : Morita.DegreeZeroClass (vacuumEnd M R) ()}
variable {F : CollarData H b pin P}
variable {r : SlotEstimate F.annular.algebra} {l : Morita.JetLocalizations}
variable {d : InvertFirstJet r} {g : VertexCharts F r l}
variable {k : GenericLocalization F} {s : PantsLocalizations g d}
  {w : CompatibleActions F.annular.turn d}
variable {t : FurtherLocalization k s w}
variable (p : ActionComparison t)

open SlotPartition Restoration.OmittedFactor RestorationSquare
open IncidenceBars (vertexRealization restoreTot localizedCorners omit_vertex full_vertex DerivedRealizationBaseChange PreservesAdNilpotenceOnRealization compatibleLegs)
open scoped OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass

attribute [local irreducible] CategoryTheory.HorizontalBar.Realization.functor
  Morita.QuasiFunctor.compose Morita.Bimodule.comp

variable [CategoryTheory.HorizontalBar.HasUniversalBars]
  [CategoryTheory.HorizontalBar.RealizationBaseChange] [HasCofModel Morita.DGAlgebra]
variable (aTower : CentralFactorization p) (deck : CentralBridgeFamily p)
  (porches : LowerFactorization p)

def restorationData (aTower : CentralFactorization p) (deck : CentralBridgeFamily p)
    (porches : LowerFactorization p) :
    RestorationData (centralSource s) (centralTarget s) (vertexRealization t.labeledDiagram false)
      (vertexRealization t.labeledDiagram true) where
  source := deck.comparison.source
  upperCorner := bandAlgebra p.classic .mirror centralBand
  lowerCorner := bandAlgebra p.classic .identity centralBand
  target := bandAlgebra t.labeledDiagram .identity centralBand
  upperLeg := deck.comparison.left
  lowerLeg := deck.comparison.right
  upperMap := bandMap p .mirror centralBand
  lowerMap := (south p).atBand centralBand
  bridgeObj := deck.comparison.compositeObj
  bridgeClass := deck.comparison.bimoduleClass
  comparison := deck.comparison.map
  comparisonSquare := deck.comparison.comparisonSquare

  crossSource := bandAlgebra p.classic .identity crossBand
  crossTarget := bandAlgebra t.labeledDiagram .identity crossBand
  crossMap := bandMap p .identity crossBand
  exteriorLeft := bandAlgebra t.labeledDiagram .identity emptyBand
  exteriorRight := bandAlgebra t.labeledDiagram .identity emptyBand

  centralMiddle := (handleFactorizations p 3 (by decide)).enhancedAlgebra
  centralClass := centralClass p
  centralTargetClass := RestorationBars.vertexClass t.labeledDiagram centralPartition
  centralExtension := aTower.extensionMap
  centralComparison := aTower.comparisonMap
  factors_central := aTower.factorsThroughExtension

  lowerSource := (lowerBimodule p).vertex
  lowerMiddle := porches.mid
  lowerTarget := (RestorationBars.lowerBimodule t.labeledDiagram).vertex
  lowerClass := lowerClass p
  lowerTargetClass := ofBimodule (RestorationBars.lowerBimodule t.labeledDiagram)
  lowerExtension := porches.extensionMap
  lowerComparison := porches.comparisonMap
  factors_lower := by
    rw [from_south]
    exact porches.factorsThroughExtension

  upperObj := (RestorationBars.upperBimodule t.labeledDiagram).vertex
  upperClass := ofBimodule (RestorationBars.upperBimodule t.labeledDiagram)
  partialClass := RestorationBars.partialClass t.labeledDiagram
  includeLower := RestorationBars.includeLower t.labeledDiagram
  includeUpper := RestorationBars.includeUpper t.labeledDiagram
  partialComposition := RestorationBars.partial_isComposite t.labeledDiagram

  fullClass := RestorationBars.fullClass t.labeledDiagram
  includeCentral := IncidenceBars.vertexMap t.labeledDiagram true ⟨3, trivial⟩
  restore := ho (restoreTot t.labeledDiagram)
  fullComposition := RestorationBars.full_isComposite t.labeledDiagram

variable {O : WestComplement P} {v : Slot → Sweep.TorusCollar M x.positiveBoundary}
    {N : OmissionDiagram F O v} (T : InterpretedAction k N)
variable (la : DerivedRealizationBaseChange) (bc : T.algebraAction.BC)
  (fl : PreservesAdNilpotenceOnRealization) (fr : Morita.FractionCalculus)

def markedRestoration :
    MarkedRestoration (handleFactorizations p) (bridges p) (localizedCorners T t la bc fl fr)
      (restorationData p aTower deck porches) where
  restore_eq := rfl
  markedTensorPower := deck.denotes_tensorPower
  markedLower := porches.denotes_comparison
  markedCentral := aTower.denotes_comparison
  markedBridge := deck.denotes_tensorBridge

  includeLowerSource i := quasiFunctorClass (includeLowerSource p i)
  includeLowerTarget i := quasiFunctorClass (includeLowerTarget t i)
  includeUpper i := includeUpper t i
  compatibleLower := compatibleFamilyH p
  compatibleUpper := RestorationBars.compatibleFamilyB t.labeledDiagram

  viaA := aTower.composite_eq
  viaH i := porches.composite_eq i

  compatibleH i := (omit_vertex T t la bc fl fr i _).trans (by
    rw [←RestorationBars.lower_vertexMap t.labeledDiagram i i.property, quasiFunctorClass_comp]
    rfl)
  compatibleB i := (omit_vertex T t la bc fl fr i _).trans (by
    rw [←RestorationBars.upper_vertexMap t.labeledDiagram i i.property, quasiFunctorClass_comp]
    rfl)
  compatibleA := full_vertex T t la bc fl fr 3

  bridgeMarking := deck.comparison.sourceMark
  centralLeg_eq := mapToCentral_eq_distinguished p deck

  channels u v b := by
    choose c h using channels p deck u v b
    exact ⟨c,
      fun i e => (h e.val).lowerLeg i e.property,
      fun i e => (h e.val).upperLeg i e.property,
      fun e => (h e.val).centralLeg e.property⟩

def restorationDiagram (T : InterpretedAction k N) (la : DerivedRealizationBaseChange)
    (bc : T.algebraAction.BC)
    (fl : PreservesAdNilpotenceOnRealization) (fr : Morita.FractionCalculus) :
    RestorationDiagram N (handleFactorizations p) (bridges p) :=
  (markedRestoration p (aggregateCentral p) (centralBridgeFamily p) (aggregateLower p) T la bc fl
      fr).restorationDiagram
    (RestorationData.has_fullComposition _).some

def horizontalComparison (la : DerivedRealizationBaseChange)
    (fl : PreservesAdNilpotenceOnRealization) (fr : Morita.FractionCalculus) :
    HorizontalComparison p where
  factorizations := handleFactorizations p
  markedSquares := markedSquares p
  bridges := bridges p
  compatibleLegs T bc := compatibleLegs T la bc fl
  restorationDiagram T bc := restorationDiagram p T la bc fl fr

end HorizontalDescent.HandleAscent

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace HorizontalDescent.HandleAscent
open _root_.CategoryTheory Category MonoidalCategory
open OAI.CategoryTheory.DG OAI.CategoryTheory.HorizontalBar.Realization RestorationSquare
open IncidenceBars (DerivedRealizationBaseChange PreservesAdNilpotenceOnRealization)
open scoped OAI.CategoryTheory.HorizontalBar.Whiskering OAI.CategoryTheory.DG.Ho

variable {A B : CategoryTheory.BigradedDG.Morita.DGAlgebra} {X Y : SimplicialAlgebra}

local notation "ice" => Functor.const CategoryTheory.HorizontalBar.SimplexOp

def realizeFromConstant (p : RealizationData) (g : (ice).obj A ⟶ X) :
    A ⟶ p.realize.obj X :=
  letI := p.ladder.base_iso
  inv (p.ladder.base.app A) ≫ p.realize.map g

def fromConstant (g : A ⟶ X.obj (CategoryTheory.HorizontalBar.simplex 0)) :
    (ice).obj A ⟶ X :=
  (ice).map g ≫ zeroMap X

lemma realizeFromConstant_canonicalData (g : A ⟶ X.obj (CategoryTheory.HorizontalBar.simplex 0)) :
    g ≫ CategoryTheory.HorizontalBar.Realization.includeZero X = realizeFromConstant data
      (fromConstant g) := by
  rw [CategoryTheory.HorizontalBar.Realization.includeZero, ← assoc, constantIn_map, assoc,
      ← functor.map_comp]
  rfl

lemma realizationBaseChange (la : DerivedRealizationBaseChange)
    (fl : PreservesAdNilpotenceOnRealization) :
    CategoryTheory.HorizontalBar.RealizationBaseChange where
  baseChange_of_degreewise s g i t h := by
    rw [realizeFromConstant_canonicalData, realizeFromConstant_canonicalData]
    change CategoryTheory.HorizontalBar.IsBaseChange s (realizeFromConstant data (fromConstant g))
      (realizeFromConstant data (fromConstant i)) (data.realize.map t)
    rw [data_eq]
    exact la s (fromConstant g) (fromConstant i) t (fun n => (h n).comm) (fun n => (h n).bc)
  preservesAdNilpotence g h := by
    rw [realizeFromConstant_canonicalData]
    change CategoryTheory.HorizontalBar.PreservesAdNilpotence
      (ho (realizeFromConstant data (fromConstant g)))
    rw [data_eq]
    intro x hx
    exact fl (fromConstant g) x hx.1 (fun n => h n x hx)
  inLeft_preservesAdNilpotence A B := by rw [CategoryTheory.HorizontalBar.PreservesAdNilpotence,CategoryTheory.HorizontalBar.ho_inLeft,CategoryTheory.HorizontalBar.inLeft_algebraClass]; exact preservesAdNilpotence_first A B
  inRight_preservesAdNilpotence A B := by rw [CategoryTheory.HorizontalBar.PreservesAdNilpotence,CategoryTheory.HorizontalBar.ho_inRight,CategoryTheory.HorizontalBar.inRight_algebraClass]; exact preservesAdNilpotence_last A B

end HorizontalDescent.HandleAscent

end

end OAI.Geometry.ExoticSphere

namespace OAI

noncomputable section

open OAI.CategoryTheory.DG

lemma Geometry.ExoticSphere.HorizontalDescent.derivedRealizationBaseChange :
    Geometry.ExoticSphere.HorizontalDescent.IncidenceBars.DerivedRealizationBaseChange :=
  @DerivedBimodule.baseChange_LAlg

lemma Geometry.ExoticSphere.HorizontalDescent.preservesAdNilpotenceOnRealization :
    Geometry.ExoticSphere.HorizontalDescent.IncidenceBars.PreservesAdNilpotenceOnRealization :=
  @Geometry.ExoticSphere.RestorationSquare.adNilpotentDiagonal_tot

local instance : CategoryTheory.HorizontalBar.RealizationBaseChange := Geometry.ExoticSphere.HorizontalDescent.HandleAscent.realizationBaseChange Geometry.ExoticSphere.HorizontalDescent.derivedRealizationBaseChange Geometry.ExoticSphere.HorizontalDescent.preservesAdNilpotenceOnRealization

attribute [local instance] CategoryTheory.HorizontalBar.hasUniversalBars

open OAI.Algebra.BigradedComplex
open OAI.Geometry.ExoticSphere.BigradedTrace

open OAI.CategoryTheory.BigradedDG
open OAI.Geometry.ExoticSphere.Decomposition OAI.Geometry.Skein.EnhancedSewing
  OAI.Geometry.ExoticSphere.AnnularWords OAI.Geometry.ExoticSphere.Charge.Collar
  OAI.Geometry.ExoticSphere.JetBounds OAI.Geometry.ExoticSphere.AxisComparison
open OAI.CategoryTheory.DG.DerivedBimodule

variable {x : HeightSplitting} {P : SeamDecomposition x} {M : Models}
variable {R : PhasedCategories} {b : CylinderOps} {H : Morita.PerfectHulls}
  {pin : Morita.DegreeZeroClass (vacuumEnd M R) ()}
variable {F : CollarData H b pin P}
variable {r : SlotEstimate F.annular.algebra} {l : Morita.JetLocalizations}
variable {d : InvertFirstJet r} {g : VertexCharts F r l}
variable {k : GenericLocalization F} {s : PantsLocalizations g d}
  {w : CompatibleActions F.annular.turn d}
variable {t : FurtherLocalization k s w}

def Geometry.ExoticSphere.HorizontalDescent.horizontalComparison (pair : ActionComparison t)
    (fr : Morita.FractionCalculus) :
    Geometry.ExoticSphere.HorizontalDescent.HorizontalComparison pair :=
  Geometry.ExoticSphere.HorizontalDescent.HandleAscent.horizontalComparison pair
    Geometry.ExoticSphere.HorizontalDescent.derivedRealizationBaseChange
    Geometry.ExoticSphere.HorizontalDescent.preservesAdNilpotenceOnRealization fr

end

end OAI
