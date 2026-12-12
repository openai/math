import OAI.Geometry.ExoticSphere.SlotActions.LayeredPictures
import OAI.Geometry.ExoticSphere.SlotActions.TranslationWeights

/-!
The matrix identities for axial objects pass to the perfect hull and through localization.
-/

/-! ## Axis calculation -/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace SlotActions

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  OAI.CategoryTheory.BigradedDG.Morita.BundledCategory
open Decomposition Charge.Collar Incidence Manifold.TorusGluing
open OAI.CategoryTheory.Graded.ScalarExtension

set_option genInjectivity false
attribute [local irreducible] Morita.QuasiFunctor.mapCohomology Morita.QuasiFunctor.compose
  Morita.QuasiFunctor.tensor Morita.toQuasiFunctor Morita.IndexedCategory.identity

open Skein.TorusSlopes
open OAI.CategoryTheory.Graded.ScalarExtension.GradedCategory (component)

attribute [local irreducible] GradedCategory.CentralFamily.rootExtension GradedCategory.Karoubi
  GradedCategory.CentralFamily.baseChange
  GradedCategory.PreservesBoth.extendFunctor GradedCategory.PreservesFamily.extendFunctor
attribute [local irreducible] SlotSystem.splitTensor SlotSystem.actAtPort SlotSystem.changeBasis
  SlotSystem.vertexDiscriminants
  GradedCategory.CentralFamily.karoubiRoot GradedCategory.CentralFamily.conjugateKaroubi GradedCategory.CentralFamily.extendKaroubiCenter SlotSystem.splitSlotsCenterMap SlotSystem.splitVertexCenterMap TranslationAction.splitAction TranslationAction.splitVertex
  SlotSystem.slotRatio SlotSystem.legRatio

open WordTree (axis)
variable {p : SlotSystem}

namespace TranslationAction

/-- Test direction relative to the oriented axial object. -/
def dualAxis (e : Bool) := cond e (-secondSlope) secondSlope

lemma intersection_dualAxis (e) : intersectionNumber (axis e) (dualAxis e) = 1 := by
  cases e <;> decide

def descendedMap (t : TranslationAction p) (s : p.gradedTensor.UnitEnd) (e : Bool) :
    p.balancedSlots.Center :=
  2 * p.faceScalarAction s * p.face (t.slot (dualAxis e)) - p.faceScalarAction p.t

end TranslationAction

structure InvariantDivisor {p : SlotSystem} (t : TranslationAction p) where
  divisor : p.gradedTensor.UnitEnd
  divides : divisor ∣ p.t
  fixed (l : TorusMatrix) : l.det = 1 → p.turnUnitEnd l divisor = divisor
  object : Bool → p.balancedSlots
  longitudinal_eq_one (e) : component (object e) (p.face (t.slot firstSlope)) = 1
  splitting (e) : p.slotDiscriminant.IsSquareRoot (object e) (t.descendedMap divisor e)
  dualPair (e) : GradedCategory.DualSummand p.balancedUnit
    (p.balancedTensor.leftEndZero (object (!e)) (component (object e) (t.descendedMap divisor e)))
    (p.balancedTensor.rightEndZero (object e) (component (object (!e)) (t.descendedMap divisor (!e))))

lemma SlotSystem.LocalScalars.depth {p : SlotSystem} (a : p.LocalScalars) :
    IsUnit (p.slotDiscriminant.element ()) :=
  a.delta_unit.map p.faceScalarAction

attribute [local irreducible] SlotSystem.slotDiscriminant

namespace InvariantDivisor
variable {t : TranslationAction p} (a : InvariantDivisor t)

variable (h : p.LocalScalars)

include h in
lemma unit : IsUnit a.divisor := by
  obtain ⟨k, e⟩ := a.divides
  have g := h.parameter_isUnit.map p.gradedTensor.rightActionOfUnitEnd
  rw [e, map_mul] at g
  rw [← p.gradedTensor.rightActionOfUnitEnd_unit a.divisor]
  exact (isUnit_of_mul_isUnit_left g).map (Center.proj p.slots p.slotUnit)

def translationWeights (h : p.LocalScalars) : TranslationWeights p where
  localScalars := h
  translations := t
  scalarUnit := h.parameter_isUnit.unit * ((a.unit h).unit⁻¹)^2
  scalar_invariant l g := by
    have f := a.fixed l g
    have u := Units.ext_iff.mpr (show
      (Units.map (p.turnUnitEnd l).toMonoidHom (a.unit h).unit).val = (a.unit h).unit.val
      from f)
    have i := congrArg Inv.inv u
    rw [← map_inv] at i
    have r : p.turnUnitEnd l ↑((a.unit h).unit⁻¹) = ↑((a.unit h).unit⁻¹) :=
      congrArg Units.val i
    rw [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, r]
    congr 1
    exact p.turnUnitEnd_t l

lemma depth_key :
    (p.splitSlotsScalarAction a.divisor)^2 * ↑(a.translationWeights h).centralUnit =
      p.splitSlotsScalarAction p.t := by
  have e :
      (p.splitSlotsScalarAction a.divisor)^2 * (p.splitSlotsScalarAction ↑((a.unit h).unit⁻¹))^2 = 1 := by
    rw [← mul_pow, ← map_mul, show a.divisor * _ = 1 from (a.unit h).unit.mul_inv, map_one, one_pow]
  change _ * p.splitSlotsScalarAction (h.parameter_isUnit.unit * ((a.unit h).unit⁻¹)^2 :
      p.gradedTensor.UnitEndˣ) = _
  rw [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, mul_left_comm, e, mul_one]
  rfl

def weightSummand (h : p.LocalScalars) (e b : Bool) : p.splitSlots :=
  p.slotDiscriminant.eigensummand (SlotSystem.LocalScalars.depth h) (a.splitting e) b

lemma pair (e b) :
    p.splitSlots.EquivalentShift (p.splitTensor.obj (a.weightSummand h e b) (a.weightSummand h (!e) b))
      p.splitSlotsVac 0 := by
  unfold SlotSystem.splitTensor
  exact (p.slotDiscriminant.petals_pair h.depth p.fold_focus (a.splitting _) (a.splitting _) _
      (a.dualPair e))

lemma both (e) :
    p.splitSlots.GeneratedBy (p.raiseSlot.obj (a.object e))
      (fun x d => d = 0 ∧ ∃ b, x = a.weightSummand h e b) :=
  p.slotDiscriminant.eigensummand_mapGeneration h.depth (a.splitting e)

lemma occurs (e b) :
    p.splitSlots.GeneratedByOne (a.weightSummand h e b) (p.raiseSlot.obj (a.object e)) 0 :=
  p.slotDiscriminant.eigensummand_generatedTotalZero ..

private lemma rat {A : Type} [CommRing A] [_root_.Algebra ℂ A] {B : Type} [Ring B]
    [_root_.Algebra ℂ B]
    (f : A →ₐ[ℂ] B) {j s t z d r : A}
    (g : f (2*s*j - t) = f z)
    (u : IsUnit s)
    (k : s^2*d = t)
    (q : (t+z)^2 = 4*t*r) :
    f (j^2) = f (d*r) := by
  apply ((((TraceRatio.two_unit A).mul u).pow 2).map f).mul_left_cancel
  have e : (t+z)^2 = (2*s)^2 * (d*r) := by rw [q,← k]; ring
  rw [← map_mul, ← map_mul, ← e, ← mul_pow, map_pow, map_pow]
  rw [map_add, ← g, map_sub, add_comm, sub_add_cancel]

lemma evaluated_weight_identity (e b) :
    component (a.weightSummand h e b) (2 * p.splitSlotsScalarAction a.divisor *
        t.splitAction (TranslationAction.dualAxis e) - p.splitSlotsScalarAction p.t) =
      component (a.weightSummand h e b) (cond b (p.slotDiscriminant.karoubiRoot ())
          (-p.slotDiscriminant.karoubiRoot ())) := by
  apply Eq.trans _ (p.slotDiscriminant.eigensummand_component h.depth (a.splitting e) b)
  change component (a.weightSummand h e b) _ = component (a.weightSummand h e b)
    (p.slotDiscriminant.extendKaroubiCenter (t.descendedMap a.divisor e))
  conv_rhs => rw [TranslationAction.descendedMap, map_sub, map_mul, map_mul, map_ofNat]
  unfold TranslationAction.splitAction SlotSystem.splitSlotsScalarAction SlotSystem.splitSlotsCenterMap
    SlotSystem.faceScalarAction
  rfl

lemma long (e) : component (a.object e) (p.face (t.slot (axis e))) = 1 := by
  cases e
  · have g :=
      congrArg (component (a.object false)) (congrArg p.face (t.add firstSlope (-firstSlope)))
    rw [add_neg_cancel, t.zero, map_one, map_one, map_mul, map_mul, a.longitudinal_eq_one,
        one_mul] at g
    exact g.symm
  · exact a.longitudinal_eq_one _

lemma axial (e b) : component (a.weightSummand h e b) (t.splitAction (axis e)) = 1 := by
  have g := (p.raiseSlot_sends_center _).component_eq .one
    ((a.long e).trans (map_one (component (a.object e))).symm)
  unfold TranslationAction.splitAction
  exact ((a.occurs h e b).component g).trans (map_one _)

lemma colors (e b) :
    (a.translationWeights h).HasWeight (a.weightSummand h e b) (axis e)
      (cond b (axis e) (-axis e)) := by
  apply (a.translationWeights h).of_basis _ _ _ (TranslationAction.intersection_dualAxis e)
  · have z : intersectionNumber (cond b (axis e) (-axis e)) (axis e) = 0 := by
      cases b <;> simp [meet_neg_left, meet_self]
    rw [TranslationWeights.character, z, meet_self, zpow_zero, zpow_zero, mul_one, Units.val_one,
        map_one]
    change component _ ((t.splitAction (axis e))^2) = _
    rw [map_pow, a.axial, one_pow]
  · rw [TranslationWeights.character, TranslationAction.intersection_dualAxis, zpow_one,
        Units.val_mul]
    refine rat _ (a.evaluated_weight_identity h e b) ((a.unit h).map _) (a.depth_key h) ?_
    cases b
    · rw [Bool.cond_false, Bool.cond_false, meet_neg_left, TranslationAction.intersection_dualAxis,
          zpow_neg, zpow_one,
        ← sub_eq_add_neg, p.slotRatio_inv_quad]
    · rw [Bool.cond_true, Bool.cond_true, TranslationAction.intersection_dualAxis, zpow_one,
          p.slotRatio_quad]

end InvariantDivisor

variable {q : SlotSystem}

structure PreservesCalibration (t : TranslationAction p) (t' : TranslationAction q) where
  sent : p.slots ⥤ₕ q.slots
  carry : p.gradedTensor.PreservesTensor q.gradedTensor sent
  balanced {x} : p.Balanced x → q.Balanced (sent.obj x)
  mapEnd : p.gradedTensor.UnitEnd →ₐ[ℂ] q.gradedTensor.UnitEnd
  aligned (z) : p.gradedTensor.MapsUnitEnd q.gradedTensor sent z (mapEnd z)
  maps_central_unit : mapEnd p.t = q.t
  turn (l z) : q.turnUnitEnd l (mapEnd z) = mapEnd (p.turnUnitEnd l z)
  preserves_slotClass (v x) : sent.mapCohomology ((t.slot v).cls x) = (t'.slot v).cls (sent.obj x)

namespace PreservesCalibration
variable {t : TranslationAction p} {t' : TranslationAction q} (j : PreservesCalibration t t')

def inducedMap : p.balancedSlots.GradedFunctor q.balancedSlots where
  obj x := (⟨j.sent.obj x.val, j.balanced x.property⟩ : {x // q.Balanced x})
  h {x y} := (j.sent.mapCohomology (x := x.val) (y := y.val)).toLinearMap
  grade g := j.sent.mapCohomology.map_degree g
  comp a b := j.sent.h_mul a b
  iden x := j.sent.h_one x.val

def vac : q.balancedSlots.Iso (j.inducedMap.obj p.balancedUnit) q.balancedUnit :=
  q.slots.gradedRestrictionIso _ (j.aligned p.t).unit.some

lemma inducedMap_sends_faceScalarAction (z) :
    j.inducedMap.Sends (p.faceScalarAction z) (q.faceScalarAction (j.mapEnd z)) :=
  .of_cls (fun x => congrArg Morita.DegreeZeroEnd.cls (j.carry.rightActionOfUnitEnd
        (j.aligned z) x.val))

lemma inducedMap_sends_face (v) :
    j.inducedMap.Sends (p.face (t.slot v)) (q.face (t'.slot v)) :=
  .of_cls (fun x => j.preserves_slotClass v x.val)

lemma inducedMap_sends_descendedMap (z e) :
    j.inducedMap.Sends (t.descendedMap z e) (t'.descendedMap (j.mapEnd z) e) :=
  ((GradedCategory.GradedFunctor.Sends.mul (.num 2) (j.inducedMap_sends_faceScalarAction z)).mul (j.inducedMap_sends_face _)).sub
    (j.maps_central_unit ▸ j.inducedMap_sends_faceScalarAction p.t)

lemma inducedMap_sends_slotDiscriminant :
    j.inducedMap.Sends (p.slotDiscriminant.element ()) (q.slotDiscriminant.element ()) := by
  have h := j.inducedMap_sends_faceScalarAction p.discriminant
  rw [show j.mapEnd p.discriminant = q.discriminant by
    rw [SlotSystem.discriminant, map_mul, map_sub, j.maps_central_unit, map_ofNat, SlotSystem.discriminant]] at h
  unfold SlotSystem.slotDiscriminant
  exact h

def pair (x y) :
    q.balancedSlots.Iso (j.inducedMap.obj (p.balancedTensor.obj x y))
      (q.balancedTensor.obj (j.inducedMap.obj x) (j.inducedMap.obj y)) :=
  q.slots.gradedRestrictionIso _ (j.carry.app x.val y.val)

lemma square {x y} (a : p.balancedSlots.h x x) (b : p.balancedSlots.h y y) :
    (j.pair x y).Square (j.pair x y)
      (j.inducedMap.h (p.balancedTensor.h a b))
      (q.balancedTensor.h (j.inducedMap.h a) (j.inducedMap.h b)) :=
  j.carry.naturality a b

lemma tandem {x y} {d f d' f'}
    (e : j.inducedMap.Sends d d') (k : j.inducedMap.Sends f f')
    (h : GradedCategory.DualSummand p.balancedUnit
      (p.balancedTensor.leftEndZero y (component x d))
      (p.balancedTensor.rightEndZero x (component y f))) :
    GradedCategory.DualSummand q.balancedUnit
      (q.balancedTensor.leftEndZero (j.inducedMap.obj y) (component (j.inducedMap.obj x) d'))
      (q.balancedTensor.rightEndZero (j.inducedMap.obj x) (component (j.inducedMap.obj y) f')) := by
  refine ((h.map j.inducedMap).step (j.pair x y) ?_ ?_).vac j.vac
  · have s := j.square (component x d).cls (p.balancedSlots.one y)
    rw [e.cls, j.inducedMap.iden] at s
    exact s
  · have s := j.square (p.balancedSlots.one x) (component y f).cls
    rw [k.cls, j.inducedMap.iden] at s
    exact s

def invariantDivisor (a : InvariantDivisor t) : InvariantDivisor t' where
  divisor := j.mapEnd a.divisor
  divides := j.maps_central_unit ▸ map_dvd j.mapEnd a.divides
  fixed l g := by rw [j.turn,a.fixed l g]
  object e := j.inducedMap.obj (a.object e)
  longitudinal_eq_one e := by
    rw [← j.inducedMap_sends_face firstSlope (a.object e), a.longitudinal_eq_one, map_one]
  splitting e :=
    ((j.inducedMap_sends_descendedMap _ _).pow _).component_eq j.inducedMap_sends_slotDiscriminant (a.splitting e)
  dualPair e :=
    j.tandem (j.inducedMap_sends_descendedMap _ _) (j.inducedMap_sends_descendedMap _ _) (a.dualPair e)

end PreservesCalibration

def LocalizedActions.preservesCalibration {H : Morita.PerfectHulls} (D : LocalizedActions H p)
    (t : TranslationAction p) (t' : TranslationAction D.localizedHull)
    (preserves_slotClass : ∀ v x, (t'.slot v).cls (D.localizationMap.slots.obj x) =
      D.localizationMap.slots.mapCohomology ((t.slot v).cls x)) :
    PreservesCalibration t t' where
  sent := D.localizationMap.slots
  carry := D.inlayPreservesMark.carry
  balanced := D.balanced_inlay
  mapEnd := D.localizedUnitEnd
  aligned := D.localizedUnitEnd_match
  maps_central_unit := D.localizedUnitEnd_t
  turn := D.turn_localizedUnitEnd
  preserves_slotClass v x := (preserves_slotClass v x).symm

end SlotActions

end

end OAI.Geometry.ExoticSphere
