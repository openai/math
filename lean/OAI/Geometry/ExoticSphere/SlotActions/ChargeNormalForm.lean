import OAI.Geometry.ExoticSphere.SlotActions.CentralShifts
import OAI.Geometry.ExoticSphere.SlotActions.SlopingPairs

/-!
A pair of integers determines the weight, charge and normal form of a split slot object up to a
central shift.
-/

/-! ## Split slot normal forms -/

namespace OAI.Geometry.ExoticSphere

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
  SlotSystem.slotDiscriminant SlotSystem.vertexDiscriminants
  GradedCategory.CentralFamily.karoubiRoot GradedCategory.CentralFamily.conjugateKaroubi GradedCategory.CentralFamily.extendKaroubiCenter SlotSystem.splitSlotsCenterMap SlotSystem.splitVertexCenterMap TranslationAction.splitAction TranslationAction.splitVertex
  SlotSystem.slotRatio SlotSystem.legRatio

namespace ChargeDecomposition
variable {p : SlotSystem} (L : ChargeDecomposition p)

def centralShifts : CentralShifts p.ShiftClassesˣ where
  invertibleShift := p.invertibleShift
  zero := p.invertibleShift_zero
  add := p.invertibleShift_add
  central := p.invertibleShift_commute
  primitiveShift := L.shiftUnit
  neg := L.shiftUnit_neg
  comm := L.commute
  join := L.shiftUnit_add_of_intersection_one

structure HasChargeClass (u v : TorusLabel) (x : p.splitSlots) : Prop where
  hasWeight : L.HasWeight x (u+v) (u-v)
  value : ∃ g, p.shiftClass x = g.val ∧ L.centralShifts.Equal g (L.centralShifts.normal u v)

variable {u v b c : TorusLabel} {x y : p.splitSlots}

lemma vacuum_hasChargeClass : L.HasChargeClass 0 0 p.splitSlotsVac := by
  constructor
  · rw [zero_add, sub_zero]; exact L.colorless
  · rw [CentralShifts.normal_zero]
    exact ⟨1, rfl, .refl _⟩

lemma positive_hasChargeClass (h : Primitive v) : L.HasChargeClass v 0 (L.weightObject h true) := by
  constructor
  · rw [add_zero, sub_zero]
    exact (L.show_positiveObject h).hasWeight true
  · exact ⟨_, rfl, by rw [CentralShifts.normal_left]; exact L.centralShifts.coordinateProduct_prim h true⟩

lemma negative_hasChargeClass (h : Primitive v) :
    L.HasChargeClass 0 v (L.weightObject h false) := by
  constructor
  · rw [zero_add, zero_sub]
    exact (L.show_positiveObject h).hasWeight false
  · exact ⟨_, rfl, by rw [CentralShifts.normal_right]; exact L.centralShifts.coordinateProduct_prim h false⟩

namespace HasChargeClass
variable {L}

lemma change (h : L.HasChargeClass u v x) {m} (r : p.splitSlots.EquivalentShift y x
      (AnnularWords.writheShift m)) :
    L.HasChargeClass u v y := by
  refine ⟨h.hasWeight.byOne r.1, ?_⟩
  obtain ⟨a, k, j⟩ := h.value
  exact ⟨p.invertibleShift m * a, (p.shiftClass_eq_unitShift.mpr r).trans
    (by rw [k]; rfl), CentralShifts.Equal.trans ⟨m,rfl⟩ j⟩

lemma tensor (h : L.HasChargeClass u v x) (k : L.HasChargeClass b c y) :
    L.HasChargeClass (u+b) (v+c) (p.splitTensor.obj x y) := by
  constructor
  · rw [add_add_add_comm, show u+b-(v+c) = u-v+(b-c) by abel]
    exact h.hasWeight.tensor k.hasWeight
  · obtain ⟨a, i, e⟩ := h.value
    obtain ⟨g, j, t⟩ := k.value
    exact ⟨a*g, by rw [p.shiftClass_tensor, i, j]; rfl, (e.mul t).trans (L.centralShifts.normal_add ..)⟩

lemma tensorPower (h : L.HasChargeClass u v x) (n : ℕ) :
    L.HasChargeClass (n • u) (n • v) (p.tensorPower x n) := by
  induction n with
  | zero => rw [zero_smul,zero_smul,SlotSystem.tensorPower]; exact L.vacuum_hasChargeClass
  | succ n ih => rw [succ_nsmul,succ_nsmul,SlotSystem.tensorPower]; exact ih.tensor h

lemma via (h : L.HasChargeClass u v x) (k : L.HasChargeClass u v y) :
    p.splitSlots.TotalZeroSpan x y := by
  obtain ⟨a, i, e⟩ := h.value
  obtain ⟨b, j, f⟩ := k.value
  obtain ⟨n, q⟩ := e.trans f.symm
  apply p.unitShift_via (n := n)
  rw [i, j, q]
  rfl

end HasChargeClass

lemma negativeWeight_false_charge (h : Primitive v) : L.HasChargeClass 0 (-v) (L.negativeWeightObject h false) := by
  obtain ⟨m, e⟩ := L.opposite h
  exact (L.negative_hasChargeClass h.neg).change (m := -m) (e false).symm

lemma negativeWeight_true_charge (h : Primitive v) : L.HasChargeClass (-v) 0 (L.negativeWeightObject h true) := by
  obtain ⟨m, e⟩ := L.opposite h
  exact (L.positive_hasChargeClass h.neg).change (m := -m) (e true).symm

lemma doubleCharge_hasChargeClass_primitive (h : Primitive v) :
    L.HasChargeClass v v (L.splitDoubleCharge v) := by
  obtain ⟨m, e⟩ := L.splitDoubleCharge_neutralLabel h
  have t := (L.positive_hasChargeClass h).tensor (L.negative_hasChargeClass h)
  rw [add_zero, zero_add] at t
  exact t.change (e false)

lemma doubleCharge_hasChargeClass_add {u v}
    (h : L.HasChargeClass u u (L.splitDoubleCharge u)) (k : L.HasChargeClass v v
        (L.splitDoubleCharge v)) :
    L.HasChargeClass (u+v) (u+v) (L.splitDoubleCharge (u+v)) := by
  have a := L.compatibleSlotOperations.stack (L.hasLabel_doubleCharge u) (L.hasLabel_doubleCharge v)
  rw [add_add_add_comm] at a
  obtain ⟨m, e⟩ := L.exists_shift (y := p.balancedTensor.obj (L.doubleCharge u) (L.doubleCharge v))
    (L.hasLabel_doubleCharge (u+v)) a
  apply (h.tensor k).change (m := m)
  unfold splitDoubleCharge
  rw [p.tensor_enter]
  exact e

lemma doubleCharge_hasChargeClass (v) : L.HasChargeClass v v (L.splitDoubleCharge v) := by
  obtain ⟨u, h, n, rfl⟩ := multiple v
  induction n with
  | zero =>
    rw [zero_smul]
    have p0 : L.chargeLabels.HasLabel (0+0) [] p.slotUnit := by rw [add_zero]; exact L.chargeLabels.hasLabel L.compatibleSlotOperations.eye
    obtain ⟨m, e⟩ := L.exists_shift (L.hasLabel_doubleCharge 0) (y := p.balancedUnit) p0
    exact L.vacuum_hasChargeClass.change e
  | succ n ih => rw [succ_nsmul]; exact L.doubleCharge_hasChargeClass_add ih (L.doubleCharge_hasChargeClass_primitive h)

lemma induction_balancedSlots
    (P : TorusLabel → List TorusLabel → p.balancedSlots → Prop)
    (vac : P 0 [] p.balancedUnit)
    (blue : ∀ {v} (h : Primitive v), P v [v] ((L.pair h).balancedSlots true))
    (red : ∀ v, P (v+v) [] (L.doubleCharge v))
    (stack : ∀ {v ps x w qs y}, P v ps x → P w qs y → P (v+w) (ps++qs) (p.balancedTensor.obj x y))
    (via : ∀ {v ps x y}, p.splitSlots.TotalZeroSpan (p.raiseSlot.obj y) (p.raiseSlot.obj x) →
      P v ps x → P v ps y)
    {ps} {x : p.balancedSlots} (a : L.chargeLabels.HasLabel v ps x.val) : P v ps x := by
  have step {v ps} {x y : p.balancedSlots} (t : L.chargeLabels.HasLabel v ps x.val)
      (b : L.chargeLabels.HasLabel v ps y.val) : P v ps x → P v ps y := by
    obtain ⟨_, e⟩ := L.exists_shift b t
    exact via (p.unitShift_via (p.shiftClass_eq_unitShift.mpr e))
  refine L.induction
    (fun v ps x => ∀ h, P v ps (⟨x, h⟩ : {x // p.Balanced x})) ?_ ?_ ?_ ?_ ?_ a x.property
  · exact fun _ => vac
  · exact fun h _ => blue h
  · exact fun _ e _ => step (L.hasLabel_doubleCharge _) e (red _)
  · exact fun e f g k _ => (stack (g (L.balanced e)) (k (L.balanced f)) : _)
  · exact fun e f g _ => step e f (g (L.balanced e))

theorem generated_by_chargeClasses {ps} {x : p.balancedSlots}
    (a : L.chargeLabels.HasLabel b ps x.val) :
    p.splitSlots.GeneratedInTotalZero (p.raiseSlot.obj x) (fun z => ∃ u v, b = u+v ∧
        L.HasChargeClass u v z) := by
  refine L.induction_balancedSlots (fun b _ x =>
    p.splitSlots.GeneratedInTotalZero (p.raiseSlot.obj x) (fun z => ∃ u v, b = u+v ∧ L.HasChargeClass u v z))
    (.of ⟨_, _, (add_zero _).symm, L.vacuum_hasChargeClass⟩) ?_
    (fun v => .of ⟨_, _, rfl, L.doubleCharge_hasChargeClass v⟩) ?_ (fun h => h.mapGeneration_next) a
  · intro v h
    refine (L.show_positiveObject h).generatedBy.mono ?_
    rintro _ _ ⟨rfl, c, rfl⟩
    refine ⟨?_, rfl⟩
    cases c
    · exact ⟨_, _, (zero_add _).symm, L.negative_hasChargeClass h⟩
    · exact ⟨_, _, (add_zero _).symm, L.positive_hasChargeClass h⟩
  · intro v ps x w qs y g k
    rw [← p.tensor_enter]
    refine p.splitTensor.generatedTotalZero g k ?_
    rintro x y ⟨_, _, rfl, i⟩ ⟨_, _, rfl, j⟩
    exact ⟨_, _, add_add_add_comm .., i.tensor j⟩

structure IsPureCharge (u : TorusLabel) (x : p.splitSlots) :
    Prop extends L.HasChargeClass u (-u) x where
  class_eq : p.shiftClass x = (L.centralShifts.turn u).val

lemma unitEnd_positive (h : Primitive v) :
    L.IsPureCharge v (p.splitTensor.obj (L.weightObject h true) (L.negativeWeightObject h false)) where
  toHasChargeClass := by simpa using (L.positive_hasChargeClass h).tensor (L.negativeWeight_false_charge h)
  class_eq := by rw [p.shiftClass_tensor,L.centralShifts.turn_prim h]; rfl

lemma unitEnd_negative (h : Primitive v) :
    L.IsPureCharge (-v) (p.splitTensor.obj (L.weightObject h false)
        (L.negativeWeightObject h true)) where
  toHasChargeClass := by simpa using (L.negative_hasChargeClass h).tensor (L.negativeWeight_true_charge h)
  class_eq := by
    rw [p.shiftClass_tensor, L.centralShifts.turn_neg, L.centralShifts.turn_prim h,
        CentralShifts.ratio,
      mul_inv_rev, inv_inv]
    rfl

lemma isPureCharge_vacuum : L.IsPureCharge 0 p.splitSlotsVac where
  toHasChargeClass := by rw [neg_zero]; exact L.vacuum_hasChargeClass
  class_eq := by rw [L.centralShifts.turn_zero]; rfl

lemma IsPureCharge.tensorPower {L : ChargeDecomposition p} (h : L.IsPureCharge v x) (n : ℕ) :
    L.IsPureCharge (n • v) (p.tensorPower x n) where
  toHasChargeClass := by simpa using h.toHasChargeClass.tensorPower n
  class_eq := by rw [p.shiftClass_tensorPower,h.class_eq,L.centralShifts.turn_nsmul]; rfl

lemma exists_pureCharge (v) : ∃ x, L.IsPureCharge v x := by
  obtain ⟨u, h, n, rfl⟩ := multiple v
  exact ⟨_, (L.unitEnd_positive h).tensorPower n⟩

def pureCharge (v) := (L.exists_pureCharge v).choose

lemma pureCharge_spec (v) : L.IsPureCharge v (L.pureCharge v) := (L.exists_pureCharge v).choose_spec

lemma pureCharge_hasChargeClass (v) : L.HasChargeClass v (-v) (L.pureCharge v) :=
  (L.pureCharge_spec v).toHasChargeClass

lemma pureCharge_hasWeight (v) : L.HasWeight (L.pureCharge v) 0 (v+v) := by
  simpa using (L.pureCharge_hasChargeClass v).hasWeight

lemma pureCharge_class (v) : p.shiftClass (L.pureCharge v) = (L.centralShifts.turn v).val :=
  (L.pureCharge_spec v).class_eq

lemma IsPureCharge.equivalentShift_pureCharge {L : ChargeDecomposition p} (h : L.IsPureCharge v x) :
    p.splitSlots.EquivalentShift x (L.pureCharge v) 0 := by
  rw [← p.shiftClass_eq, h.class_eq, L.pureCharge_class]

lemma vacuum_equivalent_zeroCharge :
    p.splitSlots.EquivalentShift p.splitSlotsVac (L.pureCharge 0) 0 :=
  L.isPureCharge_vacuum.equivalentShift_pureCharge

lemma pureCharge_tensor (u v) :
    p.splitSlots.EquivalentShift (p.splitTensor.obj (L.pureCharge u) (L.pureCharge v))
      (L.pureCharge (u+v)) (degreeShift u v) := by
  apply (p.shiftClass_eq_unitShift (m := 2*intersectionNumber v u)).mp
  rw [p.shiftClass_tensor, L.pureCharge_class, L.pureCharge_class, L.pureCharge_class]
  exact congrArg Units.val (L.centralShifts.turn_add u v)

lemma pureCharge_parallel {u v} (h : intersectionNumber v u = 0) :
    p.splitSlots.EquivalentShift (p.splitTensor.obj (L.pureCharge u) (L.pureCharge v))
      (L.pureCharge (u+v)) 0 := by
  rw [← p.shiftClass_eq, p.shiftClass_tensor, L.pureCharge_class, L.pureCharge_class,
      L.pureCharge_class, L.centralShifts.turn_parallel h]
  rfl

lemma pureCharge_cancel (v) :
    p.splitSlots.EquivalentShift (p.splitTensor.obj (L.pureCharge v) (L.pureCharge (-v))) p.splitSlotsVac
      0 := by
  apply (L.pureCharge_parallel (by rw [meet_neg_left, meet_self, neg_zero])).transL
  rw [add_neg_cancel]
  exact L.vacuum_equivalent_zeroCharge.symm_zero

lemma stipend_nil {ps} {x : p.balancedSlots} (a : L.chargeLabels.HasLabel 0 ps x.val) :
    p.splitSlots.GeneratedInTotalZero (p.raiseSlot.obj x) (Set.range L.pureCharge) := by
  apply (L.generated_by_chargeClasses a).trans
  rintro y ⟨u, v, e, h⟩
  obtain rfl : v = -u := eq_neg_of_add_eq_zero_right e.symm
  exact (h.via (L.pureCharge_hasChargeClass u)).use ⟨u, rfl⟩

end ChargeDecomposition

end SlotActions

end

end OAI.Geometry.ExoticSphere
