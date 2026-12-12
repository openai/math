import OAI.Geometry.ExoticSphere.SlotActions.AxisCalibration

/-!
Composition of split slot objects descends to multiplication of their weight classes.
-/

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

namespace SlotSystem
open AnnularWords (writheShift writheShift_zero writheShift_add writheShift_neg)
variable (p : SlotSystem)

def exchange : Setoid (p.splitSlots.Obj × ℤ) where
  r x y := p.splitSlots.EquivalentShift x.1 y.1 (writheShift (y.2 - x.2))
  iseqv := {
    refl := by
      intro x
      rw [sub_self, writheShift_zero]
      exact .refl _
    symm := by
      intro x y h
      rw [← neg_sub, writheShift_neg]
      exact h.symm
    trans := by
      intro x y z h k
      rw [show z.2 - x.2 = (y.2 - x.2) + (z.2 - y.2) by omega, writheShift_add]
      exact h.trans k }

def ShiftClasses := Quotient p.exchange

def shiftedClass (x : p.splitSlots) (m : ℤ) : p.ShiftClasses := Quotient.mk _ (x, m)

lemma shiftedClass_eq {x y m n} :
    p.shiftedClass x m = p.shiftedClass y n ↔ p.splitSlots.EquivalentShift x y
      (writheShift (n-m)) :=
  ⟨Quotient.exact, @Quotient.sound _ p.exchange (x, m) (y, n)⟩

instance : One p.ShiftClasses := ⟨p.shiftedClass p.splitSlotsVac 0⟩

instance : Mul p.ShiftClasses where
  mul := Quotient.lift₂
    (fun x y => p.shiftedClass (p.splitTensor.obj x.1 y.1) (x.2 + y.2)) (by
      intro x y x' y' h k
      rw [p.shiftedClass_eq, show _ - _ = (x'.2-x.2) + (y'.2-y.2) by omega, writheShift_add]
      exact p.splitTensor.equivalentShift h k)

lemma shiftedClass_mul (x m y n) :
    p.shiftedClass x m * p.shiftedClass y n = p.shiftedClass (p.splitTensor.obj x y) (m+n) := rfl

@[elab_as_elim] lemma ticker (P : p.ShiftClasses → Prop)
    (tally : ∀ x m, P (p.shiftedClass x m)) (a) : P a :=
  Quotient.inductionOn a (fun x => tally x.1 x.2)

lemma shiftedClass_vacuumLeft (m x n) :
    p.shiftedClass p.splitSlotsVac m * p.shiftedClass x n = p.shiftedClass x (m+n) := by
  rw [shiftedClass_mul, shiftedClass_eq, sub_self, writheShift_zero]
  exact p.tensor_unitL.equivalentShift x

lemma shiftedClass_vacuumRight (m x n) :
    p.shiftedClass x n * p.shiftedClass p.splitSlotsVac m = p.shiftedClass x (n+m) := by
  rw [shiftedClass_mul, shiftedClass_eq, sub_self, writheShift_zero]
  exact p.tensor_unitR.equivalentShift x

instance : Monoid p.ShiftClasses where
  one_mul a := by
    induction a using p.ticker
    change p.shiftedClass p.splitSlotsVac 0 * _ = _
    rw [shiftedClass_vacuumLeft, zero_add]
  mul_one a := by
    induction a using p.ticker
    change _ * p.shiftedClass p.splitSlotsVac 0 = _
    rw [shiftedClass_vacuumRight, add_zero]
  mul_assoc a b c := by
    induction a using p.ticker
    induction b using p.ticker
    induction c using p.ticker
    simp only [shiftedClass_mul, add_assoc]
    rw [shiftedClass_eq, sub_self, writheShift_zero]
    exact p.tensor_assoc.equivalentShift ..

def shiftClass (x : p.splitSlots) : p.ShiftClasses := p.shiftedClass x 0

def unitShift (m : ℤ) : p.ShiftClasses := p.shiftedClass p.splitSlotsVac m

lemma shiftClass_vacuum : p.shiftClass p.splitSlotsVac = 1 := rfl

lemma shiftClass_tensor (x y) :
    p.shiftClass (p.splitTensor.obj x y) = p.shiftClass x * p.shiftClass y := by
  rw [shiftClass, shiftClass, shiftClass, shiftedClass_mul, add_zero]

lemma unitShift_zero : p.unitShift 0 = 1 := rfl

lemma unitShift_add (m n) : p.unitShift (m+n) = p.unitShift m * p.unitShift n :=
  (p.shiftedClass_vacuumLeft ..).symm

lemma unitShift_commute (m) (a : p.ShiftClasses) : Commute (p.unitShift m) a := by
  induction a using p.ticker
  rw [Commute, SemiconjBy, unitShift, shiftedClass_vacuumLeft, shiftedClass_vacuumRight, add_comm]

lemma shiftClass_eq_unitShift {x y m} :
    p.shiftClass x = p.unitShift m * p.shiftClass y ↔ p.splitSlots.EquivalentShift x y
      (writheShift m) := by
  rw [shiftClass, unitShift, shiftClass, shiftedClass_vacuumLeft, shiftedClass_eq, add_zero,
      sub_zero]

lemma shiftClass_eq {x y} :
    p.shiftClass x = p.shiftClass y ↔ p.splitSlots.EquivalentShift x y 0 := by
  rw [← writheShift_zero, ← shiftClass_eq_unitShift, unitShift_zero, one_mul]

def invertibleShift (m : ℤ) : p.ShiftClassesˣ :=
  ⟨p.unitShift m, p.unitShift (-m),
    by rw [← unitShift_add,add_neg_cancel,unitShift_zero],
    by rw [← unitShift_add,neg_add_cancel,unitShift_zero]⟩

lemma invertibleShift_zero : p.invertibleShift 0 = 1 := Units.ext rfl

lemma invertibleShift_add (m n) :
    p.invertibleShift (m+n) = p.invertibleShift m * p.invertibleShift n :=
  Units.ext (p.unitShift_add ..)

lemma invertibleShift_commute (m) (u) : Commute (p.invertibleShift m) u :=
  Units.ext (p.unitShift_commute _ _).eq

def shiftClassUnit (x y)
    (a : p.splitSlots.EquivalentShift (p.splitTensor.obj x y) p.splitSlotsVac 0)
    (b : p.splitSlots.EquivalentShift (p.splitTensor.obj y x) p.splitSlotsVac 0) : p.ShiftClassesˣ :=
  ⟨p.shiftClass x, p.shiftClass y,
    (p.shiftClass_tensor ..).symm.trans (p.shiftClass_eq.mpr a),
    (p.shiftClass_tensor ..).symm.trans (p.shiftClass_eq.mpr b)⟩

lemma cancel_right_of_isUnit {x y z m} (g : IsUnit (p.shiftClass z))
    (h : p.splitSlots.EquivalentShift (p.splitTensor.obj x z) (p.splitTensor.obj y z) (writheShift m)) :
    p.splitSlots.EquivalentShift x y (writheShift m) := by
  rw [← p.shiftClass_eq_unitShift, p.shiftClass_tensor, p.shiftClass_tensor, ← mul_assoc] at h
  exact p.shiftClass_eq_unitShift.mp (g.mul_right_cancel h)

def tensorPower (x : p.splitSlots) : ℕ → p.splitSlots
  | 0 => p.splitSlotsVac
  | n+1 => p.splitTensor.obj (tensorPower x n) x

lemma shiftClass_tensorPower (x n) : p.shiftClass (p.tensorPower x n) = p.shiftClass x ^ n := by
  induction n with
  | zero => rw [tensorPower,shiftClass_vacuum,pow_zero]
  | succ n ih => rw [tensorPower,shiftClass_tensor,ih,pow_succ]

lemma unitShift_via {x y n}
    (h : p.shiftClass x = p.unitShift n * p.shiftClass y) :
    p.splitSlots.TotalZeroSpan x y :=
  (p.shiftClass_eq_unitShift.mp h).1.totalZeroSpan (add_neg_cancel n)

end SlotSystem

end SlotActions

end

end OAI.Geometry.ExoticSphere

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

open AnnularWords (writheShift writheShift_zero writheShift_neg writheShift_add)

namespace TranslationWeights
variable {p : SlotSystem} (w : TranslationWeights p)

def ExcludesWeight (x : p.splitSlots) (b c : TorusLabel) : Prop :=
  ∀ z, w.HasWeight z b c → p.splitSlots.Orthogonal z x

def WeightBound (b c : TorusLabel) (x y : p.splitSlots) (n : ℤ) : Prop :=
  ∀ z, w.HasWeight z b c → ∀ d,
    p.splitSlots.GeneratedByOne z x d ↔ p.splitSlots.GeneratedByOne z y (d + writheShift n)

namespace WeightBound
variable {w} {b c : TorusLabel} {x y z : p.splitSlots} {m n : ℤ}

lemma trans (h : w.WeightBound b c x y m) (k : w.WeightBound b c y z n) :
    w.WeightBound b c x z (m+n) := by
  intro u a d
  rw [h _ a, k _ a, add_assoc, writheShift_add]

lemma symm (h : w.WeightBound b c x y n) :
    w.WeightBound b c y x (-n) := by
  intro u a d
  rw [h _ a, writheShift_neg, neg_add_cancel_right]

lemma of_mutuallyGenerate (h : p.splitSlots.EquivalentShift x y (writheShift n)) :
    w.WeightBound b c x y n := by
  intro u a d
  exact ⟨fun g => g.trans h.1, fun g => by simpa using g.trans h.2⟩

lemma of_agreesOff (h : p.splitSlots.AgreesOff x y z) (k : w.ExcludesWeight z b c) :
    w.WeightBound b c x y 0 := by
  intro u a d
  rw [writheShift_zero, add_zero]
  exact h u (k u a) d

lemma generatedBy (h : w.WeightBound b c x y n) (a : w.HasWeight x b c) :
    p.splitSlots.GeneratedByOne x y (writheShift n) := by
  simpa using (h _ a 0).mp (.refl x)

lemma equivalentShift_of_hasWeight (h : w.WeightBound b c x y n) (a : w.HasWeight x b c) (e : w.HasWeight y b c) :
    p.splitSlots.EquivalentShift x y (writheShift n) :=
  ⟨h.generatedBy a, h.symm.generatedBy e⟩

end WeightBound

structure RealizesWeights (b : TorusLabel) (x : p.splitSlots) {I : Type}
    (q : I → TorusLabel) (line : I → p.splitSlots) : Prop where
  hasWeight (i) : w.HasWeight (line i) b (q i)
  occurs (i) : p.splitSlots.GeneratedByOne (line i) x 0
  generatedBy : p.splitSlots.GeneratedBy x (fun z d => d = 0 ∧ ∃ i, z = line i)

namespace RealizesWeights
variable {I J : Type} {w} {x y z : p.splitSlots} {b c b' : TorusLabel}
variable {q : I → TorusLabel} {r : J → TorusLabel} {u : I → p.splitSlots} {v : J → p.splitSlots}

lemma excludesWeight (h : w.RealizesWeights b x q u) (ne : ∀ i, q i ≠ c) :
    w.ExcludesWeight x b c := by
  intro z e
  exact GradedCategory.Orthogonal.symm (h.generatedBy.orthogonal (by
    rintro _ _ ⟨_, i, rfl⟩; exact (h.hasWeight i).orthogonal e (ne i)))

lemma weight_zero_shift (h : w.RealizesWeights b x q u) (i : I)
    (uniq : ∀ k, q k = c ↔ k = i) :
    w.WeightBound b c (u i) x 0 := by
  intro z e d
  rw [writheShift_zero, add_zero]
  refine ⟨fun s => s.transR (h.occurs i), fun s => ?_⟩
  have t : p.splitSlots.GeneratedBy z (fun y f => f = d ∧ ∃ k, y = u k) :=
    s.mapGeneration_next (h.generatedBy.mono (by
      rintro _ _ ⟨rfl, k, rfl⟩
      exact ⟨add_zero _, k, rfl⟩))
  refine t.filter ?_
  rintro _ _ ⟨rfl, k, rfl⟩ n
  exact e.orthogonal (h.hasWeight k) (fun g => n ⟨by rw [(uniq k).mp g.symm], rfl⟩)

lemma focus (h : w.RealizesWeights b x q u) (k : w.RealizesWeights b y r v)
    {n} (a : w.WeightBound b c x y n) (i : I) (j : J)
    (uniq : ∀ l, q l = c ↔ l = i)
    (unique : ∀ l, r l = c ↔ l = j) :
    p.splitSlots.EquivalentShift (u i) (v j) (writheShift n) := by
  have e := ((h.weight_zero_shift i uniq).trans a).trans (k.weight_zero_shift j unique).symm
  rw [zero_add, neg_zero, add_zero] at e
  exact e.equivalentShift_of_hasWeight ((uniq i).mpr rfl ▸ h.hasWeight i) ((unique j).mpr rfl ▸ k.hasWeight j)

lemma align (h : w.RealizesWeights b x q u) {u'} (k : w.RealizesWeights b y q u')
    {n} (a : p.splitSlots.EquivalentShift x y (writheShift n)) (inj : Function.Injective q)
      (i : I) :
    p.splitSlots.EquivalentShift (u i) (u' i) (writheShift n) :=
  h.focus k (c:=q i) (.of_mutuallyGenerate a) _ _ (fun _ => inj.eq_iff) (fun _ => inj.eq_iff)

lemma tensor (h : w.RealizesWeights b x q u) (k : w.RealizesWeights b' y r v) :
    w.RealizesWeights (b+b') (p.splitTensor.obj x y)
      (fun i : I × J => q i.1 + r i.2)
      (fun i => p.splitTensor.obj (u i.1) (v i.2)) where
  hasWeight i := (h.hasWeight i.1).tensor (k.hasWeight i.2)
  occurs i := p.splitTensor.generatedByOne₀ (h.occurs i.1) (k.occurs i.2)
  generatedBy := p.splitTensor.map_generation h.generatedBy k.generatedBy (by
    rintro _ _ ⟨rfl, i, rfl⟩ _ _ ⟨rfl, j, rfl⟩
    exact ⟨add_zero _, (i, j), rfl⟩)

lemma tensorL (h : w.RealizesWeights b x q u) (k : w.HasWeight y b' c) :
    w.RealizesWeights (b+b') (p.splitTensor.obj x y) (fun i => q i + c)
      (fun i => p.splitTensor.obj (u i) y) where
  hasWeight i := (h.hasWeight i).tensor k
  occurs i := p.splitTensor.generatedByOneL (h.occurs i) y
  generatedBy := h.generatedBy.map_to (p.splitTensor.left y) (by
    rintro _ _ ⟨rfl, i, rfl⟩; exact ⟨rfl, i, rfl⟩)

lemma tensorR (h : w.RealizesWeights b x q u) (k : w.HasWeight y b' c) :
    w.RealizesWeights (b'+b) (p.splitTensor.obj y x) (fun i => c + q i)
      (fun i => p.splitTensor.obj y (u i)) where
  hasWeight i := k.tensor (h.hasWeight i)
  occurs i := p.splitTensor.generatedByOneR y (h.occurs i)
  generatedBy := h.generatedBy.map_to (p.splitTensor.right y) (by
    rintro _ _ ⟨rfl, i, rfl⟩; exact ⟨rfl, i, rfl⟩)

lemma changeBasis (h : w.RealizesWeights b x q u) {l : TorusMatrix} (g : l.det = 1) :
    w.RealizesWeights (transform l b) ((p.changeBasis l).obj x) (fun i => transform l (q i))
      (fun i => (p.changeBasis l).obj (u i)) where
  hasWeight i := (h.hasWeight i).changeBasis g
  occurs i := (h.occurs i).map _
  generatedBy := h.generatedBy.map_to _ (by rintro _ _ ⟨rfl, i, rfl⟩; exact ⟨rfl, i, rfl⟩)

end RealizesWeights
end TranslationWeights

variable {p : SlotSystem}

lemma SlotSystem.changeBasis_vac (p : SlotSystem) (l) :
    p.splitSlots.EquivalentShift ((p.changeBasis l).obj p.splitSlotsVac) p.splitSlotsVac 0 := by
  rw [SlotSystem.splitSlotsVac, p.changeBasis_enter]
  apply GradedCategory.EquivalentShift.map
  apply p.slots.gradedRestriction_mutuallyGenerate
  exact (p.turn_vac l).mutuallyGenerate

def duoLabel (v : TorusLabel) : Bool → TorusLabel
  | true => v
  | false => -v

lemma duoLabel_neg (v e) : duoLabel v (!e) = -duoLabel v e := by cases e <;> simp [duoLabel]

lemma duoLabel_move (l v e) : duoLabel (transform l v) e = transform l (duoLabel v e) := by
  cases e <;> simp [duoLabel, move_neg]

lemma duoLabel_injective {v} (n : v ≠ 0) : Function.Injective (duoLabel v) := by
  have g : v ≠ -v := fun h => n (by
    have x := congrArg Prod.fst h
    have y := congrArg Prod.snd h
    rw [Prod.fst_neg] at x
    rw [Prod.snd_neg] at y
    apply Prod.ext <;> simp only [Prod.fst_zero, Prod.snd_zero] <;> omega)
  rintro (_|_) (_|_) h
  · rfl
  · exact (g h.symm).elim
  · exact (g h).elim
  · rfl

lemma duoLabel_ax (e) : duoLabel firstSlope e = WordTree.axis e := by cases e <;> rfl

structure DualWeightObjects (w : TranslationWeights p) (v : TorusLabel) where
  balancedSlots : Bool → p.balancedSlots
  line : Bool → Bool → p.splitSlots
  realizesWeights (e) :
    w.RealizesWeights (duoLabel v e) (p.raiseSlot.obj (balancedSlots e))
      (duoLabel (duoLabel v e)) (line e)
  dual (e c) :
    p.splitSlots.EquivalentShift (p.splitTensor.obj (line e c) (line (!e) c)) p.splitSlotsVac 0

def InvariantDivisor.dualWeightObjects {t : TranslationAction p} (a : InvariantDivisor t)
    (h : p.LocalScalars) :
    DualWeightObjects (a.translationWeights h) firstSlope where
  balancedSlots := a.object
  line := a.weightSummand h
  realizesWeights e := {
    hasWeight := by
      rw [duoLabel_ax]
      intro c
      cases c <;> exact a.colors h e _
    occurs := a.occurs h e
    generatedBy := a.both h e }
  dual := a.pair h

namespace DualWeightObjects
variable {w : TranslationWeights p} {v} (d : DualWeightObjects w v)

abbrev splitObject (e) := p.raiseSlot.obj (d.balancedSlots e)

abbrev raw (e) := (d.balancedSlots e).val

def shiftUnit (e c : Bool) : p.ShiftClassesˣ :=
  p.shiftClassUnit _ _ (d.dual e c) (by simpa using d.dual (!e) c)

lemma unit (e c) : IsUnit (p.shiftClass (d.line e c)) := (d.shiftUnit e c).isUnit

lemma balancedUnit (e) :
    p.balancedSlots.GeneratedByOne p.balancedUnit (p.balancedTensor.obj (d.balancedSlots e)
        (d.balancedSlots (!e))) 0 := by
  apply p.slotDiscriminant.descendGeneratedByOne
  rw [← p.tensor_enter]
  exact (d.dual e true).symm_zero.1.transL
    (p.splitTensor.generatedByOne₀ ((d.realizesWeights e).occurs _) ((d.realizesWeights _).occurs _))

lemma overhang (e) : p.slots.RetractOfCopies p.slotUnit (p.tensor.obj₂ (d.raw e) (d.raw (!e))) 0 :=
  (d.balancedUnit e).map (p.slots.gradedRestrictionIn _)

def turned {l : TorusMatrix} (pos : l.det = 1) {u} (g : transform l v = u) :
    DualWeightObjects w u where
  balancedSlots e := (p.balancedTurn l).obj (d.balancedSlots e)
  line e c := (p.changeBasis l).obj (d.line e c)
  realizesWeights e := by
    rw [← g, ← p.changeBasis_enter, duoLabel_move,
      show duoLabel (transform l (duoLabel v e)) =
        (fun c => transform l (duoLabel (duoLabel v e) c)) from funext (duoLabel_move _ _)]
    exact (d.realizesWeights e).changeBasis pos
  dual e c :=
    ((p.changeBasis_tensor pos).equivalentShift ..).symm_zero.transL
      (((d.dual e c).map (p.changeBasis l)).transL (p.changeBasis_vac l))

end DualWeightObjects

end SlotActions

end

end OAI.Geometry.ExoticSphere
