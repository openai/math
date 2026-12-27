module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.EdgeKit.KitCompletion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PhaseActions
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.TestWindow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.TestObj
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingControl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.EdgeProfile.Bounds

/-!
# System of edge kits on tests of the bare scalar sheaf

The edge kit acts on slots (and edge completions) at an arbitrary
exact Ab-valued test of the bare scalar sheaf. Here we package such
kits and their compatibility across tests.

The concrete system comes in `OAI/NumberTheory/BirchSwinnertonDyer/BSD/P2/Realization/Concrete.lean`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD BSD.SharedCat _root_.CategoryTheory CategoryTheory Limits
open _root_.MeasureTheory MeasureTheory Filter
open scoped BSD.SharedCat.Cut

namespace BSD.P3
open Patch Patch.Space P2

section
variable {I : Type} (p : Nat.Primes) (i : I)

/-- Duration cut of physical length `a`. -/
def Duration.phys : NNReal →+o Cut (Duration p) where
  toFun a := ⟨Duration.const p a, _root_.map_nonneg _ a.coe_nonneg⟩
  map_zero' := Subtype.ext (_root_.map_zero _)
  map_add' a b := Subtype.ext (map_add _ a.val b.val)
  monotone' _ _ h := (Duration.const p).monotone' h

@[simp] lemma Duration.coe_phys (a : NNReal) :
    (phys p a).val = const p a := rfl

/-- Pin of physical length `a`. -/
def physPin : NNReal →+o Cut (Twist I (RefinedPole p) Seam) :=
  (durationPin i).comp (Duration.phys p)

lemma physPin_apply (a) :
    physPin p i a = durationPin i (Duration.phys p a) := rfl

@[simp] lemma coe_physPin (a) :
    (physPin p i a).val = Twist.unary i (RefinedPole.ofDuration (Duration.const p a)) := rfl

end

universe u v w
open QSlot (Nil Live Killed inc)

variable {I C : Type} [Preorder C] {i j : I} {p : Nat.Primes} {n : ℕ}
variable {D : Type v} [Category.{w} D] [Abelian D]

section
variable {T : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {F : T ⥤ C ⥤ D} {cx cy : Cut T}
  {x : PhInt p n →+* TowerEnd F [cx]} {y : PhInt p n →+* TowerEnd F [cy]}
  {edge : Cut Seam → Cut T} {wx wy : NNReal → Cut T}
variable (r : D ⥤ AddCommGrpCat.{u}) [PreservesFiniteLimits r]

lemma Patch.test_nil {a : Cut T} (h : QSlot.Nil F a) : (test F r).IsNil a :=
  let ⟨k,hk⟩ := h
  ⟨k,test_shift_zero _ _ _ hk⟩

lemma Patch.test_eligible {h : EdgeProfile p} {s : Set (PhasePair p)}
    {E : Cut Seam} (m : MeasurableSet s) (hc : E.val.Compact)
    (hk : Killed F (edge E)) (hv : h.Covers E s) : Eligible edge (test F r) h s :=
  ⟨m,E,hc,test_shift_zero _ _ _ hk,hv⟩

variable {r} [PreservesFiniteColimits r] [r.Additive]

/-- Operations on a QSlot at this test. -/
abbrev Patch.EdgeKit.atTest
    (K : EdgeKit edge wx wy (testWAct x r) (testWAct y r)) {ps}
    (l : Live F [cx, cy] ps) :=
  K.atSlot (test_isSlot F r ps)
    (test_nil _ (l _ List.mem_cons_self)) (test_nil _ (l _ (List.mem_cons_of_mem _ List.mem_cons_self)))

end

namespace PhaseActions

variable {F : Twist I (RefinedPole p) Seam ⥤ C ⥤ D}

/-- System of edge kits on tests of the refined bare scalar sheaf.
Projection is given by phase-pair action; each ring operator on
QSlots is induced by a degree zero Sat endomorphism. -/
structure EdgeSystem (A : PhaseActions p n F) (hij : i ≠ j) where
  kit (r : D ⥤ AddCommGrpCat.{u}) [PreservesFiniteLimits r]
      [PreservesFiniteColimits r] [r.Additive] :
    EdgeKit (seamCut i j) (physPin p i) (physPin p j)
      (testWAct (A.act i) r) (testWAct (A.act j) r)
  proj_eq (r : D ⥤ AddCommGrpCat.{u}) [PreservesFiniteLimits r]
      [PreservesFiniteColimits r] [r.Additive] {ps}
      (l : Live F [expPin p i 1, expPin p j 1] ps) (s : Set (PhasePair p)) :
    ((kit r).atTest l).proj s =
      testNat (TowerEnd.slot ps l (A.pair hij s)) r
  act_exists {ps} (l : Live F [expPin p i 1, expPin p j 1] ps)
      {E : Cut Seam} {h : EdgeProfile p} {s : Set (PhasePair p)}
      (m : MeasurableSet s) (hc : E.val.Compact)
      (hk : Killed (QSlot F ps) (seamCut i j E)) (hv : h.Covers E s) (a : h.R) :
    ∃ f : End (QSlot F ps), ∀ (r : D ⥤ AddCommGrpCat.{u}) [PreservesFiniteLimits r]
      [PreservesFiniteColimits r] [r.Additive],
      ((kit r).atTest l).act (test_eligible r m hc hk hv) a = testNat f r

end PhaseActions

namespace Patch.EdgeOps
variable {T : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {edge : Cut Seam → Cut T} {wx wy : NNReal → Cut T}
variable {Y : Space C T} {x y : PhInt p n →+* Map Y Y}
  {O : EdgeOps edge x y}

lemma proj_zero_of_covers (O : EdgeOps edge x y)
    {s : Set (PhasePair p)} (m : MeasurableSet s)
    (E : Cut Seam) (hc : E.val.Compact) (hk : Y.shift (edge E) = 0)
    (hv : (0 : EdgeProfile p).Covers E s) :
    O.proj s = 0 := by
  have h : Eligible edge Y (0 : EdgeProfile p) s := ⟨m,E,hc,hk,hv⟩
  rw [← O.act_one h, EdgeProfile.subsingleton_zero.allEq 1 0, map_zero]

lemma Rules.killed_of_heavy (r : O.Rules wx wy)
    (a b : NNReal) (ha : Y.shift (wx a) = 0) (hb : Y.shift (wy b) = 0)
    (E : Cut Seam) (hc : E.val.Compact) (hk : Y.shift (edge E) = 0)
    (E' : Cut Seam) (hc' : E'.val.Compact)
    (h : ∀ᵐ z : PhasePair p,
      (∃ w, E.val.density z w ≠ 0) → HeavyEdge E' a b z) :
    Y.shift (edge E') = 0 := by
  have hm := (0 : EdgeProfile p).measurableSet_overSet E
  have hv := (0 : EdgeProfile p).covers_overSet E
  have hz := O.proj_zero_of_covers hm E hc hk hv
  have hh := r.heavy E' hc' a b ha hb hm.compl (by
    filter_upwards [h] with z hz hnot
    apply hz
    by_contra! H
    exact hnot (fun w => (H w).le))
  rwa [Events.compl _ hm, hz, sub_zero, one_mul] at hh

end Patch.EdgeOps

namespace PhaseActions.EdgeSystem

variable {P : Type*} [Category.{u} P] [Preadditive P]
variable {F : Twist I (RefinedPole p) Seam ⥤ C ⥤ Obj P}
variable {A : PhaseActions p n F} {hij : i ≠ j}
variable (K : EdgeSystem.{u} A hij)
include K

lemma heavy {ps} (l : Live F [expPin p i 1, expPin p j 1] ps)
    (a b : NNReal) (ha : Killed (QSlot F ps) (physPin p i a))
    (hb : Killed (QSlot F ps) (physPin p j b))
    (E : Cut Seam) (hc : E.val.Compact)
    {s : Set (PhasePair p)} (m : MeasurableSet s)
    (h : ∀ᵐ z : PhasePair p, z ∈ s → HeavyEdge E a b z) (d) :
    inc (QSlot F ps) (seamCut i j E) d ≫
      (TowerEnd.slot ps l (A.pair hij s)).app d = 0 := by
  have e : ((Sat.id (QSlot F ps)).relax (seamCut (P := RefinedPole p) i j E).2).append
      (TowerEnd.slot ps l (A.pair hij s)) = 0 := by
    apply testMap_ext
    intro r
    rw [testMap_zero, testMap_append, testMap_inc, ← K.proj_eq]
    exact ((K.kit (Obj.eval r)).rules _ _ _).heavy E hc a b
      (test_shift_zero _ _ _ ha) (test_shift_zero _ _ _ hb) m h
  exact congrArg (fun f => f.app (d - (seamCut i j E).val) d (sub_add_cancel _ _).le) e

lemma killed_of_heavy {ps}
    (a b : NNReal) (ha : Killed (QSlot F ps) (physPin p i a))
    (hb : Killed (QSlot F ps) (physPin p j b))
    (E : Cut Seam) (hc : E.val.Compact) (hk : Killed (QSlot F ps) (seamCut i j E))
    (E' : Cut Seam) (hc' : E'.val.Compact)
    (h : ∀ᵐ z : PhasePair p,
      (∃ w, E.val.density z w ≠ 0) → HeavyEdge E' a b z) :
    Killed (QSlot F ps) (seamCut i j E') := by
  rw [killed_iff_test]
  intro r
  have la := live_expPin _ i (Duration.phys p a) ha
  have lb := live_expPin _ j (Duration.phys p b) hb
  have v := (K.kit (Obj.eval r)).rules (test_isSlot _ _ ps)
    (test_nil _ (la _ List.mem_cons_self)) (test_nil _ (lb _ List.mem_cons_self))
  exact v.killed_of_heavy a b (test_shift_zero _ _ _ ha) (test_shift_zero _ _ _ hb)
    E hc (test_shift_zero _ _ _ hk) E' hc' h

end PhaseActions.EdgeSystem
end BSD.P3

end OAI.NumberTheory.BirchSwinnertonDyer
