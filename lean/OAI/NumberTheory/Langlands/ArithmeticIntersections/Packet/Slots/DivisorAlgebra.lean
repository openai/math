module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Divisor.DivisorOps

/-!
# The algebra of divisors
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Slots

open Langlands

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {S : Space}

/-- Algebra laws from which we derive standard instances. -/
class DivisorAlgebra (A : Slots G ι S) : Prop where
  exists_slot (F : MP G ι) :
    ∃ X : A.Divisor, X.deg = F.mass ∧ ∀ P, X P = A.slot P F
  strict : StrictMono (fun X : A.Divisor => X.deg)
  least (X : A.Divisor) (h : X.deg = 0) (Y : A.Divisor) : X ≤ Y
  isSum (X Y : A.Divisor) : X.IsSum Y (X + Y)
  comm (X Y : A.Divisor) : X + Y = Y + X
  assoc (X Y Z : A.Divisor) : (X + Y) + Z = X + (Y + Z)
  cancel (X Y Z : A.Divisor) : Y + X ≤ Z + X ↔ Y ≤ Z
  diff {X Y : A.Divisor} : X ≤ Y → ∃ Z, Y = X + Z
  meet (X Y : A.Divisor) : IsGLB {X, Y} (X ⊓ Y)

section

variable (A : Slots G ι S) [A.DivisorAlgebra]

/-- The divisor of a slot profile. -/
def slotDivisor (F : MP G ι) : A.Divisor :=
  (DivisorAlgebra.exists_slot (A := A) F).choose

@[simp] lemma deg_slotDivisor (F) : (A.slotDivisor F).deg = F.mass :=
  (DivisorAlgebra.exists_slot F).choose_spec.1

@[simp] lemma slotDivisor_apply (F P) : A.slotDivisor F P = A.slot P F :=
  (DivisorAlgebra.exists_slot F).choose_spec.2 P

end
namespace Divisor

variable {A : Slots G ι S} [A.DivisorAlgebra]

instance : Zero A.Divisor := ⟨A.slotDivisor 0⟩

lemma slotDivisor_zero : A.slotDivisor 0 = 0 := rfl

@[simp] lemma deg_zero : (0 : A.Divisor).deg = 0 := by
  rw [← slotDivisor_zero, deg_slotDivisor]
  simp [Finsupp.mass]

@[simp] lemma zero_apply (P) : (0 : A.Divisor) P = (A.obj P).lo := by
  rw [← slotDivisor_zero, slotDivisor_apply, slot_zero]

instance : OrderBot A.Divisor where
  bot := 0
  bot_le := DivisorAlgebra.least 0 deg_zero

lemma deg_strictMono : StrictMono (fun X : A.Divisor => X.deg) :=
  DivisorAlgebra.strict

@[simp] lemma deg_add (X Y : A.Divisor) : (X + Y).deg = X.deg + Y.deg :=
  (DivisorAlgebra.isSum X Y).deg

instance : AddCommSemigroup A.Divisor where
  add_assoc := DivisorAlgebra.assoc
  add_comm := DivisorAlgebra.comm

protected lemma add_zero' (X : A.Divisor) : X + 0 = X := by
  have h0 : (0 : A.Divisor) + 0 = 0 :=
    le_antisymm (DivisorAlgebra.least _ (by simp) _) bot_le
  have h : X + 0 + 0 = X + 0 := by rw [add_assoc, h0]
  exact le_antisymm ((DivisorAlgebra.cancel _ _ _).mp h.le)
    ((DivisorAlgebra.cancel _ _ _).mp h.ge)

instance : AddCommMonoid A.Divisor where
  nsmul := nsmulRec
  zero_add X := (add_comm _ _).trans (Divisor.add_zero' X)
  add_zero := Divisor.add_zero'

instance : IsOrderedCancelAddMonoid A.Divisor where
  add_le_add_left X Y h Z := (DivisorAlgebra.cancel Z X Y).mpr h
  le_of_add_le_add_left X Y Z := by
    rw [add_comm X Y, add_comm X Z]
    exact (DivisorAlgebra.cancel ..).mp

instance : CanonicallyOrderedAdd A.Divisor where
  exists_add_of_le := DivisorAlgebra.diff
  le_add_self _ _ := le_add_of_nonneg_left bot_le
  le_self_add _ _ := le_add_of_nonneg_right bot_le

instance : SemilatticeInf A.Divisor where
  inf := (· ⊓ ·)
  inf_le_left X Y := (DivisorAlgebra.meet X Y).1 (Set.mem_insert ..)
  inf_le_right X Y := (DivisorAlgebra.meet X Y).1 (Set.mem_insert_of_mem _ rfl)
  le_inf X Y Z h k := by
    apply (DivisorAlgebra.meet Y Z).2
    rintro _ (rfl | rfl)
    · exact h
    · exact k

variable (X Y Z : A.Divisor)

lemma add_inf : X + (Y ⊓ Z) = (X + Y) ⊓ (X + Z) := by
  obtain ⟨c, h⟩ := exists_add_of_le
    (show X ≤ (X + Y) ⊓ (X + Z) from le_inf le_self_add le_self_add)
  apply le_antisymm
  · exact le_inf ((add_le_add_iff_left X).mpr inf_le_left)
      ((add_le_add_iff_left X).mpr inf_le_right)
  · rw [h, add_le_add_iff_left, le_inf_iff, ← add_le_add_iff_left X (c := Y),
      ← add_le_add_iff_left X (c := Z), ← h]
    exact ⟨inf_le_left, inf_le_right⟩

lemma inf_add_sub : (X ⊓ Y) + (X - Y) = X :=
  (sub_spec (exists_add_of_le inf_le_left)).symm

instance : OrderedSub A.Divisor where
  tsub_le_iff_right X Y Z := by
    rw [← add_le_add_iff_left (X ⊓ Y), inf_add_sub,
      add_comm _ Z, add_inf, le_inf_iff]
    exact and_iff_right le_add_self

-- sup least via upper bound Y≤Z and add_inf across.
lemma sup_add_inf : (X ⊔ Y) + (X ⊓ Y) = X + Y := by
  change X + (Y - X) + _ = _
  rw [add_assoc, inf_comm X Y, add_comm _ (Y ⊓ X), inf_add_sub]

instance : Lattice A.Divisor where
  sup := (· ⊔ ·)
  le_sup_left X Y := show X ≤ X + (Y - X) from le_self_add
  le_sup_right X Y := by
    rw [← add_le_add_iff_right (X ⊓ Y)]
    rw [sup_add_inf, add_comm X Y, add_le_add_iff_left]
    exact inf_le_left
  sup_le X Y Z h k := by
    change X ⊔ Y ≤ Z
    rw [← add_le_add_iff_right (X ⊓ Y), sup_add_inf, add_inf, le_inf_iff]
    exact ⟨by rwa [add_comm X Y, add_le_add_iff_right], (add_le_add_iff_right _).mpr h⟩

omit [A.DivisorAlgebra] in
lemma sup_eq : X ⊔ Y = X + (Y - X) := rfl

instance : DistribLattice A.Divisor where
  le_sup_inf X Y Z := by
    rw [sup_eq, sup_eq, sup_eq, ← add_inf, add_le_add_iff_left]
    rw [← add_le_add_iff_left ((Y ⊓ Z) ⊓ X), inf_add_sub]
    apply le_inf
    · exact (add_le_add (inf_le_inf_right _ inf_le_left) inf_le_left).trans
        (inf_add_sub Y X).le
    · exact (add_le_add (inf_le_inf_right _ inf_le_right) inf_le_right).trans
        (inf_add_sub Z X).le

instance : Ranked A.Divisor where
  rk := deg
  rk_strictMono := deg_strictMono
  rk_sup_add_rk_inf X Y := by rw [← deg_add, ← deg_add, sup_add_inf]

lemma rk_eq_deg : rk X = X.deg := rfl

end Divisor

end Slots

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
