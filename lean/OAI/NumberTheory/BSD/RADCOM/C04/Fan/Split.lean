module
public import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Defs
public import Mathlib.Order.ModularLattice

/-!
# Cuts split by a binary partition in a modular lattice

Attempts to distribute meets over joins one at a time are tedious; it's
cleaner to use both halves x,y of the partition, giving a sublattice
of cuts that split (`SplitsAt x y`). Meets and joins of such cuts work
componentwise; x and y belong; either distributes with any two cuts there.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open OrderDual Set

variable {L ι : Type*} [Lattice L] {lo hi x y u v : L}

namespace IsComplOn

variable (h : IsComplOn lo hi x y)
include h

theorem symm : IsComplOn lo hi y x :=
  ⟨(inf_comm ..).trans h.inf, (sup_comm ..).trans h.sup⟩

theorem dual : IsComplOn (toDual hi) (toDual lo) (toDual x) (toDual y) :=
  ⟨h.sup,h.inf⟩

theorem left : x ∈ Icc lo hi :=
  ⟨h.inf.ge.trans inf_le_left, le_sup_left.trans h.sup.le⟩

theorem right : y ∈ Icc lo hi := h.symm.left

theorem le : lo ≤ hi := h.left.1.trans h.left.2

theorem splits (hu : u ∈ Icc lo hi) (hs : u ≤ u ⊓ x ⊔ u ⊓ y) : SplitsAt x y u :=
  ⟨h.inf.le.trans hu.1, hu.2.trans h.sup.ge, (sup_le inf_le_left inf_le_left).antisymm hs⟩

theorem splits_lo : SplitsAt x y lo :=
  h.splits (left_mem_Icc.mpr h.le)
    ((le_inf le_rfl h.left.1).trans le_sup_left)

theorem splits_hi : SplitsAt x y hi :=
  h.splits (right_mem_Icc.mpr h.le)
    (h.sup.ge.trans (sup_le_sup (le_inf h.left.2 le_rfl) (le_inf h.right.2 le_rfl)))

end IsComplOn

namespace SplitsAt

theorem mk' (hl : x ⊓ y ≤ u) (h : u ≤ u ⊓ x ⊔ u ⊓ y) : SplitsAt x y u :=
  ⟨hl, h.trans (sup_le_sup inf_le_right inf_le_right),
    (sup_le inf_le_left inf_le_left).antisymm h⟩

theorem of_le_left (hl : x ⊓ y ≤ u) (hx : u ≤ x) : SplitsAt x y u :=
  mk' hl ((le_inf le_rfl hx).trans le_sup_left)

theorem of_le_right (hl : x ⊓ y ≤ u) (hy : u ≤ y) : SplitsAt x y u :=
  mk' hl ((le_inf le_rfl hy).trans le_sup_right)

theorem left (x y : L) : SplitsAt x y x := of_le_left inf_le_left le_rfl

theorem right (x y : L) : SplitsAt x y y := of_le_right inf_le_right le_rfl

section
variable (h : SplitsAt x y u)
include h

theorem symm : SplitsAt y x u :=
  mk' ((inf_comm ..).le.trans h.lower) (h.sup.ge.trans (sup_comm ..).le)

theorem mem (c : IsComplOn lo hi x y) : u ∈ Icc lo hi :=
  ⟨c.inf.ge.trans h.lower, h.upper.trans c.sup.le⟩

theorem le (hx : u ⊓ x ≤ v) (hy : u ⊓ y ≤ v) : u ≤ v :=
  h.sup.ge.trans (sup_le hx hy)

theorem join (g : SplitsAt x y v) : SplitsAt x y (u ⊔ v) :=
  mk' (h.lower.trans le_sup_left) (sup_le
    (h.sup.ge.trans (sup_le_sup
      (inf_le_inf le_sup_left le_rfl) (inf_le_inf le_sup_left le_rfl)))
    (g.sup.ge.trans (sup_le_sup
      (inf_le_inf le_sup_right le_rfl) (inf_le_inf le_sup_right le_rfl))))

theorem sup_eq : u ⊔ y = u ⊓ x ⊔ y :=
  le_antisymm (sup_le (h.le le_sup_left (inf_le_right.trans le_sup_right)) le_sup_right)
    (sup_le_sup inf_le_left le_rfl)

theorem lower_compl : IsComplOn (x ⊓ y) u (u ⊓ x) (u ⊓ y) :=
  ⟨by rw [inf_inf_inf_comm, inf_idem, inf_eq_right.mpr h.lower], h.sup⟩

end

variable [IsModularLattice L] (h : SplitsAt x y u)
include h

theorem inf_eq : u ⊓ x = (u ⊔ y) ⊓ x := by
  rw [h.sup_eq, sup_inf_assoc_of_le _ inf_le_right, inf_comm y,
    sup_eq_left.mpr (le_inf h.lower inf_le_left)]

-- A raw asymmetric distributive identity (even if x ∩ y ≰ u).

omit h in
theorem raw_distrib (hu : u ⊓ x ⊔ u ⊓ y = u) :
    (u ⊔ x) ⊓ (u ⊔ y) = u ⊔ x ⊓ y := by
  have e : u ⊔ x = u ⊓ y ⊔ x :=
    le_antisymm
      (sup_le (hu.ge.trans (sup_le (inf_le_right.trans le_sup_right) le_sup_left)) le_sup_right)
      (sup_le_sup inf_le_left le_rfl)
  rw [inf_comm, sup_inf_assoc_of_le _ le_sup_left, inf_comm y, e,
    sup_inf_assoc_of_le _ inf_le_right, ← sup_assoc, sup_inf_self]

theorem inf : (u ⊔ x) ⊓ (u ⊔ y) = u := by
  rw [raw_distrib h.sup, sup_eq_left.mpr h.lower]

theorem dual : SplitsAt (toDual x) (toDual y) (toDual u) :=
  ⟨h.upper,h.lower,h.inf⟩

theorem meet (g : SplitsAt x y v) : SplitsAt x y (u ⊓ v) :=
  (h.dual.join g.dual).dual

theorem upper_compl : IsComplOn u (x ⊔ y) (u ⊔ x) (u ⊔ y) :=
  h.dual.lower_compl.dual

theorem ge (hx : v ≤ u ⊔ x) (hy : v ≤ u ⊔ y) : v ≤ u :=
  h.dual.le hx hy

omit h in
theorem of_left_le (hx : x ≤ u) (hh : u ≤ x ⊔ y) : SplitsAt x y u :=
  (of_le_left (L := Lᵒᵈ) hh hx).dual

omit h in
theorem of_right_le (hy : y ≤ u) (hh : u ≤ x ⊔ y) : SplitsAt x y u :=
  (of_le_right (L := Lᵒᵈ) hh hy).dual

theorem sup_inf (g : SplitsAt x y v) :
    (u ⊔ v) ⊓ x = u ⊓ x ⊔ v ⊓ x := by
  have e : u ⊔ v ⊔ y = (u ⊔ y) ⊔ (v ⊔ y) := by rw [sup_sup_sup_comm u y v y, sup_idem]
  rw [(h.join g).inf_eq, e,
    h.sup_eq, g.sup_eq, sup_sup_sup_comm, sup_idem,
    sup_inf_assoc_of_le _ (sup_le inf_le_right inf_le_right),
    inf_comm y, sup_eq_left.mpr ((le_inf h.lower inf_le_left).trans le_sup_left)]

theorem inf_sup (g : SplitsAt x y v) :
    (u ⊓ v) ⊔ x = (u ⊔ x) ⊓ (v ⊔ x) :=
  h.dual.sup_inf g.dual

theorem inf_sup_left (g : SplitsAt x y v) :
    u ⊓ (v ⊔ x) = u ⊓ v ⊔ u ⊓ x := by
  rw [inf_comm u x, ← sup_inf_assoc_of_le x (show u ⊓ v ≤ u from inf_le_left),
    h.inf_sup g, inf_right_comm, inf_eq_right.mpr (show u ≤ u ⊔ x from le_sup_left)]

theorem sup_inf_left (g : SplitsAt x y v) :
    u ⊔ v ⊓ x = (u ⊔ v) ⊓ (u ⊔ x) :=
  h.dual.inf_sup_left g.dual

-- Passing to lower/upper intervals

omit [IsModularLattice L] in
theorem meet_iff :
    SplitsAt (u ⊓ x) (u ⊓ y) v ↔ SplitsAt x y v ∧ v ≤ u := by
  constructor
  · intro g
    have hu := g.upper.trans h.sup.le
    refine ⟨mk' (h.lower_compl.inf.ge.trans g.lower) ?_, hu⟩
    exact g.sup.ge.trans (sup_le_sup
      (inf_le_inf le_rfl inf_le_right) (inf_le_inf le_rfl inf_le_right))
  · rintro ⟨g,hv⟩
    refine mk' (h.lower_compl.inf.le.trans g.lower) ?_
    rw [← inf_assoc, ← inf_assoc, inf_eq_left.mpr hv, g.sup]

theorem join_iff :
    SplitsAt (u ⊔ x) (u ⊔ y) v ↔ SplitsAt x y v ∧ u ≤ v :=
  ⟨fun g => let ⟨g',hu⟩ := h.dual.meet_iff.mp g.dual; ⟨g'.dual,hu⟩,
   fun ⟨g,hv⟩ => (h.dual.meet_iff.mpr ⟨g.dual,hv⟩).dual⟩

theorem fjoin_inf {S : Finset ι} {f : ι → L} (g : ∀ i ∈ S, SplitsAt x y (f i)) :
    fjoin u S f ⊓ x = fjoin (u ⊓ x) S (fun i => f i ⊓ x) :=
  map_fjoin_of_mem (· ⊓ x) (P := SplitsAt x y)
    (fun _ _ => sup_inf) (fun _ _ => join) h g

theorem fmeet_sup {S : Finset ι} {f : ι → L} (g : ∀ i ∈ S, SplitsAt x y (f i)) :
    fmeet u S f ⊔ x = fmeet (u ⊔ x) S (fun i => f i ⊔ x) :=
  map_fmeet_of_mem (· ⊔ x) (P := SplitsAt x y)
    (fun _ _ => inf_sup) (fun _ _ => meet) h g

end SplitsAt

namespace IsComplOn
variable (c : IsComplOn lo hi x y)
include c

theorem lower (h : SplitsAt x y u) : IsComplOn lo u (u ⊓ x) (u ⊓ y) :=
  c.inf ▸ h.lower_compl

theorem upper [IsModularLattice L] (h : SplitsAt x y u) : IsComplOn u hi (u ⊔ x) (u ⊔ y) :=
  c.sup ▸ h.upper_compl

end IsComplOn
end OAI.NumberTheory.BSD.RADCOM
