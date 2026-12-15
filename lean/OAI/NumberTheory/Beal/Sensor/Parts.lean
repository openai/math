module

public import OAI.NumberTheory.Beal.Cut
public import OAI.NumberTheory.Beal.ProbeCalculus.Sector

/-!
# Partition associated to a cut

For reading on the subsector `J` of `I`, use the partition containing
`J` and the (up to two) complementary pieces.

-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open scoped Classical

namespace OAI.NumberTheory.Beal.Cut

open Cone

def cell (a b : ℝ) : Finset Sector :=
  if h : a < b then {⟨a,b,h⟩} else ∅

def parts (c : Cut) : Finset Sector :=
  insert c.J (cell c.I.lo c.J.lo ∪ cell c.J.hi c.I.hi)

theorem mem_cell {S : Sector} {a b : ℝ} :
    S ∈ cell a b ↔ S.lo = a ∧ S.hi = b := by
  unfold cell
  split
  · simp [Sector.ext_iff]
  · simp only [Finset.notMem_empty, false_iff]
    rintro ⟨rfl, rfl⟩
    exact ‹¬_› S.lt

variable (c : Cut)

theorem mem_parts_iff {S : Sector} : S ∈ c.parts ↔
    S = c.J ∨ S.lo = c.I.lo ∧ S.hi = c.J.lo ∨ S.lo = c.J.hi ∧ S.hi = c.I.hi := by
  simp only [parts, Finset.mem_insert, Finset.mem_union, mem_cell]

theorem mem_parts : c.J ∈ c.parts := (c.mem_parts_iff).mpr (.inl rfl)

theorem partition_parts : c.I.Partition c.parts := by
  obtain ⟨hl, hr⟩ := Sector.le_iff.mp c.le
  have hm := c.J.lt
  constructor
  · intro J hJ
    rw [c.mem_parts_iff] at hJ
    rw [Sector.le_iff]
    rcases hJ with rfl|⟨h,h'⟩|⟨h,h'⟩
    · exact ⟨hl,hr⟩
    · rw [h,h']; exact ⟨le_rfl,hm.le.trans hr⟩
    · rw [h,h']; exact ⟨hl.trans hm.le,le_rfl⟩
  · intro J hJ K hK hne
    rw [c.mem_parts_iff] at hJ hK
    unfold Sector.Apart
    rcases hJ with rfl|⟨h,h'⟩|⟨h,h'⟩ <;> rcases hK with rfl|⟨g,g'⟩|⟨g,g'⟩
    · exact (hne rfl).elim
    · exact .inr g'.le
    · exact .inl g.ge
    · exact .inl h'.le
    · exact (hne (Sector.ext (h.trans g.symm) (h'.trans g'.symm))).elim
    · exact .inl (h'.le.trans (hm.le.trans g.ge))
    · exact .inr h.ge
    · exact .inr (g'.le.trans (hm.le.trans h.ge))
    · exact (hne (Sector.ext (h.trans g.symm) (h'.trans g'.symm))).elim
  · rintro r ⟨hrl, hrr⟩
    rcases lt_or_ge r c.J.lo with h|h
    · exact ⟨⟨_, _, hrl.trans_lt h⟩,
        c.mem_parts_iff.mpr (.inr (.inl ⟨rfl,rfl⟩)), hrl, h.le⟩
    rcases lt_or_ge c.J.hi r with g|g
    · exact ⟨⟨_, _, g.trans_le hrr⟩,
        c.mem_parts_iff.mpr (.inr (.inr ⟨rfl,rfl⟩)), g.le, hrr⟩
    · exact ⟨_, c.mem_parts, h, g⟩

theorem cell_card_le (a b : ℝ) : (cell a b).card ≤ 1 := by
  unfold cell
  split <;> simp

theorem card_parts_le_three : c.parts.card ≤ 3 :=
  (Finset.card_insert_le ..).trans <| Nat.succ_le_succ <|
    (Finset.card_union_le ..).trans <| Nat.add_le_add (cell_card_le ..) (cell_card_le ..)

theorem parts_self (h : c.J = c.I) : c.parts = {c.I} := by
  simp [parts, h, cell]

end OAI.NumberTheory.Beal.Cut
