module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Dawn
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Bids

import OAI.NumberTheory.Langlands.BlochKato.TP.DC.Diagram

/-!
# Piercing a dawn by a pencil
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX

open Function Studio Scale Studio.Fabric DC

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [Stabilizers K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
  [HasContact K]
variable {I : Batch} {E : Point}


open Finsupp (single)
open HB (cubeFee natScale)
open scoped Studio.RowGrowth Studio.Slices

variable [ForestTheorem] {p : Panel K} {d : HD I K} {x y : ℕ}
variable {R : Type} [Ring R] {F : Fabric R (HD I K)}
variable {π : I.Blocks} {G : HS I K}

namespace Dawn

local notation "T" => (seam x y G : HD I K)
local notation "B" => p.bed I
local notation "W" => Bed.w (p.bed I)

variable (u : p.Use F)

include u

omit [ForestTheorem] in
private theorem pure (h : Dawn p d x) : (F.slot ∅ d).Pure 1 := by
  refine pure_iff.mpr ⟨u.loom.rect_lower rfl h.rect (neg_nonneg.mp h.cold),?_⟩
  rw [← ((F.rf ∅ d).quasi_of_bijective (F.rf_empty_bij _)).atMost_iff]
  have : (p.bed I).Hot ((({x} : Finset ℕ) : Set ℕ))ᶜ d := by
    refine ⟨0,⟨le_rfl,fun _ _ => ?_⟩,fun i hi => ?_⟩
    · simpa [h.rect] using u.loom.ok.free
    · rw [Bed.due_zero]
      exact h.high i (by simpa [eq_comm] using hi)
  simpa using u.loom.upper {x} this

variable (ne : x ≠ y) (g : Pencil π p.P G)
include ne g
local notation "α" => (cubeFee ^ 2 * natScale : HB I)
local notation "β" => (natScale ^ 99 : HB I)

omit u ne g [ForestTheorem] in
private theorem rebate {m : HB I} (h : Enough m) : m ≤ β :=
  (h.trans_pico (pico_via_mul fun _ => by row_growth [])).le

private theorem plus (h : Dawn p d y) (deep : α ≤ W d x) :
    (F.slot ∅ (d+T)).Pure 0 := by
  apply (u.loom.pos.slot _ _).pure
  have fee (i) (_ : i ∉ (∅ : Finset ℕ)) :
      (p.bed I).rug i + (single x α + single y (-β)) i ≤ W d i := by
    change 0 + _ ≤ _
    by_cases hx : x = i
    · subst i; simpa [Finsupp.single_apply,ne.symm] using deep
    by_cases hy : y = i
    · subst i
      simpa [Finsupp.single_apply,hx] using neg_le.mp (rebate h.enough)
    simpa [Finsupp.single_apply,hx,hy] using h.high i hy
  have tab := (Tab.free u.loom.ok ne g.bid).upper_add u.loom.bounds d h.rect ∅ .rfl fee
  simpa using tab

private theorem minus (h : Dawn p d x) (deep : α ≤ -(W d x)) :
    (F.slot ∅ (d-T)).Pure 2 := by
  rw [sub_eq_add_neg, ← map_neg]
  let s : Finset ℕ := {x,y}
  have count : (s.card : ℤ) = 2 := by simp [s,ne]
  apply pure_iff.mpr
  constructor
  · apply (Tab.free u.loom.ok ne (g.bid (hot := false))).lower_add u.loom.bounds d h.rect s .rfl 2
    · simp [count]
    · intro i hi
      change 0 + _ ≤ _
      simp only [s,Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl|rfl
      · simpa [Finsupp.single_apply,ne.symm] using deep
      · simpa [Finsupp.single_apply,ne] using rebate (h.low _)
  · have bid : Bid B true (s : Set ℕ)ᶜ x y (-G)
        (-((p.bed I).mass (-G))) (-((p.bed I).mass (turn (-G)))) :=
      ⟨0,0,le_rfl,le_rfl,fun hx => absurd (by simp [s]) hx,by simp,by simp⟩
    rw [← count]
    apply (Tab.free u.loom.ok ne bid).upper_add u.loom.bounds d h.rect s .rfl
    intro i hi
    change 0 + _ ≤ _
    simp [s] at hi
    simpa [Finsupp.single_apply,(Ne.symm hi.1),(Ne.symm hi.2)] using h.high i (Ne.symm hi.1)

omit u ne g [ForestTheorem] in
private theorem stamp_bound (n : ℕ) :
    α + (n : HB I)*cubeFee ≤ slack := by
  unfold slack
  row_growth []

variable (S : Finset (Place ℚ))
local notation "k" => (HP.stamp S cubeFee : HP I K)
local notation "r" => mark x k

omit u ne g [ForestTheorem] [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
theorem stamp_le :
    0 ≤ HP.width k ∧ HP.width k ≤ slack ∧ α + HP.width k ≤ slack := by
  rw [HP.width_stamp]
  have nn : 0 ≤ α := mul_nonneg (pow_nonneg HB.cubeFee_nonneg _) HB.natScale_nonneg
  exact ⟨mul_nonneg (by positivity) HB.cubeFee_nonneg,
    (le_add_of_nonneg_left nn).trans (stamp_bound _), stamp_bound _⟩

/-- Gen concentration. -/
theorem pallet (h : Dawn p d y) (ge : slack ≤ W d x) :
    (F.slot {T} (d-r+T)).Pure 0 := by
  obtain ⟨hw,le,a⟩ := stamp_le (I := I) (K := K) S
  have z := h.sub ne.symm hw (le.trans ge)
  have zv := z.plus u ne g (by simpa [Bed.w_sub] using le_sub_iff_add_le.mpr (a.trans ge))
  have mon := (F.monic_empty (seam_nonneg g.nonneg : 0 ≤ T))
  rw [show ({T} : Set _) = insert T ∅ by simp]
  exact fun i hi => (mon.pierce.add _).short.van_right i (zv i hi) (z.pure u _ (by omega))

/-- Detector concentration. -/
theorem post (h : Dawn p d x) (ge : slack ≤ -(W d x)) :
    (F.slot {T} (d+r)).Pure 1 := by
  obtain ⟨hw,le,a⟩ := stamp_le (I := I) (K := K) S
  have z := h.add hw (le.trans ge)
  have zv := z.minus u ne g (by simpa [Bed.w_add,← neg_add'] using le_sub_iff_add_le.mpr (a.trans ge))
  have mon := (F.monic_empty (seam_nonneg g.nonneg : 0 ≤ T))
  rw [show ({T} : Set _) = insert T ∅ by simp]
  exact fun i hi => (mon.short _).van_right i (z.pure u i hi) (zv _ (by omega))

end Dawn
end OAI.NumberTheory.Langlands.BlochKato.TP.CX
