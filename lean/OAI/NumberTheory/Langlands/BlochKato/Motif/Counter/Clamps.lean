module

public import OAI.NumberTheory.Langlands.BlochKato.Motif.Counter.Basics
public import OAI.NumberTheory.Langlands.BlochKato.Motif.Counter.Stamp

/-!
# Comparisons with single active lanes

L are stacks and W are hoods.
Bound kernel rank from below via stacks ≤ cap kernels, from above
via hoods containing all but one cap kernel (rank ledger). Here
L, W, C, Y, X as local notation are *before* applying K.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Motif.Counter

open Analysis.Langlands

open ArithmeticIntersections.Packet

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {J : Type} {S : Space}

section
variable (M : Motif G (Cut S)) (A : Slots G J S) (Q : Chart G J) (p : Pack)

/-- One score on a lane, surrounded by all the other caps. -/
def high (l : M.ι) (j : (M.lane l).I) : Age G :=
  (M.cap - (M.lane l).cap) + (M.lane l).f j

/-- One lane alone. -/
def stack (l : M.ι) : Cut S :=
  mix (M.lane l) (fun j => edge A Q p ((M.lane l).f j))

/-- Only one lane active. -/
def hood (D : A.Divisor) (l : M.ι) : Cut S :=
  mix (M.lane l) (fun j => shelf A Q p D (high M l j))

end

lemma Valid.edge {M : Motif G (Cut S)} {f g} (hf : Valid M f) (hg : Valid M g) (e : f ≤ g)
    {A : Slots G J S} {Q} {p} : edge A Q p f ≤ edge A Q p g :=
  A.tri_mono _ _ (Age.toProfile_mono hf.compact hg.compact e)

namespace Desk

variable [LinearOrder J]
variable {T : Stage G J S} {k : J}
  {M : Motif G (Cut S)} {s : Set Wire} {Q : Chart G J} {H : Cut S}
  {D : T.slots.Divisor}
local notation "A" => T.slots
variable (h : Desk T k M s Q H D)
include h
variable {p : Pack}
local notation:max "X" p:max => M.square A (Pack.chart p) Q H
local notation:max "L" p:max => stack M A Q p
local notation:max "W" p:max => hood M A Q p D
local notation:max "Y" p:max => shelf A Q p D M.cap
local notation:max "C" p:max l:max => edge A Q p (Lane.cap (M.lane l))

lemma le_high (l j) : (M.lane l).f j ≤ high M l j :=
  le_add_of_nonneg_left (sub_nonneg.mpr (h.lane_cap l).le)

lemma top_high (l j) : Valid M (high M l j) :=
  h.valid ((h.lane l j).pos.trans (h.le_high l j))
    ((add_le_add le_rfl ((h.req.fits.lanes l).age_le j)).trans (sub_add_cancel ..).le)

lemma other_high {l m} (d : m ≠ l) (j) : (M.lane m).cap ≤ high M l j := by
  classical
  refine le_trans ?_ (le_add_of_nonneg_right (h.lane l j).pos)
  rw [Motif.cap, ← Finset.sum_erase_eq_sub (Finset.mem_univ l)]
  exact Finset.single_le_sum (fun l _ => (h.lane_cap l).pos)
    (Finset.mem_erase.mpr ⟨d, Finset.mem_univ m⟩)

lemma lower_cap (l) : L p l ≤ C p l :=
  mix_le (h.req.partition l) (fun j =>
    (h.lane l j).edge (h.lane_cap l) ((h.req.fits.lanes l).age_le j))

lemma cap_total_edge (l) : C p l ≤ Y p :=
  ((h.lane_cap l).edge h.cap (h.lane_cap l).le).trans le_sup_left

lemma square_total : X p ≤ Y p := by
  rw [h.square]
  exact sup_le ((row_mono p h.enc.below).trans le_sup_right)
    (Finset.sup_le fun l _ => (h.lower_cap l).trans (h.cap_total_edge l))

lemma lower_square (l) : L p l ≤ X p := by
  rw [h.square]
  exact le_sup_of_le_right (Finset.le_sup_of_le (Finset.mem_univ l) le_rfl)

lemma cap_hood (hp : Located s Q p) {l m} (d : m ≠ l) : C p m ≤ W p l :=
  le_mix (h.req.partition l) (h.sep_edge hp l _) fun j =>
    ((h.lane_cap m).edge (h.top_high l j) (h.other_high d j)).trans le_sup_left

lemma square_hood (hp : Located s Q p) (l) : X p ≤ W p l := by
  rw [h.square]
  apply sup_le
  · apply (row_mono p h.enc.below).trans
    refine le_mix (h.req.partition l)
      (h.sep₂ hp l (within_row p (D.supports Q))) (fun _ => le_sup_right)
  · refine Finset.sup_le fun m _ => ?_
    by_cases d : m = l
    · subst m
      exact mix_mono (fun j =>
        ((h.lane l j).edge (h.top_high l j) (h.le_high l j)).trans le_sup_left)
    · exact (h.lower_cap m).trans (h.cap_hood hp d)

variable (i : J) (z : Profile G)
local notation "K" => kern A Q i z
local notation "U" => pool M A Q i z
local notation "I" => box A Q

lemma lo_net : (I p).lo ≤ K p (X p) := by
  apply le_inf
  · rw [h.square]
    exact (h.base p).trans le_sup_left
  · rw [← row_lo h.scene.mds]
    exact row_mono _ (h.scene.mds.has_slot _ _).1

lemma pool_total : U p ≤ K p (Y p) :=
  sup_le ((h.lo_net i z).trans (inf_le_inf h.square_total le_rfl))
    (Finset.sup_le fun l _ => inf_le_inf (h.cap_total_edge l) le_rfl)

lemma clamp_below :
    (∑ l, (I p).size (K p (L p l))) - (∑ l, (I p).size (K p (C p l))) + (I p).size (U p) ≤
      (I p).size (K p (X p)) :=
  pin_below (I p) (fun l => inf_le_inf (h.lower_cap l) le_rfl)
    (h.lo_net i z) (fun l => inf_le_inf (h.lower_square l) le_rfl)

lemma clamp_above (hp : Located s Q p) :
    (I p).size (K p (X p)) ≤
      (I p).size (K p (Y p)) + ∑ l, ((I p).size (K p (W p l)) - (I p).size (U p)) :=
  pin_above (I p) (h.lo_net i z) (inf_le_inf h.square_total le_rfl)
    (fun l => inf_le_inf (h.cap_total_edge l) le_rfl)
    (fun l => inf_le_inf (h.square_hood hp l) le_rfl)
    (fun _ _ d => inf_le_inf (h.cap_hood hp d) le_rfl)

end Desk

end OAI.NumberTheory.Langlands.BlochKato.Motif.Counter
