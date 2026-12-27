module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ProofGrowth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotStat.Transfer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Move
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.LocalLen.Nil
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Sliced

/-!
# Moves for the rig
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RR.Adapter

open CategoryTheory BSD.SharedCat SlotStat Finset Filter
open scoped Classical

variable {I P S : Type*} [Fintype I]
  [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P] [Mass P ℝ] [PoleSite P]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S] [Mass S ℝ]
  [Apart S] [Nulls S] [SeamSite S]
variable {C : Type*} [Category* C] [Abelian C] {R : ChDiagram (Twist I P S) C}
variable {ps qs : List (Cut (Twist I P S))} {i j : I} {t v lost : Finset I}
  {D : Twist I P S} {G : Rules (Twist I P S)}

local notation "T" => Twist I P S

-- Uniform blocks of assumptions in this proof.

def Key (R : ChDiagram T C) (ps : List (Cut T)) (i : I) (lost : Finset I) : Prop :=
  ∀ M : ℝ, ∃ δ, Move Twist.rectangleHom R ps δ ∧ M ≤ δ i ∧ ∀ j ∉ lost, 0 ≤ δ j

lemma key_mono {I P S : Type*} [Fintype I]
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P] [Mass P ℝ] [PoleSite P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S] [Mass S ℝ]
    [Apart S] [Nulls S] [SeamSite S]
    {C : Type*} [Category* C] [Abelian C] {R : ChDiagram (Twist I P S) C}
    {ps qs : List (Cut (Twist I P S))} {i : I} {lost : Finset I}
    (hp : ps.Subperm qs) (h : Key R ps i lost) :
    Key R qs i lost := fun M =>
  let ⟨_,m,hi,hj⟩ := h M
  ⟨_,m.subperm hp,hi,hj⟩

lemma unary_key (h : IsFrame 0 0 G R) (i : I) (p : Cut P) :
    Key R [unaryCut i p] i ∅ := fun M =>
  let ⟨_,m,hi,hj⟩ := (h.free_mark i p).gain M
  ⟨_,m,hi,fun j _ => hj j⟩

lemma discharge {I P S : Type*} [Fintype I]
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P] [Mass P ℝ] [PoleSite P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S] [Mass S ℝ]
    [Apart S] [Nulls S] [SeamSite S]
    {C : Type*} [Category* C] [Abelian C] {R : ChDiagram (Twist I P S) C}
    {ps : List (Cut (Twist I P S))} {i j : I}
    (_ne : i ≠ j) (hi : Key R ps i {j}) (hj : Key R ps j ∅) :
    Key R ps i ∅ := by
  intro M
  obtain ⟨δ,m,mi,hm⟩ := hi M
  obtain ⟨ε,n,nj,hn⟩ := hj (-δ j)
  simp only [notMem_empty, not_false_eq_true, forall_const] at hn
  refine ⟨_,m.add n, mi.trans (le_add_of_nonneg_right (hn i)),fun k _ => ?_⟩
  rcases eq_or_ne k j with rfl | ne
  · exact neg_le_iff_add_nonneg'.mp nj
  · exact add_nonneg (hm k (by simpa)) (hn k)

/-- Specialization of the edge move (as in `Sliced.allows`). -/
lemma key_of_turn (h : IsFrame 0 0 G R) (ne : i ≠ j) {r : Cut S}
    (t : HasTurn R i j r) :
    Key R [seamCut i j r] i {j} := by
  have h' : IsFrame 0 0 (fun a b g => Contact a b ∧ IsGuard R [a,b] g) R :=
    ⟨h.toInertia,h.cr,h.single,h.contact,fun e => h.contact e.1,fun e => e.2⟩
  intro M
  obtain ⟨_, _, _, _, g, g', ha, l, l'⟩ := t (max M 0)
  refine ⟨_,h'.move_edge ⟨.seam ne r _,g⟩ ⟨.seam ne r _,g'⟩ ha l l',
    by simp [ne],fun k hk => ?_⟩
  rw [Pi.sub_apply,unitVec_ne (show k ≠ j by simpa using hk),sub_zero]
  unfold unitVec
  split <;> simp

lemma clears {I P S : Type*} [Fintype I]
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P] [Mass P ℝ] [PoleSite P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S] [Mass S ℝ]
    [Apart S] [Nulls S] [SeamSite S]
    {C : Type*} [Category* C] [Abelian C] {R : ChDiagram (Twist I P S) C}
    {ps : List (Cut (Twist I P S))} {t v : Finset I}
    (h : Ticket (Key R) ps t v) (M : ℝ) :
    ∃ δ, Move Twist.rectangleHom R ps δ ∧ Clears t v M δ := by
  have pick (i) (hi : i ∈ v) :
      ∃ δ, Move Twist.rectangleHom R ps δ ∧ M ≤ δ i ∧
        ∀ j ∈ t ∪ v, 0 ≤ δ j :=
    let ⟨_,hd,hk⟩ := h.keys i hi
    let ⟨_,m,mi,hm⟩ := hk M
    ⟨_,m,mi,fun j hj => hm j (disjoint_left.mp hd hj)⟩
  choose! f m l z using pick
  refine ⟨_,Move.sum m,fun j hj => ?_,fun j hj => ?_⟩
  · rw [Finset.sum_apply]
    exact sum_nonneg fun i hi => z i hi j (mem_union_left _ hj)
  · rw [Finset.sum_apply]
    exact (l j hj).trans (single_le_sum (f := fun i => f i j)
      (fun i hi => z i hi j (mem_union_right _ hj)) hj)

variable (h : Inertia 0 0 R) (L : LocalLen C) (hc : Cheap S)
include h hc

lemma low (ht : Ticket (Key R) ps t v) (hw : Room (-D) t) :
    (L.slotStat R).Floor ps D t.card := by
  obtain ⟨M,hM⟩ := (hw.lower ht.avoids hc v).exists
  obtain ⟨δ,m,hm⟩ := clears ht M
  have floor := h.lower_move (D := D) (U := ↑(t ∪ v : Finset I)) m (hM.mono (by
    intro E he
    simpa [sub_eq_add_neg,add_comm] using (he δ hm).fits.neg))
  rw [Set.ncard_coe_finset, card_union_of_disjoint ht.disjoint, ht.size] at floor
  intro k hk
  exact L.zero ((CochainComplex.isGE_iff ..).mp floor k (by omega)).isZero_homology

lemma high (ht : Ticket (Key R) ps t v) (hw : Room D t) :
    (L.slotStat R).Ceil ps D (Fintype.card I - t.card - v.card) := by
  obtain ⟨M,hM⟩ := (hw.upper ht.avoids hc v).exists
  obtain ⟨δ,m,hm⟩ := clears ht M
  have top := h.upper_move (D := D) (U := ↑(t ∪ v : Finset I)) m
    (hM.mono fun _ he => by simpa using (he δ hm).fits)
  rw [Set.ncard_coe_finset, card_union_of_disjoint ht.disjoint, Nat.card_eq_fintype_card] at top
  intro k hk
  exact L.zero ((CochainComplex.isLE_iff ..).mp top k (by omega)).isZero_homology

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RR.Adapter
