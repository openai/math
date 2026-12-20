module
public import OAI.NumberTheory.EllipticRank.Gate.Cash.Pi

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Deck)
open Gems

variable {t : Theater} {r s : Shard}
variable {R : Inv.Roll}

namespace Receipt
open scoped BigOperators

variable {J : Type} [Fintype J]

/-- Supply class: binary grade costing asks only for flatness of near-optimizers
of lots from this class. -/
structure Series (P : Receipt t r R → Prop) : Prop where
  basic (a) : P a → a.src.vol ≤ t.I.H
  flat {J : Type} [Fintype J] (q : J → Receipt t r R)
    (len : Fintype.card J ≤ t.I.H) (good : ∀ j, P (q j))
    {s : Shard} (u : Shard.Lift r s) :
    ∀ x, (pi fun j => (q j).lift u).Near x → x.Flat

variable {P : Receipt t r R → Prop} (h : Series P) (C : t.Rolling)
variable (q : J → Receipt t r R)

include h in
lemma Series.small_lot (len : Fintype.card J ≤ t.I.H) (good : ∀ j, P (q j)) :
    (pi q).src.vol ≤ t.I.H ^ 2 := by
  rw [pi_vol]
  apply (Finset.sum_le_sum (fun j _ => h.basic (q j) (good j))).trans
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,sq]
  exact mul_le_mul_of_nonneg_right len (by gpay t)

include C in
lemma champion_pi :
    ∃ (s : Shard) (u : Shard.Lift r s) (x : _),
      (pi fun j => (q j).lift u).Near x ∧
      (pi q).award ≤ (pi fun j => (q j).lift u).merit x + t.I.dust^64 := by
  obtain ⟨s,u,e⟩ := (pi q).champion C
  rw [pi_lift] at e
  exact ⟨s,u,e⟩

lemma len_sub (len : Fintype.card J ≤ t.I.H) (p : J → Prop) [DecidablePred p] :
    Fintype.card (Subtype p) ≤ t.I.H :=
  (Nat.cast_le.mpr (Fintype.card_subtype_le p)).trans len

include h C in
/-- Binary split: since bounding award, can choose a near
winner after shard lift, so flatness available. -/
lemma Series.binary (len : Fintype.card J ≤ t.I.H) (good : ∀ j, P (q j))
    (p : J → Prop) [DecidablePred p] :
    (pi q).award ≤ (pi fun j : Subtype p => q j.val).award +
      (pi fun j : {j // ¬p j} => q j.val).award + t.I.fee (pi q).src.vol / t.I.G := by
  obtain ⟨s,u,x,n,a⟩ := champion_pi C q
  let m j := (q j).lift u
  have small (w : J → Prop) [DecidablePred w] :
      (pi fun j : Subtype w => m j.val).src.vol ≤ t.I.H^2 :=
    h.small_lot (fun j => q j.val) (len_sub len w) (fun j => good j.val)
  have le (w : J → Prop) [DecidablePred w] :
      (pi fun j : Subtype w => m j.val).award ≤ (pi fun j : Subtype w => q j.val).award := by
    rw [← pi_lift (fun j : Subtype w => q j.val)]
    exact award_lift _ C _
  exact a.trans ((add_le_add_left ((pi m).merit_le_score x) _).trans
    (((compatible m p).split C (h.flat q len good u x n) (small _) (small _)).trans
      (add_le_add_left (add_le_add (le _) (le _)) _)))

include h C in
lemma Series.single [Subsingleton J] (good : ∀ j, P (q j)) (j : J) :
    (pi q).award ≤ (q j).award + t.I.fee (pi q).src.vol / t.I.G := by
  obtain ⟨s,u,x,_,a⟩ := champion_pi C q
  let m i := (q i).lift u
  have small : (m j).src.vol ≤ t.I.H^2 := (h.basic _ (good j)).trans (by gpay t)
  exact a.trans ((add_le_add_left ((pi m).merit_le_score x) _).trans
    (((spot m j).leaf x C small (spot_noise m j) (spot_inj m j)).trans
      (add_le_add_left ((q j).award_lift C u) _)))

lemma lot_fee [Nonempty J] :
    t.I.fee (pi q).src.vol / t.I.G ≤ ∑ j, t.I.fee (q j).src.vol / t.I.G := by
  rw [pi_vol,← Finset.sum_div]
  unfold Inv.Scale.fee
  rw [Finset.sum_add_distrib,← Finset.sum_div,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  gpay t [show (1 : ℝ) ≤ Fintype.card J by exact_mod_cast Fintype.card_pos,
    show 0 ≤ ∑ j, (q j).src.vol from Finset.sum_nonneg (fun _ _ => Shape.vol_nonneg _)]

include C in
lemma void [IsEmpty J] (m : ℝ) :
    (pi q).award ≤ ∑ j, ((q j).award + m * (t.I.fee (q j).src.vol / t.I.G)) := by
  apply (award_upper _ C).trans
  rw [pi_vol]
  simp

include C h in
/-- Balanced tree bound charging each leaf at each level. -/
lemma Series.depth (len : Fintype.card J ≤ t.I.H) (good : ∀ j, P (q j))
    (d : ℕ) (wide : Fintype.card J ≤ 2^d) :
    (pi q).award ≤ ∑ j, ((q j).award + ((d:ℝ)+1) * (t.I.fee (q j).src.vol / t.I.G)) := by
  classical
  induction d generalizing J with
  | zero =>
    rcases isEmpty_or_nonempty J with e|j
    · exact void C q _
    rw [pow_zero,Fintype.card_le_one_iff_subsingleton] at wide
    have : Unique J := ⟨⟨j.some⟩,fun _ => Subsingleton.elim ..⟩
    have h := h.single C q good default
    rw [pi_vol] at h
    simpa only [Fintype.sum_unique,Nat.cast_zero,zero_add,one_mul] using h
  | succ d ih =>
    rcases isEmpty_or_nonempty J with e|e
    · exact void C q _
    obtain ⟨s,_,hs⟩ := Finset.exists_subset_card_eq (show
      min (2^d) (Fintype.card J) ≤ Finset.univ.card (α := J) by simp)
    obtain ⟨p,np⟩ : ∃ p : J → Prop, Nat.card (Subtype p) = min (2^d) (Fintype.card J) :=
      ⟨(· ∈ s), (Nat.card_eq_fintype_card (α := ↥s)).trans ((Fintype.card_coe s).trans hs)⟩
    have n := (Nat.card_eq_fintype_card (α := Subtype p)).symm.trans np
    have l : Fintype.card (Subtype p) ≤ 2^d := n.trans_le (min_le_left ..)
    have r' : Fintype.card {j // ¬p j} ≤ 2^d := by
      rw [Fintype.card_subtype_compl,n]
      rw [pow_succ] at wide
      omega
    apply (h.binary C q len good p).trans
    apply (add_le_add (add_le_add
      (ih _ (len_sub len p) (fun j => good j.val) l)
      (ih _ (len_sub len (fun j => ¬p j)) (fun j => good j.val) r'))
      (lot_fee q)).trans
    let f (j : J) := (q j).award + ((d:ℝ)+1) * (t.I.fee (q j).src.vol / t.I.G)
    rw [Fintype.sum_subtype_add_sum_subtype p f,← Finset.sum_add_distrib]
    exact le_of_eq (Finset.sum_congr rfl (fun j _ => by dsimp [f]; push_cast; ring))

lemma len_depth (len : Fintype.card J ≤ t.I.H) :
    Fintype.card J ≤ 2^(t.I.J^5) := by
  have h : Fintype.card J ≤ t.I.M ^ (t.I.J^4) := by
    unfold Inv.Scale.H at len
    exact_mod_cast len
  apply (h.trans (Nat.pow_le_pow_left t.I.M_le _)).trans
  rw [← pow_mul,pow_succ' t.I.J 4]

include C h in
/-- Tensorization. -/
theorem Series.tensor (len : Fintype.card J ≤ t.I.H) (good : ∀ j, P (q j)) (x) :
    (pi q).score x ≤ ∑ j, ((q j).award + t.I.fee (q j).src.vol) := by
  rcases isEmpty_or_nonempty J with e|e
  · apply ((pi q).score_le C x).trans
    rw [pi_vol]
    simpa using x.ht_nn
  have dust : t.I.dust^5 ≤ ∑ _ : J, t.I.dust^5 := by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    gpay t [show (1 : ℝ) ≤ Fintype.card J by exact_mod_cast Fintype.card_pos]
  apply ((pi q).score_award C (h.small_lot q len good) x).trans
  apply (add_le_add (h.depth C q len good _ (len_depth len)) dust).trans
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [add_assoc]
  apply add_le_add le_rfl
  gpay t [t.I.large,t.I.J_le,t.I.l_le,(q j).src.vol_nonneg]
