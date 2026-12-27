module

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.Shift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Sounder.Send
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.ContactDefs

/-!
# Clean contacts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Sounder

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open SharedCat P2 QSlot
open scoped ENNReal NNReal

variable {I P : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [HasOrdinary P]

local notation "T" => Twist I P Seam

variable [Finite I] [LinearOrder I]
variable [Apart P] [Mass P ℝ] [Controls P] [RefinesPole P]
variable {C A : Type*} [Category* C] [Category* A] [Abelian C] [Abelian A] [LengthInf A]
variable [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]

attribute [local instance] Abelian.hasFiniteBiproducts


variable {X : Sh I (Twist I P Seam) C} {Q : C ⥤ A} {c : ℝ} (S : Sounder X Q c)

variable {i j : I} (p : Nat.Primes) (ij : Twins i j) {E F G : Cut Seam}

include S ij in
lemma concentrated_contact (hE : E.val.Compact) (s : ℝ≥0) (d : T) :
    Concentrated (QSlot X (contactCuts p i j E s)) d :=
  S.deck.concentrated (Grid.held_contact p ij.ne ij.cases hE s) d

lemma len_contact (hE : E.val.Compact) (s : ℝ≥0) (d : T) :
    len (S.contact p ij.ne E s d) = c * (s * Real.log p.val) * mass (rev E.val) :=
  S.cost_contact p ij hE s d (S.concentrated_contact p ij hE s d)

include ij in
lemma len_window (s : ℝ≥0) (d : T) (h : Concentrated (QSlot X [window p i s]) d) :
    len (S.read [window p i s] (S.regular _) d) = c * (s * Real.log p.val) * d.width j :=
  S.cost_window p ij s d h

include S ij in
lemma nil_contact (hE : E.val.Compact) (s : ℝ≥0) (k : I) :
    Nil (QSlot X (contactCuts p i j E s)) (window p k 1) :=
  S.live_contact p ij.ne hE s _ (by rcases ij.cases k with rfl|rfl <;> simp [pairAxes])

include S ij in
lemma iso_apart (hE : E.val.Compact) (s : ℝ≥0)
    (k : I) (u : Cut P) (hu : apart (windowPole P p 1).val u.val) :
    ContactIso X p i j E s (unaryCut k u) :=
  (S.unit_apart hu (S.nil_contact p ij hE s k)).inc_iso

variable [PreservesFiniteLimits Q] [PreservesFiniteColimits Q] [Q.Additive]

lemma edgeBudget (h : i ≠ j) (E : Cut Seam) (s : ℝ≥0) (x y : T)
    (eq : x + (window p i s : Cut T).val = y)
    (hc : Concentrated (QSlot X [seamCut i j E]) x) :
    Epi (S.fromEdge p h E s y) ∧ len (kernel (S.fromEdge p h E s y)) =
      len (S.read [seamCut i j E] (S.regular _) x) := by
  have t : Stripe x y [seamCut i j E] [seamCut i j E] (contactCuts p i j E s) :=
    .perm (.cut eq) .rfl .rfl (.swap ..)
  have e : S.fromEdge p h E s y =
      S.send (S.regular _) (S.regular_contact p h E s) t.snd.step := by
    rw [fromEdge, send, Step.sections_res]; rfl
  rw [e]
  have k := S.stripe_ses t (S.regular _) (S.regular _) (S.regular_contact p h E s) hc
  have := k.epi
  constructor
  · assumption
  · rw [len_kernel, rk_of_epi, S.stripe_length t _ _ (S.regular_contact p h E s) hc, add_sub_cancel_right]

lemma budget (hE : E.val.Compact) (fee d : T) :
    ∃ (u : Cut T) (B : ℝ), ∀ s : ℝ≥0, ContactIso X p i j E s u ∧
      let D := d + u.val + (window p i s : Cut T).val
      Epi (S.fromEdge p ij.ne E s D) ∧
      Epi (S.fromEdge p ij.ne E s (D + fee)) ∧
      len (kernel (S.fromEdge p ij.ne E s (D + fee))) ≤ B := by
  have c := S.concentrated_high (S.regular (seamCut i j E))
  obtain ⟨u,⟨h,k⟩,inv⟩ := S.reach p d
    (c.and ((((atlas P).rays I Seam).high_shift fee).eventually c))
  refine ⟨u,len (S.read [seamCut i j E] (S.regular _) (d + u.val + fee)),fun s => ?_⟩
  obtain ⟨epi,l⟩ := S.edgeBudget p ij.ne E s (d + u.val + fee)
    (d + u.val + (window p i s : Cut T).val + fee) (add_right_comm _ _ _) k
  constructor
  · exact (inv _ (S.nil_contact p ij hE s)).inc_iso
  · exact ⟨(S.edgeBudget p ij.ne E s (d + u.val)
      (d + u.val + (window p i s : Cut T).val) rfl h).1,epi,l.le⟩

local notation "Op" => TowerEnd X (pairAxes p i j)
open RankCalc

omit [PreservesFiniteLimits Q] [PreservesFiniteColimits Q] [Q.Additive] in
lemma rowRank_eq
    [PreservesFiniteLimits Q] [PreservesFiniteColimits Q] [Q.Additive]
    {κ : Type*} [Finite κ] (h : i ≠ j) (hE : E.val.Compact)
    (s : ℝ≥0) (d : T) (a : κ → Op) :
    S.rowRank p h hE s d a =
      row (fun k => (S.listen _ (S.regular_contact p h E s) d _
        (S.live_contact p h hE s) (a k)).coeHom) := rfl

omit [PreservesFiniteLimits Q] [PreservesFiniteColimits Q] [Q.Additive] in
lemma rank_eq
    [PreservesFiniteLimits Q] [PreservesFiniteColimits Q] [Q.Additive]
    (h : i ≠ j) (hE : E.val.Compact)
    (s : ℝ≥0) (d : T) (a : Op) :
    S.rank p h hE s d a =
      rk (S.listen _ (S.regular_contact p h E s) d _
        (S.live_contact p h hE s) a).coeHom := rfl

lemma rowRank_single (h : i ≠ j) (hE : E.val.Compact)
    (s : ℝ≥0) (d : T) (a : Op) :
    S.rowRank p h hE s d (fun _ : Unit => a) = S.rank p h hE s d a := by
  rw [rowRank_eq, row_single _ (), rank_eq]

lemma rowRank_inc (h : i ≠ j) (hE : E.val.Compact)
    (s : ℝ≥0) (d : T) {κ : Type*} [Finite κ] (a : κ → Op)
    (u : Cut T) (hu : ContactIso X p i j E s u) :
    S.rowRank p h hE s (d + u.val) a = S.rowRank p h hE s d a := by
  rw [rowRank_eq, rowRank_eq]
  have st : Step X d (contactCuts p i j E s) (d + u.val) (contactCuts p i j E s) :=
    .inc (le_add_of_nonneg_right u.2)
  have r := S.regular_contact p h E s
  have iso := S.send_unit r st (d := u) rfl (UnitCut.iff_inc.mpr hu)
  exact (row_eq_square _ _ (S.send r r st) (S.send r r st)
    (fun _ => S.send_listen ..)).symm

lemma rank_inc (h : i ≠ j) (hE : E.val.Compact)
    (s : ℝ≥0) (d : T) (a : Op)
    (u : Cut T) (hu : ContactIso X p i j E s u) :
    S.rank p h hE s (d + u.val) a = S.rank p h hE s d a := by
  simp only [← rowRank_single]
  exact S.rowRank_inc _ _ _ _ _ _ _ hu

variable {s t u : ℝ≥0} {x y : Twist I P Seam}

lemma stripe_rowRank
    (r : Stripe x y (contactCuts p i j E s) (contactCuts p i j F t)
      (contactCuts p i j G u))
    (hE : E.val.Compact) (hF : F.val.Compact) (hG : G.val.Compact)
    {κ : Type*} [Finite κ] (a : κ → Op) :
    S.rowRank p ij.ne hE s x a + S.rowRank p ij.ne hG u y a ≤
      S.rowRank p ij.ne hF t y a := by
  simp only [rowRank_eq]
  exact S.stripe_row r _ _ _ (S.concentrated_contact p ij hE s x) a _ _ _

lemma stripe_rank_contact
    (r : Stripe x y (contactCuts p i j E s) (contactCuts p i j F t)
      (contactCuts p i j G u))
    (hE : E.val.Compact) (hF : F.val.Compact) (hG : G.val.Compact)
    (a : Op) (e : IsIdempotentElem a) :
    S.rank p ij.ne hF t y a =
      S.rank p ij.ne hE s x a + S.rank p ij.ne hG u y a := by
  simp only [rank_eq]
  exact S.stripe_rank r _ _ _ (S.concentrated_contact p ij hE s x) a e _ _ _

omit [Finite I] [LinearOrder I] [Apart P] [Mass P ℝ] [Controls P] [RefinesPole P] in
lemma stripe_edge
    [Finite I] [LinearOrder I] [Apart P] [Mass P ℝ] [Controls P] [RefinesPole P]
    {i j : I} (p : Nat.Primes) {E F G : Cut Seam} {s : ℝ≥0} {x y : T}
    (h : E + G = F) (eq : x + (seamCut i j G : Cut T).val = y) :
    Stripe x y (contactCuts p i j E s) (contactCuts p i j F s) (contactCuts p i j G s) :=
  .tail eq (Subtype.ext (by simp [← h]))

omit [Finite I] [LinearOrder I] [Apart P] [Mass P ℝ] [Controls P] [RefinesPole P] in
lemma stripe_contact
    [Finite I] [LinearOrder I] [Apart P] [Mass P ℝ] [Controls P] [RefinesPole P]
    {i j : I} (p : Nat.Primes) {E : Cut Seam} {s t u : ℝ≥0} {x y : T}
    (h : s + u = t) (eq : x + (window p i u : Cut T).val = y) :
    Stripe x y (contactCuts p i j E s) (contactCuts p i j E t) (contactCuts p i j E u) :=
  .perm (.tail eq (by rw [← map_add, h])) (.swap ..) (.swap ..) (.swap ..)

lemma rank_edge_add
    (hE : E.val.Compact) (hF : F.val.Compact) (hG : G.val.Compact)
    (h : E = F + G) (s : ℝ≥0) (d : T) (e : Op) (he : IsIdempotentElem e) :
    S.rank p ij.ne hE s d e = S.rank p ij.ne hF s d e +
      S.rank p ij.ne hG s (d - (seamCut i j F : Cut T).val) e := by
  rw [add_comm (S.rank ..)]
  exact S.stripe_rank_contact p ij (stripe_edge p ((add_comm ..).trans h.symm)
    (sub_add_cancel ..)) hG hE hF e he

lemma cleanContact_impl : CleanContact S p ij where
  concentrated := S.concentrated_contact p ij
  length := S.len_contact p ij
  budget := S.budget p ij
  rowRank_inc hE s d := S.rowRank_inc p ij.ne hE s d
  rank_inc := S.rank_inc p ij.ne
  rank_edge_add := S.rank_edge_add p ij
  iso_apart := S.iso_apart p ij

omit [PreservesFiniteLimits Q] [PreservesFiniteColimits Q] [Q.Additive] in
lemma rowRank_nonneg
    [PreservesFiniteLimits Q] [PreservesFiniteColimits Q] [Q.Additive]
    (h : i ≠ j) (hE : E.val.Compact) (s : ℝ≥0) (d : T)
    {κ : Type*} [Finite κ] (a : κ → Op) : 0 ≤ S.rowRank p h hE s d a :=
  rk_nonneg _

lemma rowRank_zero (hE : E.val.Compact) (d : T)
    {κ : Type*} [Finite κ] (a : κ → Op) :
    S.rowRank p ij.ne hE 0 d a = 0 := by
  have k := S.stripe_rowRank p ij (stripe_contact p (add_zero 0)
    (x := d) (y := d) (by simp)) hE hE hE a
  exact le_antisymm ((add_le_iff_nonpos_right ..).mp k)
    (S.rowRank_nonneg ..)

lemma rank_zero (hE : E.val.Compact) (d : T) (a : Op) :
    S.rank p ij.ne hE 0 d a = 0 := by
  rw [← rowRank_single, S.rowRank_zero p ij]

lemma rowRank_amp (hE : E.val.Compact) (s : ℝ≥0) (d : T)
    {κ : Type*} [Finite κ] (a : κ → Op)
    (st : ∀ (u : ℝ≥0) (x : T), S.rowRank p ij.ne hE s (x + (window p i u : Cut T).val) a =
      S.rowRank p ij.ne hE s x a)
    (n : ℕ) :
    n * S.rowRank p ij.ne hE s d a ≤ S.rowRank p ij.ne hE (n • s) d a := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,zero_mul]
    exact S.rowRank_nonneg ..
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,add_comm]
    refine le_trans ?_ (S.stripe_rowRank p ij
      (stripe_contact p (s := s) (u := n • s) (by rw [succ_nsmul,add_comm])
        (sub_add_cancel ..)) hE hE hE a)
    exact add_le_add (by rw [← st (n • s) (d - _), sub_add_cancel]) ih

lemma rank_amp (hE : E.val.Compact) (s : ℝ≥0) (d : T)
    (a : Op) (e : IsIdempotentElem a)
    (st : ∀ (u : ℝ≥0) (x : T), S.rank p ij.ne hE s (x + (window p i u : Cut T).val) a =
      S.rank p ij.ne hE s x a)
    (n : ℕ) :
    S.rank p ij.ne hE (n • s) d a = n * S.rank p ij.ne hE s d a := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,zero_mul,zero_smul,S.rank_zero p ij]
  | succ n ih =>
    refine (S.stripe_rank_contact p ij
      (stripe_contact p (s := s) (u := n • s) (by rw [succ_nsmul,add_comm])
        (sub_add_cancel ..)) hE hE hE a e).trans ?_
    rw [← st (n • s) (d - _), sub_add_cancel, ih, Nat.cast_succ, add_mul, one_mul, add_comm]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Sounder
