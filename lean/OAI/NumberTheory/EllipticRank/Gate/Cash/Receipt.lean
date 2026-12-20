module
public import OAI.NumberTheory.EllipticRank.Gate.Ord.Ramp

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Deck)
open Gems

variable {t : Theater} {r s : Shard}

open scoped BigOperators

variable {R : Inv.Roll}

/-- A cash problem. Only the projected noise used by the objective matters. -/
structure Receipt (t : Theater) (r : Shard) (R : Inv.Roll) where
  src : Shape (t.g r)
  dst : R.Ω → Shape (t.g r)
  beam (i) : src.Sig →+ (dst i).Sig
  mist (i) : Deck t.P.flow (dst i).Label

namespace Receipt
variable (q : Receipt t r R)

abbrev Entry := Pile t r q.src

abbrev rays (i) : q.src.Label →+ (q.dst i).Label := along (q.beam i)

abbrev ray (i) (x : q.Entry) := q.mist i + x.pile.map (q.rays i)

/-- Test entropy at roll i. -/
def ask (i) (x : q.Entry) := (q.ray i x).ent / t.E r

lemma ask_nn (i) (x) : 0 ≤ q.ask i x :=
  div_nonneg (Deck.ent_nonneg ..) (t.E_pos r).le

/-- Roll average. -/
def toll (x : q.Entry) := 𝔼 i, q.ask i x

lemma toll_nn (x) : 0 ≤ q.toll x := Finset.expect_nonneg (fun i _ => q.ask_nn i x)

/-- Unperturbed score. -/
def score (x : q.Entry) :=
  -x.ht + t.I.L * x.e - 2*t.I.L * q.toll x

/-- Perturbed score. -/
def merit (x : q.Entry) := q.score x - t.I.dust^8 * x.ramp

lemma merit_le_score (x) : q.merit x ≤ q.score x :=
  sub_le_self _ (mul_nonneg (by positivity) x.ramp_nn)

lemma score_le (C : t.Rolling) (x) : q.score x ≤ t.I.L * q.src.vol - x.ht := by
  unfold score
  have h := mul_le_mul_of_nonneg_left (C.cap x) (show 0 ≤ t.I.L by gpay t)
  linarith only [h,mul_nonneg (show 0 ≤ 2*t.I.L by gpay t) (q.toll_nn x)]

lemma score_merit (C : t.Rolling) (small : q.src.vol ≤ t.I.H ^ 2) (x) :
    q.score x ≤ q.merit x + t.I.dust^5 := by
  suffices h : t.I.dust^8 * x.ramp ≤ t.I.dust^5 by
    unfold merit
    linarith only [h]
  gpay t [small,C.cap x,x.e_nn,x.ramp_nn,x.ramp_le]

/-- Repeat noise through shard lift. -/
abbrev lift (u : Shard.Lift r s) : Receipt t s R where
  src := t.adjust s q.src
  dst i := t.adjust s (q.dst i)
  beam := q.beam
  mist i := u.copy (q.dst i) (q.mist i)

abbrev replace (m : ∀ i, Deck t.P.flow (q.dst i).Label) : Receipt t r R :=
  ⟨q.src,q.dst,q.beam,m⟩

lemma merit_replace {m} (h : ∀ i, m i ≤ q.mist i) (x) :
    q.merit x ≤ (q.replace m).merit x := by
  apply sub_le_sub _ le_rfl
  apply sub_le_sub le_rfl
  apply mul_le_mul_of_nonneg_left _ (by gpay t)
  refine Finset.expect_le_expect (fun i _ => ?_)
  exact div_le_div_of_nonneg_right
    (Deck.ent_mono (add_le_add_left (h i) _)) (t.E_pos r).le

lemma merit_congr {m} (h : ∀ i, m i = q.mist i) (x) :
    (q.replace m).merit x = q.merit x := by
  cases funext h
  rfl

lemma ask_lift (u : Shard.Lift r s) (i) (x : Deck t.P.flow q.src.Label)
    (y : (q.lift u).Entry) (h : y.pile ≤ u.copy q.src x) :
    (q.lift u).ask i y ≤ (q.mist i + x.map (q.rays i)).ent / t.E r := by
  have l : (q.lift u).ray i y ≤ u.copy (q.dst i) (q.mist i + x.map (q.rays i)) := by
    rw [u.copy_add,rays,u.copy_along q.src]
    exact add_le_add_right (Deck.map_mono _ h) _
  apply (div_le_div_of_nonneg_right (Deck.ent_mono l) (t.E_pos s).le).trans
  rw [u.copy_ent,u.E,mul_div_mul_left _ _ u.size_pos.ne']

lemma merit_copy (u : Shard.Lift r s) (x) :
    q.merit x ≤ (q.lift u).merit (x.copy u) := by
  rw [merit,merit,Pile.copy_ramp]
  apply sub_le_sub _ le_rfl
  rw [score,score,Pile.copy_e]
  apply sub_le_sub (add_le_add (neg_le_neg (x.copy_ht u)) le_rfl)
  apply mul_le_mul_of_nonneg_left _ (by gpay t)
  exact Finset.expect_le_expect fun i _ =>
    q.ask_lift u i x.pile (x.copy u) (x.copy_pile u).1

lemma lift_trans {z} (u : Shard.Lift r s) (v : Shard.Lift s z) :
    (q.lift u).lift v = q.lift (u.trans v) := by
  unfold lift
  dsimp
  congr 1
  funext i
  exact u.copy_trans ..

lemma lift_one : q.lift (.one r) = q := by
  cases q
  unfold lift
  dsimp
  congr 1
  funext i
  exact Shard.Lift.copy_one ..

lemma lift_same {u v : Shard.Lift r s} (h : u.Same v) :
    q.lift u = q.lift v := by
  unfold lift
  congr 1
  funext i
  exact u.copy_same _ v h _

def scores : Set ℝ :=
  {m | ∃ (s : Shard) (u : Shard.Lift r s), m ∈ Set.range (q.lift u).merit}

lemma in_scores (x) : q.merit x ∈ q.scores :=
  ⟨_,.one r,q.lift_one.symm ▸ (Set.mem_range_self x : q.merit x ∈ Set.range q.merit)⟩

lemma nonempty_scores : q.scores.Nonempty :=
  ⟨_,q.in_scores (Pile.nil ..)⟩

/-- Supremum of merit (perturbed score) over all lifts and entries. -/
def award := sSup q.scores

lemma award_bound {m : ℝ}
    (h : ∀ {s : Shard} (u : Shard.Lift r s) (x), (q.lift u).merit x ≤ m) :
    q.award ≤ m := csSup_le q.nonempty_scores (by rintro _ ⟨s,u,x,rfl⟩; exact h u x)

lemma play (δ : ℝ) (pos : 0 < δ) :
    ∃ (s : Shard) (u : Shard.Lift r s) (x : _), q.award ≤ (q.lift u).merit x + δ := by
  obtain ⟨_,⟨s,u,x,rfl⟩,h⟩ :=
    exists_lt_of_lt_csSup q.nonempty_scores (sub_lt_self q.award pos)
  exact ⟨s,u,x,sub_le_iff_le_add.mp h.le⟩

variable (C : t.Rolling)
include C

lemma merit_upper (x) : q.merit x ≤ t.I.L * q.src.vol :=
  (q.merit_le_score x).trans ((q.score_le C x).trans (sub_le_self _ x.ht_nn))

lemma award_upper : q.award ≤ t.I.L * q.src.vol :=
  q.award_bound fun u x => (q.lift u).merit_upper C x

lemma le_award {m} (h : m ∈ q.scores) : m ≤ q.award := by
  apply le_csSup _ h
  refine ⟨t.I.L * q.src.vol, ?_⟩
  rintro _ ⟨s,u,x,rfl⟩
  exact (q.lift u).merit_upper C x

lemma merit_award (x) : q.merit x ≤ q.award :=
  q.le_award C (q.in_scores x)

lemma score_award (h : q.src.vol ≤ t.I.H ^ 2) (x) :
    q.score x ≤ q.award + t.I.dust^5 :=
  (q.score_merit C h x).trans (add_le_add_left (q.merit_award C x) _)

lemma award_lift (u : Shard.Lift r s) : (q.lift u).award ≤ q.award :=
  (q.lift u).award_bound fun v x =>
    q.le_award C ⟨_,u.trans v,by rw [← lift_trans]; exact Set.mem_range_self x⟩

lemma award_replace {m} (h : ∀ i, m i ≤ q.mist i) : q.award ≤ (q.replace m).award :=
  q.award_bound fun u x =>
    le_trans (b := ((q.replace m).lift u).merit x)
      ((q.lift u).merit_replace (m := ((q.replace m).lift u).mist)
        (fun i => u.copy_mono _ (h i)) x)
      ((q.replace m).le_award C ⟨_,u,x,rfl⟩)

omit C in
/-- Finite simultaneous play with compatible lifts. -/
lemma play_all {J : Type} [Finite J] (q : J → Receipt t r R)
    (δ : ℝ) (pos : 0 < δ) :
    ∃ (s : Shard) (u : Shard.Lift r s), ∀ j, ∃ x, (q j).award ≤ ((q j).lift u).merit x + δ := by
  choose s u x h using fun j => (q j).play δ pos
  obtain ⟨s',u',k⟩ := Shard.Lift.common u
  refine ⟨s',u',fun j => ?_⟩
  obtain ⟨v,w⟩ := k j
  rw [← (q j).lift_same w,← lift_trans]
  exact ⟨(x j).copy v,
    (h j).trans (add_le_add_left (((q j).lift (u j)).merit_copy v (x j)) _)⟩

/-- Near-winning packet; precision stronger than the needed absorption. -/
def Near (x) := q.award ≤ q.merit x + t.I.dust^64

lemma champion :
    ∃ (s : Shard) (u : Shard.Lift r s) (x : _),
      (q.lift u).Near x ∧ q.award ≤ (q.lift u).merit x + t.I.dust^64 := by
  obtain ⟨s,u,x,h⟩ := q.play _ (pow_pos (show 0 < t.I.dust from inv_pos.mpr (lt_of_lt_of_le (by norm_num) t.H_large)) 64)
  exact ⟨s,u,x,(q.award_lift C u).trans h,h⟩
