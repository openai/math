module
public import OAI.NumberTheory.EllipticRank.Gate.Cash.Invoice

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Deck)
open Gems

variable {t : Theater} {r s : Shard}

open scoped BigOperators

open _root_.OAI.NumberTheory.EllipticRank.Inv

namespace Supplier
variable {C : Catalog.{0,0} (t.g r)}
variable (m : Supplier t r C) (R : Roll)
variable (a : Shape (t.g r))

abbrev padded := m.invoice (Coupon.pad _ R a)

lemma pad_beam (i) :
    (m.padded R a).beam i =
      if R.bit i then AddMonoidHom.id _ else 0 := by
  apply AddMonoidHom.ext
  intro x
  change (Coupon.pad _ R a).test i (x,_) = _
  simp only [Coupon.pad]
  split <;> rfl

lemma pad_mist (i) : (m.padded R a).mist i = 0 := by
  unfold padded invoice
  rw [Bill.mist_sum]
  exact Fintype.sum_empty (ι := Empty) _

lemma pad_toll (u : Shard.Lift r s) (x) :
    2 * ((m.padded R a).lift u).toll x = x.e := by
  let q := (m.padded R a).lift u
  let f (b : Bool) := if b then x.e else 0
  have h (i) : q.ask i x = f (R.bit i) := by
    have e : q.mist i = 0 := by
      change u.copy _ ((m.padded R a).mist i) = 0
      rw [pad_mist]
      exact map_zero (u.copier _)
    unfold Receipt.ask Receipt.ray Receipt.rays
    rw [e,zero_add]
    change (x.pile.map (along ((m.padded R a).beam i))).ent / _ = _
    rw [pad_beam]
    unfold f
    split
    · change (x.pile.map (.id _)).ent / _ = _
      rw [Deck.map_id,Pile.e_eq]
    · change (x.pile.map 0).ent / _ = _
      rw [Deck.map_bot,Deck.ent_zero,zero_div]
  change 2 * (𝔼 i, q.ask i x) = _
  rw [Finset.expect_congr rfl (fun i _ => h i),R.fair]
  simp [f]

lemma pad_award : (m.padded R a).award ≤ 0 := by
  apply Receipt.award_bound
  intro s u x
  apply (Receipt.merit_le_score ..).trans
  rw [Receipt.score,← pad_toll]
  linarith only [x.ht_nn]
