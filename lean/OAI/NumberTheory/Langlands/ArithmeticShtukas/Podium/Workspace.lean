module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Lane.Lanes
public import OAI.NumberTheory.Langlands.Routes

/-!
# Workspace and four layouts

Regions are literal lane reservations. `big` for the regular slots;
`small` shrinks seed roles in the domain being acted on;
`cache` instead compresses both seed and tester regions; `joint`
hosts the joint kernel.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium

open Galley

variable {S : Store} (r : S.Routes)

abbrev core := r.place Lane.core
abbrev seed := r.place Lane.seed
abbrev test := r.place Lane.test
abbrev hold := r.place Lane.hold
abbrev gap := r.place Lane.gap

def squeeze := r.route Lane.M
def boost := r.route Lane.boost

abbrev big := Layout.big (seed r) (test r)
abbrev small := Layout.first (seed r) (test r)
abbrev cache := Layout.big (r.place Lane.cacheSeed) (r.place Lane.cacheTest)
abbrev joint := Layout.second (gap r) (hold r)

lemma bank_core : S.Bank (core r) := r.bank Lane.core_nonempty

lemma squeeze_core : S.Agree (core r) (squeeze r) 1 :=
  r.fix Lane.fixed
lemma boost_core : S.Agree (core r) (boost r) 1 :=
  r.fix fun n (h : n = 0) => h ▸ rfl

lemma boost_eq : boost r = squeeze r * squeeze r := r.trans _ _

lemma boost_squeeze : boost r * squeeze r = squeeze r * boost r := by
  rw [boost_eq, mul_assoc]

lemma squeeze_top : S.act (squeeze r) ⊤ = seed r := by rw [squeeze, r.act_top, Lane.range_M]

lemma boost_top : S.act (boost r) ⊤ = hold r := by rw [boost, r.act_top, Lane.range_boost]

lemma hold_seed : hold r ≤ seed r := r.mono Lane.hold_seed
lemma gap_seed : gap r ≤ seed r := r.mono Lane.gap_seed

lemma boost_seed : S.act (boost r) (seed r) = (cache r).regionSeed :=
  r.act _ _

lemma boost_test : S.act (boost r) (test r) = (cache r).regionTest :=
  r.act _ _

lemma squeeze_seed : S.act (squeeze r) (seed r) = hold r :=
  r.act _ _

lemma squeeze_test : S.act (squeeze r) (test r) = gap r :=
  r.act _ _

private lemma banks {a b : Set ℕ} (ha : a.Infinite) (hb : b.Infinite) (d : Disjoint a b)
    (room : Set.Infinite ((a ∪ b)ᶜ)) : Layout.Banks (r.place a) (r.place b) := by
  refine ⟨r.bank ha.nonempty, r.bank hb.nonempty, r.disjoint d, ?_⟩
  rw [← r.union, ← r.compl]
  exact r.bank room.nonempty

lemma regular : Layout.Banks (seed r) (test r) :=
  banks r Lane.seed_infinite Lane.test_infinite Lane.disjoint Lane.room_infinite

lemma big_valid : (big r).Valid := (regular r).big

lemma small_valid : (small r).Valid := (regular r).first

lemma joint_valid : (joint r).Valid :=
  (banks r Lane.gap_infinite Lane.hold_infinite Lane.hold_gap.symm
    (Lane.within_room Lane.gap_seed Lane.hold_seed)).second

lemma cache_valid : (cache r).Valid :=
  (banks r Lane.cacheSeed_infinite Lane.cacheTest_infinite Lane.cache_disjoint
    (Lane.within_room (Lane.cacheSeed_hold.trans Lane.hold_seed)
      (Lane.cacheTest_hold.trans Lane.hold_seed))).big

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium
