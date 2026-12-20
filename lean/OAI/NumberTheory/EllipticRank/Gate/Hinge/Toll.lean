module
public import OAI.NumberTheory.EllipticRank.Gate.Cash.Bill
public import OAI.NumberTheory.EllipticRank.Gate.Ord.Double

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Gems OAI.NumberTheory.RankCircuits Flow
variable {t : Theater} {r : Shard} {R : Inv.Roll}

namespace Bill
variable (q : Bill t r R)

abbrev paired := q.src.prod q.src

/-- Two test outputs (same roll), on the two halves of a paired label. -/
abbrev duo (i) : q.paired.Label × (q.fogs.Label × q.fogs.Label) →+
    (q.dst i).Label × (q.dst i).Label where
  toFun z := (q.eat i (((t.enlist _).symm z.1).1,z.2.1),
    q.eat i (((t.enlist _).symm z.1).2,z.2.2))
  map_zero' := Prod.ext (map_zero (q.eat i)) (map_zero (q.eat i))
  map_add' _ _ := by
    apply Prod.ext <;> funext <;> dsimp <;> rw [← map_add] <;> rfl

variable (x : Pile t r q.paired)

abbrev duoDeck (i) :=
  (x.pile.prod (q.haze.prod q.haze)).map (q.duo i)

lemma ray_duo (i) :
    (q.receipt.lift r.two).ray i x.stretch =
      (q.duoDeck x i).map (t.sheets _).toAddMonoidHom := by
  have m : (q.receipt.lift r.two).mist i =
      (r.two.copy q.fogs q.haze).map ((q.lift r.two).spray i) :=
    r.two.copy_along q.fogs (q.dst i) (q.fan i).toAddMonoidHom _
  rw [Receipt.ray,m,x.stretch_pile,t.sheet_copy,add_comm,Deck.map_map,Deck.map_map]
  rw [duoDeck,Deck.map_map]
  rw [Deck.prod_eq x.pile,Deck.add_map,Deck.map_map,Deck.map_map]
  congr 2 <;> apply AddMonoidHom.ext <;> intro z <;>
    funext ⟨⟨b,k⟩,j⟩ <;> cases b <;> rfl

lemma ask_duo (i) :
    (q.receipt.lift r.two).ask i x.stretch =
      (q.duoDeck x i).ent / t.E r / 2 := by
  rw [Receipt.ask,ray_duo,Deck.ent_map_eq _ (t.sheets _).injective,t.E_dbl,
    div_mul_eq_div_div_swap]

open scoped BigOperators in
/-- Double-shard competition limits ramp drop near optimum. -/
lemma squeeze (p : q.receipt.Entry) (C : t.Rolling) (near : q.receipt.Near p)
    (cost : x.ht ≤ 2*p.ht) (rate : 2*p.e ≤ x.e)
    (g : ℝ) (drop : x.ramp ≤ 2*p.ramp - g)
    (fee : ∀ i, (q.duoDeck x i).ent / t.E r ≤ 2*q.receipt.ask i p + t.I.dust^48) :
    g ≤ t.I.dust^8 := by
  have toll : (q.receipt.lift r.two).toll x.stretch ≤ q.receipt.toll p + t.I.dust^48 := by
    unfold Receipt.toll
    apply le_trans (b := 𝔼 i, (q.receipt.ask i p + t.I.dust^48)) _
      (by rw [Finset.expect_add_distrib]; simp)
    refine Finset.expect_le_expect fun i _ => ?_
    rw [ask_duo]
    linarith only [fee i, show 0 ≤ t.I.dust^48 by positivity]
  have m := ((q.receipt.lift r.two).merit_award C x.stretch).trans
    ((q.receipt.award_lift C r.two).trans near)
  rw [Receipt.merit,Receipt.merit,Receipt.score,Receipt.score,x.stretch_ht,x.stretch_e] at m
  have l : 0 ≤ t.I.L := by gpay t
  have d : 0 < t.I.dust^8 := by gpay t
  apply le_of_mul_le_mul_left _ d
  have b : 2*t.I.dust^64 + 4*t.I.L*t.I.dust^48 ≤ t.I.dust^8 * t.I.dust^8 := by gpay t
  linear_combination b + 2*m + cost + t.I.L*rate + t.I.dust^8*(drop + 2*x.stretch_ramp) + 4*t.I.L*toll
