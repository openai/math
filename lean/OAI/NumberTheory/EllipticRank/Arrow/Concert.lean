module
public import OAI.NumberTheory.EllipticRank.Arrow.Legato
public import OAI.NumberTheory.EllipticRank.Arrow.Steps
public import OAI.NumberTheory.EllipticRank.Arrow.Round
public import OAI.NumberTheory.EllipticRank.Arrow.Curtain

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting.Performance
open OAI.NumberTheory.RankCircuits NSA Growth
open Gate Gems Arrow
set_option synthInstance.maxSize 4096

open HX Obj
attribute [local implicit_reducible] Knobs.prod

variable (z : Performance) [z.Airy] (m : FQ.Mill z.input)

abbrev Key := Housing.Action.Key z.env z.stock

/-- Action on hall. Below: all operators commute with lane action,
preserve sharp masks, and have graph height zero. -/
def concert : Housing.Action z.env z.stock (z.hall m) where
  scalar := z.button m
  gate := z.play m
  legal_scalar := z.legal_button m
  legal_gate := z.legal_play m
  identity := z.button_id m
  mul := z.button_mul m
  add_scalar ha hb h := z.button_add m ha hb (by standardize with h; exact h)
  add_gate ha hb h := z.play_sum m ha hb (by standardize with h; exact h)
  post := z.play_post m
  pre := z.play_pre m
  missing := z.play_missing m
  square := z.play_square m

abbrev strike := (z.concert m).atKey

theorem strike_lane (k : z.Key) (a) :
    (z.channel m a).comp (z.strike m k) = (z.strike m k).comp (z.channel m a) :=
  match k with
  | .inl u => z.button_lane m u a
  | .inr t => z.play_lane m t a

theorem strike_keeps (k : z.Key) {u} (sharp : z.Sharp u) :
    let X := z.line m (z.mask u)
    ((z.strike m k).prod (z.strike m k)).image X ≤ X :=
  match k with
  | .inl s => z.button_keeps m s sharp
  | .inr t => z.play_keeps m t sharp

private theorem wire_zero (i) :
    m.ht ((z.hall m).byMap (z.hall m) i).graph.zone = 0 := by
  apply (m.ht_isWeight.nonneg _).antisymm'
  exact (Hom.weight_byMap i m.ht_isWeight).trans_eq (z.ht_hall m)

theorem ht_strike (k : z.Key) :
    m.ht (z.strike m k).graph.zone = 0 := by
  cases k with
  | inl u =>
    change m.ht (z.button m u).graph.zone = 0
    unfold button; split
    · exact z.wire_zero m _
    · exact z.wire_zero m 0
  | inr a =>
    change m.ht (z.play m a).graph.zone = 0
    by_cases ha : z.Valid a
    · rw [z.graph_play m ha]
      apply (m.ht_isWeight.nonneg _).antisymm'
      change m.ht (z.inscription m _) ≤ 0
      have := z.ht_inscription m (z.gate a)
      rw [cost_gate] at this
      rtrop
    · rw [z.play_invalid m ha]
      exact z.wire_zero m 0

end OAI.NumberTheory.EllipticRank.Casting.Performance
