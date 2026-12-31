module

public import OAI.Geometry.Langlands.EF.Shrink.Planner.API
import OAI.Geometry.Langlands.EF.DSLClosure
import OAI.Geometry.Langlands.EF.Shrink.Planner.Script
import OAI.Geometry.Langlands.EF.Shrink.Planner.Pack.Eval
import OAI.Geometry.Langlands.EF.Shrink.Planner.Pack.Volume
import OAI.Geometry.Langlands.EF.BV.Arithmetic
import OAI.Tactic.Langlands.Grows
import OAI.Tactic.Langlands.Evas

/-!
# Page planner: conclusion

Pure mathematics.
-/

noncomputable section

namespace OAI.Geometry.Langlands.EF.Shrink.Planner

open Page Filter

structure Enough (s : Scale) (m : ℕ) : Prop where
  pins : s.e < 2^(s.h^2)
  edges_lt : edges s < 2^(s.h^2)
  len : s.P * s.b^80 < 2^(s.h^2)
  bound : edges s * (s.P * s.b^80) < 2^(s.h^2)
  word : slotWidth s ≤ s.b^80
  keys : (s.t + 1) * s.b^6 ≤ ports s
  seats : s.b^6 + 2 * (s.b^6 + s.t * (s.b^6 + 1)) ≤ ports s
  delta : s.t * (pages s * s.P * (s.b^6 + 1) * slotWidth s) ≤ s.e / 2^(m+1)
  cost : Pack.maxCost s ≤ s.tiny 12
  branches : s.tiny 80 + (s.b^6 * (pages s * s.P) + s.b^6 * (pages s * s.P)) ≤ s.e / s.b^4

variable {s : Scale} {m : ℕ}

lemma cell_card : Fintype.card (Cell s) = pages s * s.P := by
  rw [Fintype.card_prod, Fintype.card_fin, Pack.card_row]

private lemma embed {α β : Type} [Finite α] [Finite β] (h : Nat.card α ≤ Nat.card β) :
    Nonempty (α ↪ β) := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
  exact Function.Embedding.nonempty_of_card_le h

theorem conclude [Pack.Arith] (b : Enough s m) : At s m where
  output {p k l a f} t script good pins len := by
    obtain ⟨u, h, eq⟩ := normal_form b.word script good (s.e / 2^(m+1))
    have slot := h.slot.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ len) _)
    have num := (Nat.add_le_add h.pin (Nat.mul_le_mul_left 2 slot)).trans b.seats
    obtain ⟨seat⟩ : Nonempty (Seat u ↪ Port s) := by
      apply Function.Embedding.nonempty_of_card_le
      rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
      exact num
    obtain ⟨key⟩ : Nonempty (pos u.T ↪ pos (Key s)) := by
      apply embed
      change width u.T ≤ width (BitVec _)
      rw [width_bitVec]
      exact h.tag.trans ((Nat.mul_le_mul_right _ (Nat.add_le_add_right len 1)).trans b.keys)
    let A : Pack u :=
      ⟨seat, key, pins.trans_lt b.pins, b.edges_lt, b.len, h.small⟩

    have cap : u.cap ≤ s.e / 2^m := by
      refine h.bound.trans ?_
      rw [cell_card]
      refine (Nat.add_le_add_left ((Nat.mul_le_mul_right _ len).trans b.delta) _).trans ?_
      rw [pow_succ, ← Nat.div_div_eq_div_mul]
      omega
    refine ⟨A.output, ⟨?_, A.support cap h.support⟩, fun j₀ z => ?_⟩
    · exact (A.output_tv ((cap.trans (Nat.div_le_self ..)).trans_lt b.pins)
        b.bound h len (by omega)).mono b.cost
    · rw [A.eval, eq]
  branches u good := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, cell_card]
    have coin : Fintype.card u.D ≤ 2^(s.tiny 80) := by
      rw [← Nat.card_eq_fintype_card, Bits.card]
      exact Nat.pow_le_pow_right (by decide) good.coin
    refine (Nat.mul_le_mul coin (Nat.mul_le_mul
      (Nat.pow_le_pow_left good.witness _) (Nat.pow_le_pow_left good.target _))).trans ?_
    rw [← pow_mul, ← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) b.branches

local instance : Pack.Arith where
  add := BV.tc_add.mono (by omega)
  ule := BV.tc_ule.mono (by omega)

public theorem claim : Claim := by
  intro L hL m
  evas n =>
    apply conclude
    constructor <;>
      evprove =>
        grows unfold [Pack.maxCost, Pack.cost, Pack.fieldCost, Pack.lenCost, Pack.headWidth,
          slotWidth, ports, pages, edges] [hL]

end OAI.Geometry.Langlands.EF.Shrink.Planner
