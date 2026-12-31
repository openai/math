module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.List.Count

/-! Basic properties of high and low lists. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

variable {n : ℕ} {Emb : Type}

namespace Letter

lemma rev_injective : Function.Injective (rev (Emb := Emb)) :=
  Function.LeftInverse.injective rev_rev

lemma count_pair [DecidableEq Emb] (w : List (Letter Emb)) (a : Letter Emb) :
    (pair w).count a = w.count a + w.count a.rev := by
  have h := List.count_map_of_injective w.reverse rev rev_injective a.rev
  rw [rev_rev, List.count_reverse] at h
  rw [pair, List.count_append, h]

lemma count_pairs [DecidableEq Emb] (ws : List (List (Letter Emb))) (a : Letter Emb) :
    (ws.flatMap pair).count a = ws.flatten.count a + ws.flatten.count a.rev := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.flatMap_cons, List.flatten_cons, List.count_append, count_pair, ih]
    omega

end Letter

namespace Lists

variable (d : Lists n Emb)

@[simp] lemma count_low [DecidableEq Emb] (a : Letter Emb) : d.low.count a = n * d.L := by
  rw [low, Letter.count_pairs, d.count_out, d.count_out, ← mul_two,
    Nat.div_mul_cancel (even_iff_two_dvd.mp d.even)]

@[simp] lemma count_high [DecidableEq Emb] (a : Letter Emb) : d.high.count a = n * d.L := by
  rw [high, ← d.count_blocks a]
  induction d.blocks with
  | nil => simp
  | cons b l ih =>
    rw [List.flatMap_cons, List.count_append, List.count_cons, List.count_replicate, ih]
    by_cases h : b = a
    · simp [h, Nat.mul_add, Nat.add_comm]
    · simp [h]

lemma low_perm_high : d.low.Perm d.high := by
  classical
  exact List.perm_iff_count.mpr fun a => by rw [count_low, count_high]

lemma exists_block (a : Letter Emb) : ∃ b : d.Block, d.blocks.get b = a := by
  classical
  apply List.mem_iff_get.mp
  apply List.count_pos_iff.mp
  rw [d.count_blocks]
  exact d.L_pos

lemma pos_val (b : d.Block) (i : Fin n) : (d.pos (b, i)).val = b.val * n + i.val := by
  rw [Nat.mul_comm, Nat.add_comm]
  rfl

lemma ofFn_highLetter : List.ofFn d.highLetter = d.high := by
  have h (b : d.Block) (i : Fin n) (hi : b.val * n + i.val < d.N) :
      d.highLetter ⟨_, hi⟩ = d.blocks.get b := by
    convert d.highLetter_pos b i using 2
    exact Fin.ext (d.pos_val b i).symm
  rw [List.ofFn_mul (m := d.blocks.length) (n := n)]
  simp only [h, List.ofFn_const]
  rw [List.ofFn_comp', List.ofFn_get, high, List.flatMap_def]

@[simp] lemma length_high : d.high.length = d.N := by rw [← ofFn_highLetter, List.length_ofFn]

lemma length_low : d.low.length = d.N := by rw [d.low_perm_high.length_eq, length_high]

@[simp] lemma order_map_letter : d.order.map d.letter = d.low ++ d.high := by
  rw [order, List.map_append, List.map_ofFn, List.map_ofFn]
  change List.ofFn d.low.get ++ List.ofFn d.highLetter = _
  rw [ofFn_highLetter, List.ofFn_get]

lemma nodup_order : d.order.Nodup := by
  simp only [order, List.pairwise_append, List.Nodup, List.pairwise_ofFn]
  refine ⟨fun _ _ h he => ne_of_lt h (Sum.inl.inj he), fun _ _ h he => ne_of_lt h (Sum.inr.inj he),
    fun a ha b hb he => ?_⟩
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hb
  cases he

@[simp] lemma mem_order (i : d.Leg) : i ∈ d.order := by
  cases i <;> simp [order]

end Lists

end OAI.NumberTheory.Langlands.ArithmeticShtukas
