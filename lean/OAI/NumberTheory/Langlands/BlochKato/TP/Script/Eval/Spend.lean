module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.Copies
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.KerPrice
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber

/-!
# Charging a joint image against a factorization
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

open ArithmeticIntersections Arith
open scoped Ac
open bipro

variable {R : Arith}

variable {D B C : R.Bundle} {J : Type} [Finite J]
  {Y : R.G} {U : R.C} {x : ℝ}

private def net (x : ℝ) (D : R.Bundle) (g : Mor D.gen Y) (V : Sb D.obj) : ℝ :=
  R.deg V.obj - x * rk (g.push (D.fiber V))

private lemma split (hx : x ≤ 0) (V : Sb D.obj) (g : Mor D.gen Y) (b : Mor D.obj B.obj) :
    net x D g V ≤ (R.deg (b.push V).obj - x * R.rk (b.push V).obj) +
      net x D g (V ⊓ b.ker) := by
  have h : D.fiber (V ⊓ b.ker) ≤ D.fiber V := D.monotone_fiber inf_le_left
  have e : gap (D.fiber V) (D.fiber (V ⊓ b.ker)) = R.rk (b.push V).obj := by
    rw [gap_eq, sup_eq_left.mpr h, D.fiber_inf, D.fiber_ker B,
      ← B.rank_fiber, D.fiber_push B, sub_eq_iff_eq_add]
    exact ((len R.G).sb_push_add _ _).symm
  have k := (g.gap_push _ _).trans_eq e
  rw [gap_eq, sup_eq_left.mpr (g.push_mono h)] at k
  rw [R.deg_push]
  unfold net
  linarith only [mul_le_mul_of_nonpos_left k hx]

lemma spend [R.Coherent] (hd : D.Neutral) (hx : x ≤ 0)
    (b : J → Mor D.obj B.obj) (c : Mor D.obj C.obj) (f : Mor B.obj U)
    (hc : (D.map C c).Epic)
    (h : ∀ j, c.ker ≤ (b j ≫ₐ f).ker) :
    -x * rk (lift (fun j => D.map B (b j))).range ≤
      C.deg - x * C.rank + Nat.card J * B.kerCost f x := by
  classical
  let := Fintype.ofFinite J
  let g := lift (fun j => D.map B (b j))
  have aux (s : Finset J) (V : Sb D.obj) (hv : V ≤ c.ker) (hz : ∀ j ∉ s, V ≤ (b j).ker) :
      net x D g V ≤ s.card * B.kerCost f x := by
    induction s using Finset.induction_on generalizing V with
    | empty =>
      have e : g.push (D.fiber V) = ⊥ := by
        apply bot_unique
        rw [Mor.push_le_iff, Mor.pull_bot, Mor.le_ker_iff]
        apply ext_in
        intro j
        rw [Mor.zero_seq, Mor.seq_assoc, lift_proj, ← Mor.le_ker_iff, ← D.fiber_ker B]
        exact D.monotone_fiber (hz j (by simp))
      rw [Finset.card_empty, Nat.cast_zero, zero_mul, net, e, Sb.rk_bot, mul_zero, sub_zero]
      exact hd.obj.nonpos V
    | @insert j s hj ih =>
      rw [Finset.card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
      refine (split (B := B) hx V g (b j)).trans (add_le_add ?_ (ih _ (inf_le_left.trans hv) ?_))
      · apply B.le_kerCost f (b j |>.push V).incl_monic
        rw [← Mor.le_ker_iff, Mor.push_le_iff, ← Mor.ker_seq]
        exact hv.trans (h j)
      · intro i hi
        by_cases he : i = j
        · exact he ▸ inf_le_right
        exact inf_le_left.trans (hz i (by simpa [he] using hi))
  have s := split (B := C) hx ⊤ g c
  nth_rw 1 [net] at s
  rw [D.fiber_top, Mor.push_top, R.deg_top, hd.obj.deg, zero_sub,
    ← neg_mul, Mor.push_top, top_inf_eq] at s
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  refine s.trans (add_le_add ?_ (aux Finset.univ _ le_rfl (by simp)))
  have e : C.fiber c.range = ⊤ := (D.fiber_range C c).trans hc.range
  let := (C.fiber_eq_top _).mp e
  rw [(C.fiber_top_iff_rk _).mp e, C.rank_eq_rk]
  have h := R.deg_nonneg c.range.quot
  rw [R.deg_quot, sub_nonneg] at h
  exact sub_le_sub_right h _

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval
