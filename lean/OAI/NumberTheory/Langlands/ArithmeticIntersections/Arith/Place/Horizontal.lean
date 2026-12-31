module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Twist
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowRat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.BundleMove
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.GraphRat

/-!
# Horizontal specialization and negative shift

For Paper 1 existence: a horizontal specialization of a rational graph forces
the second projection on its domain to factor through a negative shift.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac


variable {R : Arith} {v : R.Place} {A B : R.Bundle} {f : Mor A.gen B.gen} {t : ℝ}

lemma spRat_bot (v : R.Place) (a b : ℝ) (A : R.Bundle) : v.spRat a b A ⊥ = ⊥ := by
  rw [spRat, Bundle.sat_bot, AF.sub_bot]

lemma spRat_top (v : R.Place) (a b : ℝ) (A : R.Bundle) : v.spRat a b A ⊤ = ⊤ := by
  rw [spRat, Bundle.sat_top, AF.sub_top]

lemma of_reduce_zero (ht : 0 ≤ t) (f : Mor A.obj B.obj) (h : (v.reduce 0 t).map f = 0) :
    A.Budget B (A.map B f) (-v.twist t) := by
  have sq := v.proj_nat 0 t f
  rw [h, Mor.seq_zero] at sq
  have m := v.proj_short ht B.obj
  have i : (A.shift v t).Integral (B.shift v 0) (A.map B f) := by
    refine ⟨m.exact.lift m.monic _ sq, ?_⟩
    let x := m.exact.lift m.monic _ sq
    have e := (A.shift v t).map_seq (B.shift v 0) (B.shift v t) x (v.trans 0 t _)
    rw [v.map_trans ht B, Mor.seq_aid] at e
    rw [← e, ExactA.lift_seq, v.map_shift_map t A B]
  change (A.twist (v.twist t)).Budget B _ (v.twist 0) at i
  rwa [Bundle.budget_twist_left, twist_zero, zero_sub] at i

lemma horizontal (ht : 0 ≤ t) (k : (A.bip B).Rational f.graph)
    (eq : v.spRat 0 t (A.bip B) f.graph = v.spRat 0 t (A.bip B) (Mor.graph 0))
    {L : Form A.gen} (hl : L ≤ A.form) (hi : L.Integral B.form f) :
    L.Integral ((-v.twist t).form +ᵥ B.form) f := by
  rw [← L.form_rep] at hl hi ⊢
  rw [Form.le_iff, Bundle.integral_form] at hl
  rw [Bundle.integral_form] at hi
  let C := L.rep
  obtain ⟨a, ha⟩ : C.Integral A (aid _) := hl
  obtain ⟨b, hb⟩ : C.Integral B f := hi
  have s := v.push_spRat_le 0 t C.rational_top k (bip.lift a b) (by
    rw [Mor.push_top, Bundle.map_lift, ha, hb, bip.range_graph])
  rw [spRat_top, eq] at s
  have m := v.push_spRat_le 0 t (A.rat_zero B) B.rational_bot bip.snd (by
    rw [Bundle.map_snd, ← bip.range_graph, ← Mor.range_seq, bip.lift_snd, Mor.range_zero])
  have p := (Mor.push_mono _ s).trans m
  rw [← Mor.seq_push, ← AF.map_seq, bip.lift_snd, Mor.push_top, spRat_bot,
    ← Mor.ker_aid, Mor.range_le_ker_iff, Mor.seq_aid] at p
  have q := of_reduce_zero (A := C) (B := B) ht b p
  rw [hb, Bundle.budget_form_iff] at q
  exact q

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
