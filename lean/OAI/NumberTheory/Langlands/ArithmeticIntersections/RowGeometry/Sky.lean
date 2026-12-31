module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.RowGeometry.Grab
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.RowGeometry.Scale.LimitMap
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.RowGeometry.Lower

/-!
# The ambient unbounded lattice

Fix a place, an evaluation, and a sequence of objects. We take the dual
cut lattice of reductions on [-n,0], measured in evaluated ranks, then
use the ultralimit on bounded ranks. The result has the required flow.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.RowGeometry

open Arith Filter
open scoped Ac

variable {R : Arith} {v : R.Place} (e : v.Eval)

def dualMeasure {X : R.C} (hx : v.IsLocal X) : Subrank (Sb X)ᵒᵈ where
  toFun x := e.gap ⊤ x.ofDual
  mono _ _ h := e.gap_mono hx le_rfl h
  mod x y := by
    change e.gap ⊤ (x.ofDual ⊓ y.ofDual) + e.gap ⊤ (x.ofDual ⊔ y.ofDual) = _
    simp only [Place.Eval.gap,top_inf_eq]
    have h := (e.subrank hx).mod x.ofDual y.ofDual
    simp only [Place.Eval.subrank_apply] at h
    linarith

lemma dualMeasure_gap {X : R.C} (hx : v.IsLocal X) (x y) :
    (dualMeasure e hx).gap x y = e.gap y.ofDual x.ofDual := by
  rw [e.gap_eq hx y.ofDual x.ofDual,sup_comm]
  change e.gap ⊤ x.ofDual - e.gap ⊤ (x.ofDual ⊔ y.ofDual) = _
  simp only [Place.Eval.gap,top_inf_eq]
  ring

variable (X : ℕ → R.C)

abbrev Slice (v : R.Place) (X : ℕ → R.C) (n : ℕ) := (Cuts v n (X n))ᵒᵈ

def meter : Scale (Slice v X) where
  r _ := dualMeasure e (v.isLocal_reduce ..)
  zero _ := e.gap_of_le le_rfl

lemma meter_gap (n x y) :
    ((meter e X).r n).gap x y = e.gap y.ofDual x.ofDual :=
  dualMeasure_gap e (v.isLocal_reduce ..) x y

abbrev Sky := (meter e X).Space

namespace Sky

def dropFn (z : ℝ) (n : ℕ) (x : Slice v X n) : Slice v X n :=
  OrderDual.toDual (grab v n z x.ofDual)

lemma drop_contract (z : ℝ) :
    (meter e X).Contract (meter e X) (dropFn (v := v) X z) where
  bot n := congrArg OrderDual.toDual grab_top
  sup n x y := congrArg OrderDual.toDual (grab_inf x.ofDual y.ofDual)
  gap_le n x y := by rw [meter_gap,meter_gap]; exact gap_grab e y.ofDual x.ofDual

instance : Flow (Sky e X) where
  rk_bot := (meter e X).rank_bot
  skip z := (meter e X).lift (meter e X) (dropFn X z)
  sends _ := (drop_contract e X _).sends
  skip_zero a := by
    have h := (meter e X).rep_out a
    refine ((drop_contract e X 0).map h).of_eq h (Eventually.of_forall fun n => ?_)
    unfold dropFn
    rw [grab_zero]
    simp [slide]
  skip_skip {z t} z0 t0 a := by
    have h := (meter e X).rep_out a
    refine ((drop_contract e X t).map ((drop_contract e X z).map h)).of_eq
      ((drop_contract e X (z+t)).map h) (Eventually.of_forall fun n => ?_)
    exact congrArg OrderDual.toDual (grab_comp z0 t0 (le_add_of_nonneg_right t0)
      (le_add_of_nonneg_right z0) _)
  exists_killed {d} _ := by
    apply (drop_contract e X d).exists_killed
    intro n x
    obtain ⟨y,le,k,a⟩ := grab_killed (r := n) (z := d) e x.ofDual
    exact ⟨OrderDual.toDual y,le,congrArg OrderDual.toDual k,a⟩

variable {X} {Y : ℕ → R.C} (f : ∀ n, Mor (X n) (Y n))

def pullFn (n : ℕ) (x : Slice v Y n) : Slice v X n :=
  OrderDual.toDual ((mp v n (f n)).pull x.ofDual)

def pull : Sky e Y → Sky e X := (meter e Y).lift (meter e X) (pullFn f)

lemma pull_contract : (meter e Y).Contract (meter e X) (pullFn f) where
  bot n := congrArg OrderDual.toDual (Mor.pull_top _)
  sup n x y := congrArg OrderDual.toDual (Mor.pull_inf _ x.ofDual y.ofDual)
  gap_le n x y := by
    rw [meter_gap,meter_gap]
    exact e.gap_pull (v.isLocal_reduce ..) (v.isLocal_reduce ..) _ y.ofDual x.ofDual

lemma pull_commutes : Commutes (pull e f) where
  toSends := (pull_contract e f).sends
  skip_map {d} _ a := by
    have h := (meter e Y).rep_out a
    exact ((drop_contract e X d).map ((pull_contract e f).map h)).of_eq
      ((pull_contract e f).map ((drop_contract e Y d).map h))
      (Eventually.of_forall fun n => congrArg OrderDual.toDual (grab_pull (f n) _))

end Sky
end OAI.NumberTheory.Langlands.ArithmeticIntersections.RowGeometry
