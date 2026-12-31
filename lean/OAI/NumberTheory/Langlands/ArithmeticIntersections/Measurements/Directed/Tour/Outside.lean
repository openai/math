module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.System
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ManyTwist
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TwistAway

/-!
# Measured costs and outside budgets
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Tour
open Arith
open scoped Ac

variable {R : Arith} {W : Set R.Place} {ι : Type} [Fintype ι] (t : Tour W ι)

/-- Admissible cost: maps with this budget are among our bounded maps. -/
structure AllowedCost (W : Set R.Place) (D : R.Twist) : Prop where
  bounded : ∃ E, 0 ≤ E ∧ D ≤ E
  enlarge : ∀ v ∈ W, ∃ E a, 0 ≤ E ∧ D ≤ E ∧ E.Split v a

variable {D E : R.Twist}

lemma AllowedCost.bounds (h : AllowedCost W D) {X Y : R.Bundle} {f}
    (hf : X.Budget Y f D) : Bundle.InBounds W X Y f where
  effective := by
    obtain ⟨_, hp, hle⟩ := h.bounded
    exact ⟨_, hp, hf.mono hle⟩
  split v hv := by
    obtain ⟨_, _, hp, hle, hs⟩ := h.enlarge v hv
    exact ⟨_, _, hp, hf.mono hle, hs⟩

lemma allowedCost_zero : AllowedCost W (0 : R.Twist) :=
  ⟨⟨_, le_rfl, le_rfl⟩, fun _ _ => ⟨_, _, le_rfl, le_rfl, Twist.split_zero⟩⟩

lemma AllowedCost.add (h : AllowedCost W D) (k : AllowedCost W E) :
    AllowedCost W (D + E) where
  bounded := by
    obtain ⟨_, hp, hle⟩ := h.bounded
    obtain ⟨_, kp, kle⟩ := k.bounded
    exact ⟨_, add_nonneg hp kp, add_le_add hle kle⟩
  enlarge v hv := by
    obtain ⟨_, _, hp, hle, hs⟩ := h.enlarge v hv
    obtain ⟨_, _, kp, kle, ks⟩ := k.enlarge v hv
    exact ⟨_, _, add_nonneg hp kp, add_le_add hle kle, hs.add ks⟩

variable (pw : W.Pairwise Place.Coprime)

include pw in
lemma allowedCost_place (v : W) (a : ℝ) : AllowedCost W (v.val.twist a) := by
  have hp := v.val.twist_nonneg (le_max_left 0 a)
  have hle := v.val.twist_mono (le_max_right 0 a)
  refine ⟨⟨_, hp, hle⟩, fun w hw => ?_⟩
  by_cases e : w = v.val
  · subst w; exact ⟨_, _, hp, hle, Twist.split_path _⟩
  · exact ⟨_, _, hp, hle, (pw hw v.prop e).twist_split _⟩

/-- Arbitrary measured coefficients. -/
abbrev measured : (ι → ℝ) →+ R.Twist :=
  manyTwist (fun i => (t.spot i).val)

include pw in
lemma allowedCost_measured (b) : AllowedCost W (t.measured b) := by
  rw [measured, manyTwist_apply]
  exact Finset.sum_induction _ _ (fun _ _ => AllowedCost.add) allowedCost_zero
    (fun _ _ => allowedCost_place pw _ _)

include pw in
lemma split_measured (b) (i) : (t.measured b).Split (t.spot i).val (b i) := by
  classical
  rw [measured, manyTwist_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  nth_rw 2 [← add_zero (b i)]
  refine Twist.Split.add (Twist.split_path _) ?_
  refine Finset.sum_induction _ (fun D : R.Twist => D.Split (t.spot i).val 0) ?_ Twist.split_zero ?_
  · intro _ _ h k; simpa only [add_zero] using h.add k
  · intro j hj
    apply Place.Coprime.twist_split
    refine pw (t.spot i).prop (t.spot j).prop (fun e => Finset.ne_of_mem_erase hj ?_)
    exact t.inj (Subtype.ext e.symm)

structure Outside (D : R.Twist) : Prop extends AllowedCost W D where
  split : ∀ i, D.Split (t.spot i).val 0

lemma outside_zero : t.Outside 0 := ⟨allowedCost_zero, fun _ => Twist.split_zero⟩

lemma outside_total (D) (b) : t.outside (D + t.measured b) b = D.deg := by
  rw [Tour.outside, Twist.deg_add, measured, deg_manyTwist]
  exact add_sub_cancel_right _ _

variable {t} {b c : ι → ℝ}

include pw in
lemma Outside.cost (ho : t.Outside D) (b) : AllowedCost W (D + t.measured b) :=
  ho.toAllowedCost.add (t.allowedCost_measured pw b)

variable (t) {X Y X' Y' : R.boundCat W}

/-- Flat integrality for an outside twist plus arbitrary measured coefficients. -/
def Paid (f : Mor X Y) (D : R.Twist) (b : ι → ℝ) : Prop :=
  Bundle.Budget X Y f.1 (D + t.measured b)

variable {t} {f : Mor X Y}

include pw in
lemma Paid.budget (h : t.Paid f D b) (ho : t.Outside D) :
    t.Budget f (D + t.measured b) b where
  pays := h
  bounded := (ho.cost pw b).bounded
  split i := by
    simpa only [zero_add] using (ho.split i).add (t.split_measured pw b i)

/-- In particular, model changes paid by measured places only
can be absorbed without changing the outside twist. -/
lemma Paid.seq {g : Mor Y X'} (h : t.Paid f D b) (k : t.Paid g E c) :
    t.Paid (f ≫ₐ g) (D + E) (b + c) := by
  rw [Paid, map_add, add_add_add_comm]
  exact Bundle.Budget.seq h k

lemma Paid.tensor {g : Mor X' Y'} (h : t.Paid f D b) (k : t.Paid g E c) :
    t.Paid (f ⊗ₐ g) (D + E) (b + c) := by
  rw [Paid, map_add, add_add_add_comm]
  exact Bundle.Budget.tensor h k

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Tour
