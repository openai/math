module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutSize
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-!
# Rank calculations for horizontal purity

Basic estimates for a seam comparison: given a relation (`D`), compare
its two projections (modulo `L` and `M`). Also an observation on triples
that distribute if trace scales.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.HoriPure

open ArithmeticIntersections.Packet

variable {S : RankPP Mat ℝ}

/-- Comparing `x` into `u`: how much of the seam `D`, restricted to `x`
modulo `L`, does not go into `u` modulo `M`. -/
def spill (D L M x u : Cut S) : ℝ :=
  (D ⊓ (x ⊔ L)).gap (u ⊔ M)

theorem meet_join_gap (x y z : Cut S) :
    (z ⊓ (x ⊔ y)).gap ((z ⊓ x) ⊔ (z ⊓ y)) =
      ((z ⊔ x) ⊓ (z ⊔ y)).gap (z ⊔ (x ⊓ y)) := by
  have le : (z ⊓ x) ⊔ (z ⊓ y) ≤ z ⊓ (x ⊔ y) :=
    sup_le (inf_le_inf_left _ le_sup_left) (inf_le_inf_left _ le_sup_right)
  have le' : z ⊔ (x ⊓ y) ≤ (z ⊔ x) ⊓ (z ⊔ y) :=
    le_inf (sup_le_sup_left inf_le_left _) (sup_le_sup_left inf_le_right _)
  rw [Cut.gap_of_ge le, Cut.gap_of_ge le', Cut.rk_inf z (x ⊔ y),
    Cut.rk_sup (z ⊓ x), inf_inf_inf_comm, inf_idem]
  rw [Cut.rk_inf (z ⊔ x), sup_sup_sup_comm, sup_idem,
    Cut.rk_sup z x, Cut.rk_sup z y, Cut.rk_sup z (x ⊓ y), Cut.rk_sup x y]
  ring

variable {x y z u v D L M : Cut S}

/-- Joins incur extra error at most the deficiency of the left projection. -/
theorem spill_sup_le {T : Cut S} (dx : x ≤ T) (dD : D ≤ T) (dL : L ≤ T) :
    spill D L M (x ⊔ y) (u ⊔ v) ≤
      T.gap (D ⊔ L) + (spill D L M x u + spill D L M y v) := by
  have xx : x ⊔ y ⊔ L = (x ⊔ L) ⊔ (y ⊔ L) := by
    rw [sup_sup_sup_comm x L, sup_idem]
  have uu : u ⊔ v ⊔ M = (u ⊔ M) ⊔ (v ⊔ M) := by
    rw [sup_sup_sup_comm u M, sup_idem]
  unfold spill
  rw [xx, uu]
  refine (Cut.gap_triangle _ _ _).trans (add_le_add ?_ (Cut.gap_sup ..))
  rw [meet_join_gap]
  exact Cut.gap_mono (inf_le_left.trans (sup_le dD (sup_le dx dL)))
    (sup_le_sup le_rfl (le_inf le_sup_right le_sup_right))

theorem spill_inf_le (dis : (u ⊓ v) ⊔ M = (u ⊔ M) ⊓ (v ⊔ M)) :
    spill D L M (x ⊓ y) (u ⊓ v) ≤ spill D L M x u + spill D L M y v := by
  unfold spill
  rw [dis]
  refine (Cut.gap_mono_left ?_ _).trans (Cut.gap_inf ..)
  exact le_inf (inf_le_inf le_rfl (sup_le_sup inf_le_left le_rfl))
    (inf_le_inf le_rfl (sup_le_sup inf_le_right le_rfl))

theorem spill_self_le (dis : (D ⊓ L) ⊔ x = (D ⊔ x) ⊓ (L ⊔ x)) :
    spill D L M x x ≤ (D ⊓ L).gap M := by
  unfold spill
  rw [sup_comm x M, sup_comm x L]
  calc
    _ ≤ ((D ⊔ x) ⊓ (L ⊔ x)).gap (M ⊔ x) :=
      Cut.gap_mono_left (inf_le_inf le_sup_left le_rfl) _
    _ ≤ _ := by
      rw [← dis]
      simpa using Cut.gap_sup (D ⊓ L) M x x

/-- The upper bound for the sweep test. -/
theorem sweep_upper (D L M x t y : Cut S) :
    (x ⊓ D).gap (y ⊔ M) ≤ (x ⊔ L).gap (t ⊔ L) + spill D L M t y := by
  unfold spill
  rw [inf_comm x]
  refine (Cut.gap_triangle ..).trans (add_le_add ?_ le_rfl)
  refine (Cut.gap_mono_left (inf_le_inf le_rfl (le_sup_left (b := L))) _).trans ?_
  simpa using Cut.gap_inf D D (x ⊔ L) (t ⊔ L)

/-- Each step in the lower bound for the sweep test. -/
theorem sweep_step {z' : Cut S} (dz' : z' ≤ z) (le : z' ≤ x ⊓ D) :
    z'.gap (y ⊔ M) ≤ (x ⊓ D).gap (y ⊔ M) - (x ⊓ D).gap ((y ⊔ z) ⊔ M) := by
  let u := (x ⊓ D) ⊓ ((y ⊔ z) ⊔ M)
  have lo : z' ≤ u := le_inf le (dz'.trans <| le_sup_right.trans le_sup_left)
  refine (Cut.gap_mono_left lo _).trans ?_
  unfold u
  rw [Cut.gap_def, inf_assoc (x ⊓ D),
    inf_of_le_right (show y ⊔ M ≤ (y ⊔ z) ⊔ M from sup_le_sup le_sup_left le_rfl),
    Cut.gap_def, Cut.gap_def]
  exact le_of_eq (by ring)

/-- A scaled trace in an interval. -/
def Traces (I : Ivl S) (z : Cut S) (c : ℝ) (x : Cut S) : Prop :=
  I.size (x ⊓ z) = I.size x * c

namespace Traces

variable {I : Ivl S} {c : ℝ}

/-- The image modulo the tracing cut has complementary scaling (when in the interval). -/
theorem sup_gap (hy : Traces I z c y) (hs : Traces I z c (x ⊔ y)) :
    (x ⊔ z).gap (y ⊔ z) = x.gap y * (1 - c) := by
  unfold Traces at hy hs
  have first : (x ⊔ z).gap (y ⊔ z) =
      I.size ((x ⊔ y) ⊔ z) - I.size (y ⊔ z) := by
    rw [← show x ⊔ z ⊔ (y ⊔ z) = x ⊔ y ⊔ z by rw [sup_sup_sup_comm, sup_idem]]
    rw [I.size_sup, add_sub_cancel_right]
  rw [first, I.size_sup (x ⊔ y), I.gap_eq_size_sub_size, hs,
    I.size_sup y z, I.gap_eq_size_sub_size, hy, I.size_sup x y]
  ring

/-- Taking image modulo the tracing cut preserves meets on the pair.
Here the tracing cut is `z`. -/
theorem sup_inf_distrib (hx : Traces I z c x)
    (hy : Traces I z c y) (hs : Traces I z c (x ⊔ y))
    (hi : Traces I z c (x ⊓ y)) :
    (x ⊓ y) ⊔ z = (x ⊔ z) ⊓ (y ⊔ z) := by
  have tr : Traces I z c (x ⊔ (x ⊓ y)) := by simpa using hx
  have e : x.gap (x ⊓ y) = x.gap y := by
    rw [Cut.gap_def, ← inf_assoc, inf_idem, Cut.gap_def]
  have a : (x ⊓ y) ⊔ z ≤ x ⊔ z := sup_le_sup inf_le_left le_rfl
  refine Ivl.eq_of_le_of_size_ge (I := I) (le_inf a (sup_le_sup inf_le_right le_rfl)) ?_
  have f := sup_gap hi tr
  rw [I.gap_eq_size_sub_size, inf_of_le_right a, e,
    ← sup_gap hy hs, I.gap_eq_size_sub_size] at f
  exact (sub_right_inj.mp f).ge

theorem inf_gap (hx : Traces I z c x) (hi : Traces I z c (x ⊓ y)) :
    (x ⊓ z).gap y = x.gap y * c := by
  unfold Traces at hx hi
  rw [I.gap_eq_size_sub_size, inf_right_comm, hx, hi, ← sub_mul,
    ← I.gap_eq_size_sub_size]

variable {d e f : ℝ}

theorem left_inf_sup_distrib (hx : Traces I x c z)
    (hy : Traces I y d z) (hs : Traces I (x ⊔ y) e z)
    (hi : Traces I (x ⊓ y) f z) (sum : e + f = c + d) :
    z ⊓ (x ⊔ y) = (z ⊓ x) ⊔ (z ⊓ y) := by
  symm
  refine Ivl.eq_of_le_of_size_ge (I := I)
    (sup_le (inf_le_inf le_rfl le_sup_left) (inf_le_inf le_rfl le_sup_right)) ?_
  unfold Traces at *
  apply le_of_eq
  apply add_right_cancel (b := I.size ((z ⊓ x) ⊓ (z ⊓ y)))
  rw [I.size_sup_add_size_inf, inf_inf_inf_comm, inf_idem, hs, hi, hx, hy,
    ← mul_add, sum, mul_add]

theorem left_sup_inf_distrib (hx : Traces I x c z)
    (hy : Traces I y d z) (hs : Traces I (x ⊔ y) e z)
    (hi : Traces I (x ⊓ y) f z) (sum : e + f = c + d) :
    (x ⊓ y) ⊔ z = (x ⊔ z) ⊓ (y ⊔ z) := by
  rw [sup_comm, sup_comm x z, sup_comm y z]
  refine le_antisymm (le_inf (sup_le_sup le_rfl inf_le_left) (sup_le_sup le_rfl inf_le_right)) ?_
  rw [← Cut.gap_eq_zero, ← meet_join_gap, left_inf_sup_distrib hx hy hs hi sum, Cut.gap_self]

theorem gap_strip (hz : Traces I z c y)
    (hm : Traces I M d y) (hs : Traces I (z ⊔ M) (c + d) y)
    (hi : z ⊓ M = I.lo) (lo : I.lo ≤ y)
    (hx : Traces I z c x) (hxy : Traces I z c (x ⊓ y)) :
    (x ⊓ z).gap (y ⊔ M) = x.gap y * c := by
  have ti : Traces I (z ⊓ M) 0 y := by
    unfold Traces
    rw [hi, inf_of_le_right lo, I.size_lo, mul_zero]
  have e := left_sup_inf_distrib hz hm hs ti (add_zero _)
  rw [hi, sup_of_le_right lo, sup_comm M] at e
  rw [← inf_gap hx hxy, Cut.gap_def, Cut.gap_def]
  have xy : x ⊓ z ≤ z ⊔ y := inf_le_right.trans le_sup_left
  nth_rw 2 [e]
  rw [← inf_assoc (x ⊓ z) (z ⊔ y), inf_of_le_left xy]

end Traces

end OAI.NumberTheory.Langlands.BlochKato.HoriPure
