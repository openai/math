module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.Strip
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Degree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowCharge
import OAI.NumberTheory.Langlands.Degree.DegreeProfit

/-!
# One-place leverage of upper supports

Quantitative variant of Q:leverage; e.g., good for relaxed degrees in trimmed ultrapowers.
Profit of A modified in [0,2t/w] at X yields a t-Lipschitz support at X,
tight up to 2ε whenever X already has a t-Lipschitz support tight up to ε.
We use supermodularity to test against comparable cuts.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization

variable {R : Arith} {v : R.Place}
  (s : Specialization v) [s.Good] (A : R.Bundle) [Coherent R]

def leveraged (X : A.Cut) (t : ℝ) : ℝ :=
  (s.strip 0 (2*t/v.weight) A X).form.rep.degree.profit t - t * Ranked.rk X

variable {t : ℝ} (ht : 0 ≤ t)

omit [Coherent R] in
include ht in
private lemma leverage_rk (X : A.Cut) :
    v.weight * Ranked.rk (s.strip 0 (2*t/v.weight) A X) = 2*t * Ranked.rk X := by
  have h : 0 ≤ 2*t/v.weight := div_nonneg (by positivity) v.weight_pos.le
  rw [s.rank_strip, width, sub_zero, max_eq_left h, min_eq_left h, mul_zero, zero_add]
  rw [← mul_assoc, mul_div_cancel₀ _ v.weight_pos.ne']
  rfl

include ht

private lemma leverage_net (X Y : A.Cut) :
    (s.strip 0 (2*t/v.weight) A X).form.rep.degree.net t Y =
    A.d Y + ↑(v.weight * rk (s.strip 0 (2*t/v.weight) A Y ⊓ s.strip 0 (2*t/v.weight) A X) - t * rk Y) := by
  have h : 0 ≤ 2*t/v.weight := div_nonneg (by positivity) v.weight_pos.le
  rw [Degree.net, Bundle.degree_apply]
  change (s.strip _ _ _ _).form.d Y - _ = _
  rw [s.d_lat h A Y _ (by simpa [h] using s.strip_lower 0 (2*t/v.weight) A X) (s.strip_upper _ _ _ _),
      mul_zero, sub_zero, add_sub_assoc, EReal.coe_sub]

private lemma leverage_net_eq (X Y : A.Cut) (hy : X ≤ Y ∨ Y ≤ X) :
    (s.strip 0 (2*t/v.weight) A X).form.rep.degree.net t Y =
    A.d Y + ↑(t * rk X - t * dist Y X) := by
  rw [leverage_net s A ht]
  congr 2
  rw [show dist Y X = rdist Y X from rfl]
  rcases hy with h|h
  · rw [inf_eq_right.mpr (s.monotone_strip _ _ _ h), leverage_rk s A ht]
    rw [rdist_comm Y X, rdist_of_le h]
    ring
  · rw [inf_eq_left.mpr (s.monotone_strip _ _ _ h), leverage_rk s A ht]
    rw [rdist_of_le h]
    ring

theorem d_le_leveraged (X Y : A.Cut) :
    A.d Y ≤ ↑(s.leveraged A X t + t * dist Y X) := by
  have h : 2 * t * rk (Y ⊓ X) ≤
      v.weight * rk (s.strip 0 (2*t/v.weight) A Y ⊓ s.strip 0 (2*t/v.weight) A X) := by
    rw [← leverage_rk s A ht]
    apply mul_le_mul_of_nonneg_left _ v.weight_pos.le
    exact rk_mono (le_inf (s.monotone_strip _ _ _ inf_le_left)
      (s.monotone_strip _ _ _ inf_le_right))
  apply (EReal.addLECancellable_coe (t * rk X - t * dist Y X)).add_le_add_iff_right.mp
  rw [leveraged, ← EReal.coe_add, show ∀ a b c : ℝ, a - b + c + (b - c) = a by intros; ring]
  refine le_trans ?_ ((s.strip 0 (2*t/v.weight) A X).form.rep.degree.net_le_profit t Y)
  rw [leverage_net s A ht]
  apply add_le_add_right
  rw [EReal.coe_le_coe_iff, show dist Y X = rdist Y X from rfl, rdist,
      gap, gap, inf_comm X Y]
  linarith

theorem leveraged_le (X : A.Cut) (d ε : ℝ) (hx : A.d X = d)
    (h : ∀ Y : A.Cut, A.d Y ≤ ↑(d + ε + t * dist Y X)) :
    s.leveraged A X t ≤ d + 2*ε := by
  let D := (s.strip 0 (2*t/v.weight) A X).form.rep.degree
  have hX : D.net t X = ↑(d + t * rk X) := by
    rw [leverage_net_eq s A ht X X (.inl le_rfl), hx,
      dist_self, mul_zero, sub_zero, EReal.coe_add]
  have aux (Y : A.Cut) (hy : X ≤ Y ∨ Y ≤ X) :
      D.net t Y ≤ ↑(d + ε + t * rk X) := by
    rw [leverage_net_eq s A ht X Y hy]
    refine (add_le_add_left (h Y) _).trans ?_
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith
  rw [leveraged, sub_le_iff_le_add]
  refine D.profit_le (fun Y => ?_)
  have k := D.net_supermod t X Y
  rw [hX] at k
  apply (EReal.addLECancellable_coe (d + t * rk X)).add_le_add_iff_left.mp
  refine (k.trans (add_le_add (aux _ (.inl le_sup_left)) (aux _ (.inr inf_le_left)))).trans ?_
  rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
