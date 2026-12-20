module
public import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.LinearCombination

/-!
# Stair lemma

The real-variable argument entering the balanced-cut degree inequality.
-/

namespace OAI.NumberTheory.BSD.RADCOM.Renew
open Filter Topology

private theorem monotone_bisect (g m : ℝ → ℝ)
    (inc : ∀ s t, s ≤ t → g s - g t ≤ (t - s) * (m s - m t)) :
    Monotone g := by
  have all (n : ℕ) (s t : ℝ) (h : s ≤ t) :
      2^n * (g s - g t) ≤ (t - s) * (m s - m t) := by
    induction n generalizing s t with
    | zero => rw [pow_zero, one_mul]; exact inc s t h
    | succ n ih =>
      have hu : s ≤ (s+t)/2 := by linear_combination h / 2
      have hv : (s+t)/2 ≤ t := by linear_combination h / 2
      rw [pow_succ]
      linear_combination 2 * ih _ _ hu + 2 * ih _ _ hv
  intro s t h
  by_contra! hlt
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((t-s) * (m s - m t) / (g s - g t))
    (show (1:ℝ) < 2 from one_lt_two)
  exact ((div_lt_iff₀ (sub_pos.mpr hlt)).mp hn).not_ge (all n s t h)

/-- Let `P` be a feasible interval/domain, and consider two scores d and e on it.
Think both affine in t (strike). Score d at t has maximum at hi(t), antitone.
Increment hyp: e-increments are bounded by maximal d-increments times a constant K.
Balance hyp: switching to a lower strike increases relative e by at most h
times the increase in relative d (at the new optimizer of d).
Conclusion: relative e on top is bounded by h times the relative maximum of d.
The coefficient K has vanished!

We use this to prove a degree inequality for a balanced cut in a tensor product.
Then d is ordinary score on an interval on one factor; e a corrected degree
on intersections with that cut; balance is a rank inequality on all those intersections.
-/
public theorem stair {L : Type*} [LE L] {a b : L} {P : L → Prop}
    {h K : ℝ}
    (d e : ℝ → L → ℝ) (m H : ℝ → ℝ) (hi : ℝ → L)
    (hh : 0 ≤ h) (hK : 0 ≤ K) (ha : P a) (hb : P b)
    (step : ∀ {x y}, P x → P y → x ≤ y → ∀ t,
      ∃ z, P z ∧ e t y - e t x ≤ K * (d t z - d t x))
    (ok : ∀ t, P (hi t))
    (lo : ∀ t, a ≤ hi t)
    (up : ∀ t, hi t ≤ b)
    (anti : ∀ s t, s ≤ t → hi t ≤ hi s)
    (bound : ∀ t {z}, P z → d t z - d t a ≤ H t)
    (tail : Tendsto H atTop (𝓝 0))
    (slope : ∀ s t, d s (hi t) - d s a = H t + (t-s) * m t)
    (balance : ∀ s t, s ≤ t →
      e s (hi s) - e s a ≤ e t (hi s) - e t a + h * ((t-s) * m s)) (t : ℝ) :
    e t b - e t a ≤ h * H t := by
  have drop {y} (hy : P y) (s) (hs : hi s ≤ y) : e s y ≤ e s (hi s) := by
    obtain ⟨z,hz,he⟩ := step (ok s) hy hs s
    linear_combination he + K * bound s hz - K * slope s s
  let g (s) := e s (hi s) - e s a - h * H s
  have mono : Monotone g := by
    apply monotone_bisect g (fun s => h * m s)
    intro s u hu
    unfold g
    linear_combination drop (ok s) u (anti s u hu) + balance s u hu +
      h * (bound s (ok u) - slope s u)
  have gt : g t ≤ 0 := by
    rw [← mul_zero (K-h)]
    apply ge_of_tendsto (tail.const_mul _)
    filter_upwards [eventually_ge_atTop t] with s hs
    change g t ≤ _
    apply (mono hs).trans
    obtain ⟨z,hz,he⟩ := step ha (ok s) (lo s) s
    unfold g
    linear_combination he + K * bound s hz
  exact (sub_le_sub (drop hb t (up t)) le_rfl).trans (sub_nonpos.mp gt)

end OAI.NumberTheory.BSD.RADCOM.Renew
