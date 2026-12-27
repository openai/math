module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent.Desk.Shield
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent.Quite

/-!
# Near-full entropy of exact pairs

Combines filling, bootstrapping and interpolation in radius.

Use j for the reduction depth and n for trial precision. Radius
p^j, increased by a polylog (on log scale); precision n=cj chosen
large enough compared with j that all conditions apply. Charge by
capacity from the whole stack of pairs to the approximate pairs and
from these to exact pairs, keeping discrepancy bounded by 1.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent
open _root_.CategoryTheory CategoryTheory Probe RAb P3.Vol P2 SharedCat Real Filter
open scoped ENNReal

namespace Desk
open Ops

variable {r : Realization} {p : Nat.Primes} {x y : Type} [Fintype x] [Fintype y]
  {D : Desk r p x y} {k d w : ℕ}

def loss (d : ℕ) := max 1 d + 1

lemma enlarge (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ s : ℝ,
      n * exp (s + polylog d n) ≤ exp (s + polylog (loss d) n) := by
  have h := event_polylog_add id 1 d
  simp only [comap_id, id_eq] at h
  filter_upwards [h, eventually_gt_atTop 0] with n bound hn s
  conv => lhs; lhs; rw [← exp_log (show 0 < (n:ℝ) by positivity)]
  rw [← exp_add, exp_le_exp, add_left_comm]
  exact add_le_add le_rfl (by simpa [polylog, loss] using bound)

lemma close_enough :
    ∀ᶠ n : ℕ in atTop, ∀ s : ℝ, s ≤ n / 2 →
      n * exp (s + -n) ≤ 1 := by
  filter_upwards [polylog_small 1 (show (0:ℝ) < 1/2 by norm_num),
    eventually_gt_atTop 0] with n bound hn s hs
  conv => lhs; lhs; rw [← exp_log (show 0 < (n:ℝ) by positivity)]
  rw [← exp_add, exp_le_one_iff]
  rw [polylog, pow_one] at bound
  linarith

lemma charge (reads : D.Reads) (ok : ∀ᶠ n in atTop, Nonempty (D.Round k d w n)) :
    ∀ᶠ n : ℕ in atTop, ∀ (T : D.Team k d w n) (s : ℝ), s ≤ n / 2 →
      s ≤ n * log p.val / 4 →
      h (T.stack s) (D.target (exp (s + polylog (loss d) n))) ≤ trialCost n + fees n := by
  filter_upwards [bootstrap reads ok, enlarge d, close_enough,
    polylog_small (loss d) (div_pos (log_prime p) (by norm_num : (0:ℝ)<4)),
    Rota.eventually_trial_size w, flake_mul_trial 2, eventually_ge_atTop 4]
    with n boot enc close poly size cost hn T s hs hs'
  refine (h_triangle ..).trans (add_le_add ?_ (boot _ (by linarith)))
  refine (h_anti_right _ ?_).trans ((T.stack_cost s).trans (le_trans ?_ cost))
  · have size' : Rota.trials w n * (w:ℝ) ≤ n := by exact_mod_cast size
    refine D.approx_mono (le_trans ?_ (enc s)) (le_trans ?_ (close s hs)) _
    all_goals rw [← mul_assoc]; gcongr
  · rw [← mul_assoc, ← mul_assoc]
    gcongr
    exact_mod_cast (show Rota.trials w n * w * 4 ≤ n^2 by rw [sq]; gcongr)

lemma progression (reads : D.Reads) (ok : ∀ᶠ n in atTop, Nonempty (D.Team k d w n))
    (c : ℕ) (high : 4 ≤ c) (fast : log p.val ≤ c / 2) :
    ∀ᶠ j in atTop, ENNReal.ofReal (Rota.mass p y j) ≤
        (ENNReal.ofReal (Rota.mass p y (k+1)) + (bank + bank)) +
        h (D.target (exp (j * log p.val + polylog (loss d) (j*c)))) 0 := by
  have each : ∀ᶠ n in atTop, Nonempty (D.Round k d w n) :=
    ok.mono fun _ ⟨T⟩ => ⟨T.round 0⟩
  have jc (j : ℕ) : j ≤ j*c := Nat.le_mul_of_pos_right _ (by omega)
  have t : Tendsto (fun j => j*c) atTop atTop := tendsto_atTop_mono jc tendsto_id
  filter_upwards [t.eventually ok, t.eventually (charge reads each), eventually_gt_atTop 0]
    with j ⟨T⟩ cost hj
  rw [add_assoc]
  refine (T.stack_count (jc j)).trans (add_le_add le_rfl ((h_triangle ..).trans
    (add_le_add ((cost T _ ?_ ?_).trans
      (add_le_add (ENNReal.le_tsum _) (fees_le (lt_of_lt_of_le hj (jc j))))) le_rfl)))
  · rw [Nat.cast_mul, mul_div_assoc]
    gcongr
  · rw [le_div_iff₀ (by norm_num), mul_right_comm, Nat.cast_mul]
    have := log_prime p
    gcongr
    exact_mod_cast high

/-- From the approximation theorem: at log radius t, exact lattice pairs
with bounded discrepancy have entropy at least d t − (log t)^e eventually. -/
theorem target_growth (D : Desk r p x y) (reads : D.Reads) (ok : (r.lie p).Teams D.E D.cp D.cr) :
    Quite (fun t => D.target (exp t)) (Fintype.card y) := by
  obtain ⟨k,d,w,hw,get⟩ := ok
  have teams : ∀ᶠ n in atTop, Nonempty (D.Team k d w n) :=
    get.mono fun _ ⟨t,h⟩ => ⟨⟨hw,t,h⟩⟩
  obtain ⟨c,hc⟩ := exists_nat_gt (max (2 * log p.val) 4)
  obtain ⟨fast,high⟩ := max_lt_iff.mp hc
  have b := progression reads teams c (by exact_mod_cast high.le) (by linarith)
  exact Quite.of (fun _ _ h => D.target_mono (exp_le_exp.mpr h)) (by positivity)
    (log_prime p) (loss d) c (by simp [bank_fin]) b

end Desk

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent
