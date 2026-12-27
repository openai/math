module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent.Round
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Flake
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Sequential
import Mathlib.Analysis.PSeries

/-!
# Passing from approximate to exact pairs

Around any sufficiently large starting precision, impose bounds
from trials at all dyadically increasing precisions, at summable
cost. A pair already correct to precision m passes these tests
(at precision 3m) only if it's correct to precision 2m. Key:
fx-By vanishes, being small enough at p and infinity simultaneously.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent
open _root_.CategoryTheory CategoryTheory Probe RAb P3.Vol P2 SharedCat Real Filter
open scoped ENNReal

namespace Desk
open Ops

variable {r : Realization} {p : Nat.Primes} {x y : Type} [Fintype x] [Fintype y]
  {D : Desk r p x y} {k d w n m : ℕ}

/-- Finite coordinates recover the projector. -/
def Reads (D : Desk r p x y) :=
  ∃ m : Matrix x y (r.F p), m * D.cp = D.E.map (r.af p)

def Allows (D : Desk r p x y) (a : ℕ) :=
  ∀ {m : ℕ} {U} {z : A r p x U}, a ≤ m →
    vfin (D.E.map (r.af p)) z = z → depth r p y m (vfin D.cp z) → depth r p x (m-a) z

lemma Reads.allows (reads : D.Reads) : ∃ a, D.Allows a := by
  obtain ⟨B, e⟩ := reads
  obtain ⟨a, clear⟩ := r.clear_finite p (fun i : x × y => B i.1 i.2)
  refine ⟨a, ?_⟩
  intro m U z ge fix deep
  rw [← depth_add a, Nat.add_sub_of_le ge]
  have h := vfin_depth (m := p.val ^ a • B) (fun i j => clear (i,j)) deep
  rwa [map_nsmul, nsmul_apply, ← comp_apply, ← vfin_mul, e, fix] at h

namespace Round

variable (T : D.Round k d w n)

section
variable {U : r.sat.C} {z : Docket r x y U}

lemma proj_comm (i) :
    T.v i x ≫ vfin (D.E.map (r.af p)) =
    vfin (D.E.map (r.af p)) ≫ T.v i x := by
  rw [← vfin_mul, ← vfin_mul]
  exact congrArg vfin (T.centralE i).eq.symm

lemma back (i) (good : D.congr m z) (hm : m ≤ n) (hy : T.test i z.2)
    {a} (ok : D.Allows a) (ge : a ≤ m) :
    depth r p x (m-a) (ad r p x (T.q i x z.1 - rat (T.X i) z.2)) := by
  rw [PreAb.Hom.app_sub, ← comp_apply, T.square, comp_apply]
  apply ok ge
  · rw [PreAb.Hom.app_sub, ← comp_apply, T.proj_comm, comp_apply,
      ← ad_rat, D.fixed_iff.mp good.1, ← ad_rat,
      ← comp_apply (rat (T.X i)), ← rat_mul, T.proj]
  · rw [PreAb.Hom.app_sub, ← comp_apply, T.commute, comp_apply]
    have err' := T.integral i m (Part.mem_image _ (show depth r p y m
      (vfin D.cp (ad r p x z.1) - ad r p y z.2) from good.2))
    rw [PreAb.Hom.app_sub] at err'
    have e := (depth_group ..).sub err' (depth_anti hm (T.front i hy))
    rwa [sub_sub_sub_cancel_right] at e

lemma onward (i) (hy : T.test i z.2) (eq : T.q i x z.1 = rat (T.X i) z.2) :
    depth r p y n (T.v i y (D.err z)) := by
  change depth r p y n (T.v i y (vfin D.cp (ad r p x z.1) - ad r p y z.2))
  rw [PreAb.Hom.app_sub, ← comp_apply, ← T.commute, comp_apply, ← comp_apply (ad r p x),
    ← T.square, comp_apply, eq]
  exact T.front i hy

lemma wider (hm : k + 2*m ≤ n)
    (h : ∀ i, depth r p y n (T.v i y (D.err z))) :
    depth r p y (2*m) (D.err z) := by
  apply (depth_add k _).mp
  refine depth_anti hm ?_
  rw [show p.val ^ k • D.err z = (p.val ^ k • 𝟙 (A r p y)) (D.err z) from rfl,
    ← T.cover, sum_apply]
  exact ((depth_group ..).subgroup _).sum_mem (fun i _ => T.lint i _ (Part.mem_image _ (h i)))

end

def shield (s : ℝ) : (Docket r x y).Part :=
  ⨅ i, ((ball r x (exp (s + polylog d n))).preimage (T.q i x)).prod
    ((ball r x (exp (s + polylog d n))).preimage (rat (T.X i)) ⊓ T.test i)

lemma upgrade {s : ℝ} (hm : k + 2*m ≤ n)
    {a} (ok : D.Allows a) (ge : a ≤ m)
    (bound : log 2 + (s + polylog d n) < (↑(m-a) : ℝ) * log p.val) :
    D.congr m ⊓ T.shield s ≤ D.congr (2*m) := by
  rintro U z ⟨good, test⟩
  rw [shield, Part.iInf_apply] at test
  refine ⟨good.1, T.wider hm (z := z) (fun i => T.onward i (test i).2.2 (sub_eq_zero.mp ?_))⟩
  refine ball_depth (ball_sub (exp_pos _).le (exp_pos _).le (test i).1 (test i).2.1)
    (T.back i good (by omega) (test i).2.2 ok ge) ?_
  rw [← two_mul, ← exp_log_prime]
  simpa only [exp_add, exp_log (show (0:ℝ) < 2 by norm_num)] using exp_lt_exp.mpr bound

lemma cost (s : ℝ) :
    h (boxPair (exp s)) (T.shield s) ≤ w * (3 * flake n) := by
  rw [shield, boxPair]
  refine (h_iInf_le ..).trans ((ENNReal.tsum_le_tsum (g := fun _ => 3 * flake n) ?_).trans_eq (by simp))
  intro i
  rw [h_prod, show 3 * flake n = flake n + (flake n + flake n) by ring]
  exact add_le_add
    ((pay_ball (parcel_mem (T.aif i)) le_rfl).trans (T.growx i))
    ((h_inf_le ..).trans (add_le_add
      ((pay_ball (T.aiX i) le_rfl).trans (T.growX i))
      (T.test_cost i _)))

end Round

lemma polylog_small (d : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ m in atTop, polylog d m ≤ c * m := by
  simpa only [comap_id, id_eq] using event_polylog_linear id d hc

lemma per_step (reads : D.Reads) (ok : ∀ᶠ n in atTop, Nonempty (D.Round k d w n)) :
    ∀ᶠ m : ℕ in atTop, ∀ s ≤ m * log p.val / 2, ∃ G : (Docket r x y).Part,
      h (boxPair (exp s)) G ≤ trialCost (3*m) ∧
      D.congr m ⊓ G ≤ D.congr (2*m) := by
  have g : Tendsto (fun m : ℕ => 3*m) atTop atTop :=
    tendsto_atTop_mono (fun m => show m ≤ 3*m by omega) tendsto_id
  have lp := log_prime p
  obtain ⟨a, allows⟩ := reads.allows
  have large := (tendsto_natCast_atTop_atTop.atTop_mul_const lp).eventually
    (eventually_gt_atTop (4 * (log 2 + a * log p.val)))
  filter_upwards [g.eventually ok, eventually_ge_atTop w, eventually_ge_atTop k,
    g.eventually (polylog_small d (div_pos lp (by norm_num : (0:ℝ)<12))),
    large, eventually_ge_atTop a, g.eventually (flake_mul_trial 1)]
    with m ⟨T⟩ hw hk poly large' ge cost s hs
  refine ⟨T.shield s, (T.cost s).trans (le_trans ?_ cost), T.upgrade (by omega) allows ge ?_⟩
  · rw [← mul_assoc, pow_one]
    gcongr
    exact_mod_cast (by omega : w * 3 ≤ 3 * m)
  · change _ < _ at large'
    push_cast at poly
    rw [Nat.cast_sub ge]
    linarith only [large', hs, poly]

/-- Bootstrap cost allowance. -/
def fees (n : ℕ) : ℝ≥0∞ :=
  ∑' i : ℕ, trialCost (3 * (2^i * n))

def bank : ℝ≥0∞ := ∑' n, trialCost n

lemma bank_fin : bank ≠ ∞ := by
  have h : Summable (fun n : ℕ => (((n:ℝ)+1)^2)⁻¹) := by
    simpa using ((summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (show 1 < 2 by decide)))
  unfold bank trialCost
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) h]
  exact ENNReal.ofReal_ne_top

lemma fees_le (hn : 0 < n) : fees n ≤ bank := by
  apply ENNReal.tsum_comp_le_tsum_of_injective (f := fun i : ℕ => 3 * (2^i * n))
  refine StrictMono.injective (fun i j hij => ?_)
  gcongr
  norm_num

lemma bootstrap (reads : D.Reads) (ok : ∀ᶠ n in atTop, Nonempty (D.Round k d w n)) :
    ∀ᶠ n : ℕ in atTop, ∀ s ≤ n * log p.val / 2,
      h (D.approx (exp s) 1 n) (D.target (exp s)) ≤ fees n := by
  have := log_prime p
  obtain ⟨m₀, step⟩ := eventually_atTop.mp (per_step reads ok)
  filter_upwards [eventually_ge_atTop m₀, eventually_gt_atTop 0] with n hn hn' s hs
  have mul (i : ℕ) : n ≤ 2^i*n := Nat.le_mul_of_pos_left _ (by positivity)
  choose G cost good using fun i => step _ (hn.trans (mul i)) s
    (hs.trans (by gcongr; exact mul i))
  apply D.retain ((h_iInf_le _ G).trans (ENNReal.tsum_le_tsum cost))
  rintro U z ⟨⟨_, c⟩, h⟩
  rw [Part.iInf_apply] at h
  have all (i : ℕ) : D.congr (2^i * n) z := by
    induction i with
    | zero => simpa only [pow_zero, one_mul]
    | succ i ih =>
      rw [pow_succ', mul_assoc]
      exact good i ⟨ih, h i⟩
  refine ⟨c.1, sep (x := D.err z) (fun i => depth_anti ?_ (all i).2)⟩
  exact (Nat.lt_two_pow_self).le.trans (Nat.le_mul_of_pos_right _ hn')

end Desk

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent
