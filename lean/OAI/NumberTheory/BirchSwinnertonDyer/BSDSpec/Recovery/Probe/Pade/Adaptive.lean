module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Probe.Pade.Cost
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Probe.Pade.Late.Crossing
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Bound
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP.Tools


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Probe.Pade
open FP Filter
open scoped Classical

open Late

def reports (g : Seed) : Report
  | ((x, q), s) =>
    let t := 32*s
    if (center t : ℝ) ≤ (embed q).re then g (x, t, q, 0)
    else trial (bits x.1 t) (fun k => g (x, t, center t, k))
      ((embed q - center t) / scale t)

lemma reports_FC {g : Input × ℕ × Gauss × ℕ → ℂ} (hg : FC g) : FC (reports g) := by
  change FC (fun x => reports g x)
  simp only [reports, scale, center]
  with_reducible_and_instances fun_prop

/-- Funded horizon pays for all reports through it, starting at the
working minimum. -/
lemma reports_bound {g : Seed} {T : Target} {s : ℕ → ℕ}
    (h : Horizon T s)
    (good : ∀ᶠ b : ℕ in atTop, ∀ t : ℕ, 0 < t → Delivers T b t g) :
    ∀ᶠ b in atTop, ∀ q : Gauss, East (embed q) →
      ∀ t : ℕ, start b ≤ t → t ≤ s b →
        ‖reports g ((T.entry b, q), t) - T.Q (embed q)‖ ≤ B (bits b t) (-128) := by
  filter_upwards [h, good, funded_trial T, eventually_ge_atTop 2,
    tendsto_start.eventually (eventually_gt_atTop 0)]
    with b hb dg trial_ok b2 st q hq u lo hi
  let t := 32 * u
  have t0 : 0 < t := by unfold t; omega
  rw [show B (bits b u) (-128) = B (bits b t) (-4) by
    unfold B bits t
    simp only [zpow_neg, zpow_ofNat, ← pow_mul]
    rw [show b.log2 * (32 * u) * 4 = b.log2 * u * 128 by ring]]
  simp only [reports]
  split_ifs with ge
  · have e := dg t t0 q ge 0 (bits_pos b2 t0)
    simp [jc, chart] at e
    exact e.trans (bm (by decide))
  · have p : 0 < center t := by unfold center; positivity
    have w : 0 < scale t := by unfold scale; positivity
    let v := (embed q - center t) / scale t
    have sm : ‖v‖ ≤ (2^16)⁻¹ := by
      have nz : ‖embed q‖ ≤ 2 * center t := by
        apply (Complex.norm_le_abs_re_add_abs_im _).trans
        rw [abs_of_pos (by linarith only [hq.1])]
        calc
          _ ≤ 2 * (embed q).re := by linarith only [hq.2]
          _ ≤ _ := mul_le_mul_of_nonneg_left (not_le.mp ge).le (by norm_num)
      rw [show ‖v‖ = _ from norm_div _ _, Complex.norm_natCast, div_le_iff₀ (by positivity)]
      apply (norm_sub_le ..).trans
      rw [Complex.norm_natCast, scale]
      push_cast
      linarith only [nz, Nat.cast_nonneg (α := ℝ) (center t)]
    have e : chart t (center t) v = embed q := by
      rw [chart]
      unfold v
      rw [mul_div_cancel₀ _ (by exact_mod_cast w.ne')]
      ring
    unfold t at e
    simpa only [e, Target.entry] using trial_ok u lo (hi.trans hb.2.1) (hb.2.2.mono hi)
      v (e.symm ▸ hq) sm _ (by
        simpa only [map_natCast, Target.entry] using dg t t0 (center t) (by simp))

lemma east : EastExists := by
  obtain ⟨g, hg, h⟩ := seed
  exact ⟨reports g, reports_FC hg, fun T _ hs => reports_bound hs (h T)⟩

def passes (f : ℕ → ℂ) (b k : ℕ) : Prop :=
  AllLt (k+1) fun t => Imp (start b ≤ t)
    (Complex.normSq (f k - f t) ≤ ((2 ^ bits b t) ^ 3 : ℝ)⁻¹ ^ 2)

def choose (f : ℕ → ℂ) (b : ℕ) : ℕ :=
  Nat.findGreatest (passes f b) b

def adaptive (g : Report) (x : Input × Gauss) : ℂ :=
  g (x, choose (fun t => g (x,t)) x.1.1)

lemma adaptive_FC {g : (Input × Gauss) × ℕ → ℂ} (hg : FC g) : FC (adaptive g) := by
  unfold adaptive choose passes start
  with_reducible_and_instances fun_prop

lemma passes_iff (f : ℕ → ℂ) (b k : ℕ) :
    passes f b k ↔ ∀ t ≤ k, start b ≤ t → ‖f k - f t‖ ≤ B (bits b t) (-3) := by
  simp only [passes, AllLt, Imp, Nat.lt_succ_iff, ← Complex.sq_norm, B, zpow_neg, zpow_ofNat]
  apply forall_congr'
  intro t
  rw [sq_le_sq₀ (norm_nonneg _) (by positivity)]

lemma adaptive_bound {b s : ℕ} {f : ℕ → ℂ} {Q : ℂ}
    (hb : 2 ≤ b) (hst : 0 < start b) (lo : start b ≤ s) (hi : s ≤ b)
    (good : ∀ t : ℕ, start b ≤ t → t ≤ s → ‖f t - Q‖ ≤ B (bits b t) (-4)) :
    ‖f (choose f b) - Q‖ ≤ Real.exp (-(width b s)) / 2 := by
  have pos (t) (l : start b ≤ t) := bits_pos hb (hst.trans_le l)
  have pass : passes f b s := by
    apply (passes_iff ..).mpr
    intro t h l
    rw [← sub_sub_sub_cancel_right (f s) (f t) Q]
    apply bsub (i := -4) (pos t l) _ (good t l h)
    apply (good s lo le_rfl).trans
    unfold B bits
    rw [zpow_neg, zpow_neg, zpow_ofNat, zpow_ofNat]
    gcongr
    norm_num
  have ge : s ≤ choose f b := Nat.le_findGreatest hi pass
  have accepted : passes f b (choose f b) := Nat.findGreatest_spec hi pass
  have e : ‖f (choose f b) - Q‖ ≤ B (bits b s) (-2) := by
    rw [← sub_add_sub_cancel (f (choose f b)) (f s) Q]
    exact badd (pos s lo) ((passes_iff ..).mp accepted s ge lo)
      ((good s lo le_rfl).trans (bm (by decide)))
  apply e.trans
  rw [le_div_iff₀' (by norm_num), Real.exp_neg]
  apply (bt_mul (pos s lo)).trans
  have wid := exp_width hb s
  exact (inv_anti₀ (Real.exp_pos _) wid).trans' (by norm_num [B])

def rows (T : Target) (b : ℕ) : List (List ℤ) := (T.entry b).2

/-- The oracle is independent of target, disk and desired rate. -/
theorem oracle :
    ∃ a : Input × Gauss → Gauss, F a ∧
      ∀ T : Target, ∀ s : ℕ → ℕ, Horizon T s →
        ∀ C : ℝ, 0 < C → Good T C (rows T) a (fun b => width b (s b)) := by
  obtain ⟨g, hg, h⟩ := Late.crossing east
  obtain ⟨a, ha, a_ok⟩ := adaptive_FC hg
  refine ⟨a, ha, fun T s hs C hC => ?_⟩
  apply Good.of_exact hs.pace (lt_add_one C)
  filter_upwards [h T _ hs (C+1) (by positivity), hs,
    eventually_ge_atTop 2, tendsto_start.eventually (eventually_gt_atTop 0)]
    with b bound hs hb st q re im _ clear
  rw [a_ok]
  exact adaptive_bound hb st hs.1 hs.2.1 (bound q ⟨re, im, by simpa [dist_eq_norm_sub] using clear⟩)

theorem via_scan (sc : ScanResult) (D : Disk) :
    ∃ g : Input → Forecast, F g ∧ ∀ T, Accurate T D (g ∘ T.entry) := by
  obtain ⟨a, ha, h⟩ := oracle
  obtain ⟨g, hg, k⟩ := sc a ha D
  exact ⟨g, hg, fun T => accurate_of_horizon (fun s hs => k T (rows T) _ hs.pace (h T s hs))⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Probe.Pade
