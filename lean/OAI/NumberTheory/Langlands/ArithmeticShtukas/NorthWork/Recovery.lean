module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Listen
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Balance
public import OAI.NumberTheory.Langlands.Probe.PricingAPI
import OAI.NumberTheory.Langlands.Probe.Funding
import OAI.NumberTheory.Langlands.Probe.Angles
import OAI.NumberTheory.Langlands.Price.Display
import OAI.NumberTheory.Langlands.Price.Compare
import OAI.NumberTheory.Langlands.MassBasic

/-!
Near ±large real test points the respective recovery losses are small.
Thus on objects whose heard phases for all labels above a (far negative)
threshold are in the singleton interval at zero, recovery gives narrow
phase bounds. All uniform for the given probe degree and reference price.

The finite quantitative recovery also gives a mass bound when masses on
those labels admit bounds.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.NorthWork

open LatticeModifications Probe Sweep ArithmeticGeometry.Langlands.Slot Filter Topology _root_.CategoryTheory

open UpperHalfPlane

private lemma rotate (z : ℂ) {r : ℝ} (hr : 0 < r) (x : ℝ) :
    angle (((r⁻¹ : ℝ) : ℂ) * z) x = angle z (r*x) := by
  unfold Probe.angle
  have nz : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [← Complex.arg_real_mul _ hr, mul_add, Complex.ofReal_mul,
      Complex.ofReal_inv, mul_inv_cancel_left₀ nz]

private lemma points (d : ℕ) (z : ℍ) {ε : ℝ} (h : 0 < ε) :
    ∃ a b : ℚ, left (one d) (here z) (real (pt a)) < ε ∧
      right (one d) (here z) (real (pt b)) < ε := by
  let f (n : ℕ) := (((n : ℝ)⁻¹ : ℝ) : ℂ) * z
  have t : Tendsto f atTop (𝓝 ((0 : ℝ) : ℂ)) := by
    simpa only [Complex.ofReal_zero, zero_mul] using!
      ((tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.ofReal).mul_const (z : ℂ)
  have p : ∀ᶠ n in atTop, 0 < (f n).im := (eventually_gt_atTop 0).mono fun n hn => by
    dsimp only [f]
    rw [Complex.mul_im, Complex.ofReal_im, zero_mul, add_zero, Complex.ofReal_re]
    exact mul_pos (by positivity) z.im_pos
  have a : Tendsto (fun n => d * (1 - angle (f n) (-1))) atTop (𝓝 0) := by
    simpa only [sub_self, mul_zero] using
      (tendsto_const_nhds (x := 1) |>.sub
        (angle_lim_left (x := -1) t p (by norm_num))).const_mul (d : ℝ)
  have b : Tendsto (fun n => d * angle (f n) 1) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (angle_lim_right (x := 1) t (by norm_num)).const_mul (d : ℝ)
  obtain ⟨n, hn, ha, hb⟩ := ((eventually_gt_atTop 0).and
    ((a.eventually_lt_const h).and (b.eventually_lt_const h))).exists

  dsimp only [f] at ha hb
  rw [rotate _ (by positivity)] at ha hb
  refine ⟨-n, n, ?_⟩
  simpa [left, right, one, here, pt, real] using And.intro ha hb

lemma move_zero {C : TriCat.{0}} (P : Price C) {X Y} (i : X ≅ Y) (h : P.Icc 0 0 Y) :
    P.Icc 0 0 X :=
  ⟨fun _ q => P.high_iso (h.1 q) i.symm, P.low_iso h.2 i.symm⟩

variable [PricingAPI] [FundingAPI]

lemma recover_narrow (d : ℕ) (z : ℍ) {ε : ℝ} (h : 0 < ε) :
    ∀ᶠ t in atBot, ∀ {Y : Dial} {s : Sonar d Y} {X},
      s.TruePrice → (∀ u, t < u → s.base.P.Icc 0 0 ((s.hear u).obj X)) →
        (Y.price z).Icc (-ε) ε X := by
  obtain ⟨a, b, ha, hb⟩ := points d z h
  filter_upwards [eventually_lt_atBot a, eventually_lt_atBot b] with t ta tb
  intro Y s X p ok
  have f := funded (one d) ⟨s.base.P,s.base.full⟩ (show here z ∈ upper from fun _ => z.im_pos)
  have touch {y : ℚ} (lt : t < y) : ∀ᶠ v in 𝓝 (pt y),
      s.base.P.Icc 0 0 ((tests ℚ (one d) s.C v).obj (s.see.obj X)) := by
    have near : ∀ᶠ v in 𝓝 (pt y), t < v () :=
      (continuous_apply ()).continuousAt.eventually (lt_mem_nhds lt)
    exact near.mono fun v lt => move_zero _ ((s.hearTap (v ())).app X) (ok _ lt)
  constructor
  · refine (p z).ge_iff.mp ?_
    intro q hq
    exact (f.recover_ge _ ((touch ta).mono fun _ m => m.1)) (by linarith only [ha,hq])
  · exact (p z).low_iff.mp ((s.base.sound d z).low_mono
      (f.recover_low _ ((touch tb).mono fun _ m => m.2)) (by linarith only [hb]))

lemma recover_mass (d : ℕ) (z : ℍ) (t : ℚ) (k : ℚ → ℝ) :
    ∃ b, ∀ {Y : Dial} {s : Sonar d Y} {X},
      s.TruePrice → (∀ u, t < u → s.base.P.mass ((s.hear u).obj X) ≤ k u) →
        (Y.price z).mass X ≤ b := by
  let x := pt (t+1 : ℝ)
  obtain ⟨m, hm⟩ :=
    (((gauge (one d)).tests (here z) x 1 1).image (fun v => k (v ()))).exists_le
  refine ⟨(gauge (one d)).recover (here z) x 1 1 * max 0 m, ?_⟩
  intro Y s X p ok
  have f := funded (one d) ⟨s.base.P,s.base.full⟩ (show here z ∈ upper from fun _ => z.im_pos)
  rw [← (p z).mass]
  refine f.recover x one_pos one_pos _ (le_max_left ..) (fun v hv => ?_)
  have lo := (abs_lt.mp (f.near x one_pos one_pos v hv ())).1
  change -1 < _ - (t+1 : ℝ) at lo
  have lt : t < v () := by exact_mod_cast (show (t : ℝ) < v () by linarith)
  exact (s.base.P.mass_iso ((s.hearTap (v ())).app X)).trans_le
    ((ok _ lt).trans ((hm _ (Finset.mem_image_of_mem _ hv)).trans (le_max_right ..)))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.NorthWork
