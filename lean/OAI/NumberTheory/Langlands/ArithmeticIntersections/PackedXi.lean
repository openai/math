module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SignedSpec
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelResponse
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ScalarPair
import Mathlib.Analysis.Analytic.Order
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ThetaDefs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PackingDefs
public import OAI.NumberTheory.Langlands.IsSparse.SparseDefs
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ThetaPulse
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PulseFT
import OAI.Analysis.Langlands.LaplaceVerticalStrips

/-!
# A direct zero-free result from the two-point estimate

Shortcut to the RH corollary of the spectral argument. The theta smoothing identity
also used in the scalar spectrum proof shows `d*q` is Laplace integrable in the
open negative half-plane (with our positive-sign convention). Its Laplace formula
then precludes zeros on the right where the corresponding pulse transform is nonzero.
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Analysis.Langlands

variable {S : Set Nat.Primes} {r u C : ℝ}

open Filter _root_.MeasureTheory Complex
open scoped Topology
open ThetaCorr

private lemma pulse_hasLap_ne (hu : 0 < u) (z : ℂ) (hz : 0 < r + z.re) :
    ∃ w ≠ 0, HasLap (pulse r u) z w := by
  let f x := (pulse (r+z.re) u x : ℂ)
  have he (x : ℝ) : exp (z*x) • (pulse r u x : ℂ) = exp (I*z.im*x) • f x := by
    by_cases hx : x ∈ Set.Icc 0 u
    · simp only [f, pulse, Set.indicator_of_mem hx, ofReal_exp, ofReal_mul, ofReal_add,
        smul_eq_mul, ← exp_add]
      congr 1
      linear_combination -(x:ℂ) * re_add_im z
    · simp [pulse,f,hx]
  refine ⟨angFT f z.im, ?_, ?_, ?_⟩
  · intro h
    exact (pulsePower_pos hz hu z.im).ne' (by simpa [pulsePower,f] using h)
  · simp only [LaplaceIntegrable, he]
    exact (laplaceIntegrable_I_mul (f := f) _).mpr (pulse_integrable ..).ofReal
  · simp only [laplace, he, angFT]

private lemma Q_ne (hu : 0 < u) {z : ℂ} (hz : |z.re| < r) :
    Q r u z ≠ 0 := by
  obtain ⟨hz₁,hz₂⟩ := abs_lt.mp hz
  obtain ⟨_, h1, h1'⟩ := pulse_hasLap_ne (r := r) hu (-z) (by rw [neg_re]; linarith)
  obtain ⟨_, h2, h2'⟩ := pulse_hasLap_ne (r := r) hu z (by linarith)
  have h := h2'.conv h1'.reflect
  have e y : (∫ x, pulse r u (-(y-x))*pulse r u x) = pulseCorr r u y := by
    rw [← pulseCorr_neg]
    simp [pulseCorr, sub_eq_add_neg, mul_comm]
  simp_rw [e] at h
  rw [(q_lap ..).unique h]
  exact mul_ne_zero h2 h1

private lemma xi_ne_of_ode {a b : ℂ → ℂ} {s : ℂ} (ha : AnalyticAt ℂ a s)
    (hb : AnalyticAt ℂ b s) (hn : b s ≠ 0) (h : a * xi =ᶠ[𝓝 s] deriv xi * b) : xi s ≠ 0 := by
  intro h0
  have hx := xi_entire.analyticAt s
  have hord := analyticOrderAt_congr h
  rw [analyticOrderAt_mul ha hx, analyticOrderAt_mul hx.deriv hb,
    hb.analyticOrderAt_eq_zero.mpr hn, add_zero] at hord
  have hd := hx.analyticOrderAt_deriv_add_one
  simp only [h0, sub_zero] at hd
  have ht : analyticOrderAt xi s = ⊤ := by
    by_contra ht
    have hl : analyticOrderAt (deriv xi) s + 1 ≤ analyticOrderAt (deriv xi) s :=
      hd ▸ hord ▸ le_add_self
    exact (ENat.lt_add_one_iff (by intro e; rw [e, top_add] at hd; exact ht hd.symm)).mpr
      le_rfl |>.not_ge hl
  have ha' : AnalyticOnNhd ℂ xi Set.univ := fun x _ => xi_entire.analyticAt x
  have hz : xi (1/2) = 0 := ha'.eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const isPreconnected_univ (Set.mem_univ s) (analyticOrderAt_eq_top.mp ht)
    (Set.mem_univ _)
  apply zeta_half_ne_zero
  have h0 := thetaB_zero_iff 0
  rw [angFT,thetaB_laplace, ofReal_zero, mul_zero, add_zero] at h0
  exact h0.mp hz

theorem xi_ne_of_pulseK (hS : IsSparse S) (hr : 1/2 ≤ r) (hu : 0 < u)
    (h : ∀ x, u < x → C ≤ (pulseK S 1 1 r u x).re) :
    ∀ s : ℂ, 1/2 < s.re → s.re < 1 → xi s ≠ 0 := by
  intro s hs hs'
  let τ (s : ℂ) := 1/2-s
  have ht : AnalyticAt ℂ τ s := analyticAt_const.sub analyticAt_id
  apply xi_ne_of_ode (a := laplace (fun x => (dq S r u x : ℂ)) ∘ τ) (b := Q r u ∘ τ)
  · apply AnalyticAt.comp _ ht
    apply analyticAt_laplace
    have : (τ s).re < 0 := by simp [τ]; linarith
    filter_upwards [continuous_re.continuousAt.eventually (gt_mem_nhds this)] with z hz
    obtain ⟨_, hd, _⟩ := dq_lap_half hS h hz
    exact hd.i
  · apply AnalyticAt.comp _ ht
    exact analyticAt_laplace (Eventually.of_forall fun z => (q_lap r u z).i)
  · exact Q_ne hu (by simp [abs_lt, τ]; constructor <;> linarith)
  · filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds hs)] with z hz
    obtain ⟨_, hd, e⟩ := dq_lap_half hS h (z := τ z) (by simp [τ]; linarith)
    rw [← hd.eq, show 1/2 - τ z = z by unfold τ; ring] at e
    exact e

theorem ScalarPacked.xi_ne (h : ScalarPacked S r u) (hS : IsSparse S) (hr : 1/2 ≤ r) (hu : 0 < u) :
    ∀ s : ℂ, 1/2 < s.re → s.re < 1 → xi s ≠ 0 := by
  obtain ⟨_, _, hl⟩ := h.lower
  exact xi_ne_of_pulseK hS hr hu (fun x _ => hl x)

theorem ScalarSpectrum.xi_ne {μ : Measure ℝ} (h : ScalarSpectrum S μ) (hS : IsSparse S) :
    ∀ s : ℂ, 1/2 < s.re → s.re < 1 → xi s ≠ 0 := by
  obtain ⟨C,hC⟩ := (h.to_pair hS).pulseK_bounded zero_lt_one zero_lt_one
  exact xi_ne_of_pulseK hS (show 1/2 ≤ (1:ℝ) by norm_num) zero_lt_one (C := -C)
    (fun x _ => (abs_le.mp ((abs_re_le_norm _).trans (hC x))).1)

end OAI.NumberTheory.Langlands.ArithmeticIntersections
