module

public import OAI.NumberTheory.BSD.AnalyticInput
import OAI.NumberTheory.BSD.C16.Analytic.Ramp
import OAI.NumberTheory.RankCircuits.Analytic.HW.Scalar
import OAI.NumberTheory.RankCircuits.Analytic.Zeta.Growth

/-!
The ramp explicit formula for ζ. Reuse the completed function and
scalar-kernel analysis of RankCircuits. The effective PNT estimate
gives the line hypothesis: in the right half-plane, the cleared
identity for the Laplace transform rearranges into an ODE for the
entire function, regular off the real axis.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.C16.Analytic

namespace ScalarRamp

open HeckeWeil.E1
open RankCircuits
open RankCircuits.Zeta RankCircuits.HW RankCircuits.Window RankCircuits.HW.Scalar
open Complex Filter Set Topology

attribute [local instance] ratGal

theorem nz (x : ℝ) : X x ≠ 0 := by
  simpa [X] using no_real_zero (x+1/2)

theorem entire : Entire X := ⟨X_diff, _, nz 0⟩

theorem even (z : ℂ) : X (-z) = X z := by
  rw [X, X, show -z+1/2 = 1-(z+1/2) by ring, xi_symm]

theorem deriv_X (s : ℂ) : deriv X s = deriv (xi ℚ) (s+1/2) := by
  rw [show X = xi ℚ ∘ (fun s => s+1/2) from rfl, deriv_comp s (xi_entire ℚ _) (by fun_prop)]
  simp

def A (s : ℂ) := (s-1/2)*RankCircuits.HW.moment s

def B (s : ℂ) :=
  (g (s+1/2)*(s-1/2)+1 - (s-1/2)*(Scalar.one.hi univ).tone s) * RankCircuits.HW.moment s -
  tentMoment * (1 + (s-1/2)/(s+1/2)) - (s-1/2)*xlap (Z univ) s

variable {s : ℂ}

theorem ode (h : polyBound (Z univ)) (hs : 0 < s.re) :
    A s * deriv X s = X s * B s := by
  have hc := cleared (by simp) h hs
  unfold rhs a b num D at hc
  rw [deriv_X, A, B]
  linear_combination hc

theorem B_diff (h : polyBound (Z univ)) (hs : 0 < s.re) :
    DifferentiableAt ℂ B s := by
  have hp : 0 < (s+1/2).re := by simp; cash
  have hn : s+1/2 ≠ 0 := by intro e; rw [e] at hp; exact lt_irrefl _ hp
  have hd : DifferentiableOn ℂ (regular ℚ) {z | 0 < z.re} :=
    fun _ hz => (regular_jet ℚ hz).hd.differentiableAt.differentiableWithinAt
  have ha := hd.analyticOnNhd (DirSeries.half_open 0) (s+1/2) hp
  have hg : DifferentiableAt ℂ g (s+1/2) :=
    (ha.deriv.div ha (regular_jet ℚ hp).nz).differentiableAt
  have ht := Scalar.one.hi_tone_diff univ (by simp) hs.le
  have hm := (moment_regular hs).2
  have hx := xlap_diff (continuous_Z _) h hs
  unfold B
  fun_prop (disch := assumption)

theorem right (h : polyBound (Z univ)) (hs : 0 < s.re) : X s ≠ 0 := by
  intro hz
  have hs' : s ≠ 1/2 := by
    rintro rfl
    exact nz (1/2) (by simpa using hz)
  have hn : A s ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hs') (moment_regular hs).1
  have hu := DirSeries.half_open 0
  have ha : DifferentiableOn ℂ A {z | 0 < z.re} := fun _ h' =>
    ((differentiableAt_id.sub_const _).mul (moment_regular h').2).differentiableWithinAt
  have hb : DifferentiableOn ℂ B {z | 0 < z.re} :=
    fun _ h' => (B_diff h h').differentiableWithinAt
  have aa := ha.analyticOnNhd hu s hs
  have ab := hb.analyticOnNhd hu s hs
  have ax := entire.ana s trivial
  have e : (A * deriv X) =ᶠ[𝓝 s] X * B :=
    (hu.eventually_mem hs).mono fun _ h' => ode h h'
  have hder := ax.analyticOrderAt_deriv_add_one
  simp only [hz, sub_zero] at hder
  have hlt := (ENat.lt_add_one_iff (entire.finite_ord s)).mpr le_rfl
  apply hlt.not_ge
  nth_rw 2 [← hder]
  gcongr
  rw [← zero_add (analyticOrderAt (deriv X) s), ← aa.analyticOrderAt_eq_zero.mpr hn,
    ← analyticOrderAt_mul aa ax.deriv, analyticOrderAt_congr e,
    analyticOrderAt_mul ax ab]
  exact le_self_add

theorem small : SmallGrowth X := by
  intro ε hε
  obtain ⟨C,hC,h⟩ := Zeta.growth ℚ
  have ht : Tendsto (fun j : ℕ => C*((j:ℝ)+1)/2^j) atTop (𝓝 0) := by
    have h1 : (1:ℝ) < 2 := by norm_num
    simpa only [pow_zero, pow_one, add_zero, mul_zero, ← add_div, ← mul_div_assoc] using
      ((tendsto_pow_const_div_const_pow_of_one_lt 1 h1).add
        (tendsto_pow_const_div_const_pow_of_one_lt 0 h1)).const_mul C
  obtain ⟨j,hj⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hε))
  refine ⟨C * Zeta.bill j, fun z => ?_⟩
  have hu : ‖z+1/2‖ ≤ ‖z‖+1/2 := by simpa using norm_add_le z (1/2)
  have h1 : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
  rcases le_total ‖z‖ (2^j) with hle|hge
  · exact (h j _ (by cash)).trans (Real.exp_le_exp.mpr (by cash))
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near (h1.trans hge) (by norm_num : (1:ℝ)<2)
  have hjk : j ≤ k :=
    Nat.lt_succ_iff.mp ((pow_right_strictMono₀ (by norm_num : (1:ℝ)<2)).lt_iff_lt.mp
      (hge.trans_lt hk'))
  have hi := (div_lt_iff₀ (by positivity)).mp (hj k hjk)
  refine (h k _ ?_).trans (Real.exp_le_exp.mpr ?_)
  · rw [pow_succ] at hk'; cash
  · apply le_add_of_nonneg_of_le (by unfold Zeta.bill; positivity)
    rw [sq, Zeta.bill, ← mul_assoc, ← mul_assoc ε]
    exact mul_le_mul (hi.le.trans (mul_le_mul_of_nonneg_left hk hε.le)) hk
      (by positivity) (by positivity)

theorem spectral (hp : PNT.Effective) : Spectral X 0 where
  diff := X_diff
  growth := small
  fe := ⟨1, one_ne_zero, fun z => (even z).trans (one_mul _).symm⟩
  line z hz := by
    have h := z_poly univ (by simp) hp
    rcases lt_trichotomy 0 z.re with e|e|e
    · exact (right h e hz).elim
    · exact e.symm
    · exact (right h (by simpa using e) ((even z).trans hz)).elim
  center := by
    rw [← not_ne_iff, ← Nat.pos_iff_ne_zero, entire.pos_iff]
    simpa using nz 0

theorem expansion : Expansion X 1 Scalar.one.tone := by
  refine ⟨Zeta.C ℚ, 1/2, 1/4, by norm_num, by norm_num, ?_⟩
  intro t ht
  rw [Scalar.tone, show logDeriv X t = logDeriv (xi ℚ) (t+1/2) by
    rw [logDeriv_apply, deriv_X, X, logDeriv_apply],
    (xi_jet ℚ (by simp; cash)).logDeriv_eq, formGrad, d_rat, k_rat, digamma_def]
  push_cast
  rw [show ((t:ℂ)+1/2)/2 = 1/2*t+1/4 by ring,
    show 1/((t:ℂ)+1/2-1) = ((1/(t-1/2):ℝ):ℂ) by push_cast; ring_nf,
    show 1/((t:ℂ)+1/2) = ((1/(t+1/2):ℝ):ℂ) by push_cast; rfl]
  simp only [sub_re, add_re, ofReal_re]
  rw [show (1:ℂ)/2 = ((1/2:ℝ):ℂ) by norm_num, re_ofReal_mul]
  ring

public theorem estimate (hp : PNT.Effective) (S : Set Nat.Primes) (h : S ∈ cofinite) :
    ∃ c C : ℝ, ∀ x : ℝ, 0 ≤ x → ∀ s : Finset Nat.Primes,
      (∀ p, logp p ≤ x → (p ∈ s ↔ p ∈ S)) →
      |rampSum s (fun _ _ => 1) x - (4*(Real.exp (x/2) + Real.exp (-x/2)) + c*x)| ≤ C := by
  simpa using explicit_ramp _ S h (spectral hp) expansion (fun _ _ => 1) (fun _ _ => rfl)

end ScalarRamp
end OAI.NumberTheory.BSD.C16.Analytic
