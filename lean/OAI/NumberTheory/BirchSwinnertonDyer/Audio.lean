module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Studio.Studio

/-!
# Classical Euler and Fourier analysis for the explicit formula
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar

open BSDSpec Abelian BSDSpec.Sonar
open Filter Set MeasureTheory
open scoped Topology ContDiff ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
variable {ι : Type}

lemma band (K : Type) [Field K] [NumberField K] : Band (q (K := K)) := by
  exact Studio.band K

lemma rational_primes :
    ∃ e : Nat.Primes ≃ FinitePrime ℚ, ∀ p, q (e p) = p.val := by
  exact Studio.rational_primes

lemma chebyshev (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x → ∀ s : Finset (FinitePrime K),
      (∀ v ∈ s, (q v : ℝ) ≤ x) → ∑ v ∈ s, Real.log (q v) ≤ C * x := by
  exact Studio.chebyshev K

section
variable {q : ι → ℕ} {t : ι → ℕ → ℂ} {m : ℂ → ℝ}

lemma Band.summable_size (h : Band q) {σ : ℝ} (hs : 1 < σ) :
    Summable (fun i => (size q i : ℝ) ^ (-σ)) := by
  exact Studio.summable_size h hs

lemma Band.summable_q (h : Band q) {σ : ℝ} (hs : 1 < σ) :
    Summable (fun v => (q v : ℝ) ^ (-σ)) := by
  exact Studio.summable_q h hs

lemma Carrier.summable_amp (h : Carrier q t) {σ : ℝ} (hs : 1/2 < σ) :
    Summable (fun i => ‖amp q t i‖ * Real.exp (-σ * time q i)) := by
  exact Studio.summable_amp h hs

lemma Carrier.summable_atom (h : Carrier q t) {σ : ℝ} (hs : 1/2 < σ) :
    Summable (fun i => ‖atom q t i‖ * Real.exp (-σ * time q i)) := by
  exact Studio.summable_atom h hs

lemma lap_rapid {φ : ℝ → ℂ} (sm : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (B : ℝ) (n : ℕ) : ∃ C : ℝ,
    ∀ z : ℂ, |z.re| ≤ B → ‖lap φ z‖ ≤ C / (1 + ‖z‖)^n := by
  exact Studio.lap_rapid sm hc B n

lemma Radio.pulse (h : Radio q t m) : Pulse q t m := by
  exact Studio.pulse h

end

variable {D : EulerProduct K}

/-- Negative logarithm identity at a point of absolute local convergence. -/
lemma local_expansion (P : Polynomial ℂ) (m : ℕ) (x : ℂ)
    (h : ∀ a ∈ reciprocalRoots P, ‖a^m * x‖ < 1) :
    ∃ u : ℂ,
      HasSum (fun j : ℕ => -jet P (m * (j+1)) * x^(j+1) / (j+1 : ℂ)) u ∧
      Complex.exp u = ((reciprocalRoots P).map (fun a => 1 - a^m*x)).prod := by
  exact Studio.local_expansion P m x h

lemma played {d : ℕ} (h : ∀ v, WellTuned (D v) (q v) d) : Played D := by
  exact Studio.played h

lemma Played.derivative (h : Played D) (hc : Carrier q (tones D))
    (z : ℂ) (hz : 1/2 < z.re) :
    HasSum (fun i => atom q (tones D) i * Complex.exp (-z * time q i))
      (logDeriv (fun w => D.L (1+w)) z) := by
  exact Studio.derivative h hc z hz

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Marks.unique {m m' : ℂ → ℝ}
    (h : Marks D m) (h' : Marks D m') : m = m' := by
  exact Studio.marks_unique h h'

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar
