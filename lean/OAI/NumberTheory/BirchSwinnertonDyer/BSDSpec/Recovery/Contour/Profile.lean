module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Fan.API
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Contour

open MeasureTheory Complex Set Fan
open scoped Real

def K (z : ℂ) := exp (-cos (π*z) + z^2)
def κ : ℝ := (back K 0).re
def f (s : ℝ) : ℝ := (back K s).re / κ

def beams (B : ℝ) (p : ℕ) : FilterOp := (fan (B/1000) 0)^[p]

def kernel (B : ℝ) (H : FilterOp) (v : ℝ) : ℂ :=
  H (beams B 4 (fun z => K z / κ)) (I*v)

def row (B : ℝ) (H : FilterOp) (d v : ℝ) :=
  exp (I*d*v) * kernel B H v

def wave (B : ℝ) (J : ℝ → ℂ) (s : ℝ) : ℂ :=
  f s * (Real.sinc (B/1000*s) : ℂ)^4 * J s

def gamma (v : ℝ) : ℝ :=
  2 * ((logDeriv Gamma (1+I*v)).re - Real.log (2*π))

def archTerm (g : ℝ → ℂ) (Y : ℝ) :=
  (∫ v : ℝ, gamma (Y+v) * g v) / (2*π)

/-- Prime-power term of the explicit formula; `a` includes the minus sign. -/
def tone (a : ℕ → ℝ) (W : ℝ → ℂ) (d Y : ℝ) (n : ℕ) :=
  a n * (exp (-I*Y*Real.log n) * W (Real.log n - d) +
    exp (I*Y*Real.log n) * W (-Real.log n - d))

theorem enhance_beams (B : ℝ) (p : ℕ) :
    Enhance (p*|B/1000|) 1 (fun s => (Real.sinc (B/1000*s) : ℂ)^p) (beams B p) := by
  simpa [beams] using (enhance (B/1000) 0).iterate p

structure MapFacts : Prop where
  f_cont : Continuous f
  f_abs (s) : |f s| ≤ 1
  f_neg (s) : f (-s) = f s
  f_zero : f 0 = 1
  beams_pos (B p v) : 0 ≤ (kernel B (beams B p) v).re ∧ (kernel B (beams B p) v).im = 0
  gamma_lower (v) : -100 ≤ gamma v

/-- Consequences of Enhance for all B ≥ 100. -/
structure KernelFacts (B : ℝ) (J : ℝ → ℂ) (H : FilterOp) : Prop where
  norm (v) : ‖kernel B H v‖ ≤ 10^9 / B
  lip (v w) : ‖kernel B H v - kernel B H w‖ ≤ 10^9 / B * |v-w|
  tail (Y v : ℝ) (hv : Real.log (Real.log (Real.log (20+|Y|)))/π + B - 1 ≤ |v|) :
    ‖kernel B H v‖ ≤ Real.exp (-B) / (Real.log (20+|Y|) * (1+v^2))
  integrable (d) : Integrable (row B H d)
  integrable_gamma (d Y) : Integrable (fun v => gamma (Y+v) * row B H d v)
  mass (d) : (∫ v, row B H d v) / (2*π) = wave B J (-d)

/-- Elliptic explicit formula and Poisson bounds with uniform constants.
`m` is multiplicity as a function of ordinate; `a` are the signed arithmetic atoms.
-/
structure Report (N : ℕ) (m : ℝ → ℝ) (a : ℕ → ℝ) : Prop where
  mult (τ) : ∃ k : ℕ, m τ = k
  poisson (Y σ : ℝ) (hσ : σ ∈ Icc 1 2) :
    let g := fun τ => m τ * (σ / (σ^2+(τ-Y)^2))
    Summable g ∧ |(∑' τ, g τ) - (Real.log N / 2 + Real.log (20+|Y|))| ≤ 32
  full {B J H} (hB : 100 ≤ B) (e : Enhance (B/8) 2 J H) (d Y : ℝ) :
    Summable (tone a (wave B J) d Y) ∧
      HasSum (fun τ => m τ * row B H d (τ-Y))
        (archTerm (row B H d) Y + Real.log N * wave B J (-d) + ∑' n, tone a (wave B J) d Y n)
  cutoff {B J H} (hB : 100 ≤ B) (e : Enhance (B/8) 2 J H) (d Y : ℝ)
      (S : Finset ℕ) (hS : ∀ n, 2 ≤ n → n ∉ S → |d| + 1/10 ≤ Real.log n) :
    ‖(∑' τ, m τ * row B H d (τ-Y)) -
      (archTerm (row B H d) Y + Real.log N * wave B J (-d) +
        ∑ n ∈ S, tone a (wave B J) d Y n)‖ ≤ 10^40 * Real.exp |d| / B^4

theorem Report.nonneg {N m a} (h : Report N m a) (τ) : 0 ≤ m τ := by
  obtain ⟨k,hk⟩ := h.mult τ
  rw [hk]; positivity

theorem Report.poisson_one {N m a} (h : Report N m a) (Y) :
    let g := fun τ => m τ / (1+(τ-Y)^2)
    Summable g ∧ |(∑' τ, g τ) - (Real.log N / 2 + Real.log (20+|Y|))| ≤ 32 := by
  simpa [div_eq_mul_inv] using h.poisson Y 1 ⟨le_rfl, by norm_num⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Contour
