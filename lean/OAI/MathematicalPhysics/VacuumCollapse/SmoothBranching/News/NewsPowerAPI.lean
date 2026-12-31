module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchNews
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorGeoDefs
public import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The equal-power cube

Definitions and stand-alone result (contract `CubeAPI`).
See Iq1.3, Aa1. As in `Launch.News`, time coordinate u = −v,
news itself not negated: f(u) = N(−u) when N is the v derivative of the shear.

As in §1.4 of Paper VI, energy here includes the factor 1/8.
We take the full homogeneous representatives of angular functions,
with values zero on axis (for smooth news).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.News

open scoped Extensions.Matrix

sb_fix_matrix
set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter MeasureTheory NP
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

/-- Normalized extrinsic Euclidean contraction. -/
def fluxPair (A B : Mat 3 3) : ℝ := 1/8 * ∑ i, ∑ j, A i j * B i j

def bracket (f g : News) (n : V 3) : ℝ :=
  ∫ t, fluxPair (f (tx t n)) (g (tx t n))

/-- Integrated energy flux. -/
def energy (f : News) : V 3 → ℝ := bracket f f

/-- Change of shear. -/
def memory (f : News) (n : V 3) : Mat 3 3 := ∫ t, f (tx t n)

/-- Open ball in Schwartz news, in one of the weighted norms of II.C. -/
def controlBall (k : ℕ) (f : News) (ε : ℝ) : Set News :=
  {g | Schwartz g ∧ ∃ δ < ε, Control k 3.9 (g - f) δ}

namespace Power

/-- Squared Frobenius norm. -/
def sq (A : Mat 3 3) : ℝ := ∑ i, ∑ j, A i j ^ 2

/-- Pointwise power (extrinsic angular tensor). -/
def power (f : News) (p : V 4) : ℝ := sq (f p)

/-- Tensor moment with weight depending on advanced time v = −u. -/
def moment (w : ℝ → ℝ) (f : News) (n : V 3) : Mat 3 3 := ∫ u, w (-u) • f (tx u n)

/-- Matching the constraints for an interpolated charge; J is a
given smooth positive function on the sphere. -/
structure Match (f₀ : News) (J : V 3 → ℝ) (δ : ℝ) (f : News) : Prop where
  memory_eq : ∀ n ∈ sky, memory f n = (1-δ) • memory f₀ n
  energy_eq : ∀ n ∈ sky, energy f n = (1-δ) * energy f₀ n + δ * J n

/-- Decay assumption on the reference news; needn't be a pulse. -/
structure Center (f₀ : News) : Prop where
  smooth : Smooth f₀
  silence : ∃ a, ∀ p ∈ cyl, p 0 < a → f₀ p = 0
  decay : ∀ k, ∃ c, Control k 4 f₀ c

abbrev HilbertCube := ℕ → Set.Icc (0:ℝ) 1

structure Cube (p : ℕ) (w : Fin p → ℝ → ℝ) (F : HilbertCube → News) : Prop where
  schwartz : ∀ t, Schwartz (F t)
  support : ∃ R, ∀ t q, R ≤ |q 0| → F t q = 0
  continuous : ∀ t k m ε, 0 < ε → ∀ᶠ t' in 𝓝 t, Control k m (F t' - F t) ε
  /-- Already an embedding in pointwise topology. -/
  embedding : Topology.IsEmbedding F
  integrable : ∀ t n, n ∈ sky → ∀ v : ℝ → ℝ, Continuous v →
    Integrable (fun u => v (-u) • F t (tx u n))
  /-- Memory is indeed the change in shear (`2σ`, zero at +∞). -/
  jump : ∀ t σ, Angular σ → Primitive σ (F t) → ∀ n ∈ sky,
    ∀ᶠ u in atBot, (2:ℝ) • σ (tx u n) = memory (F t) n
  power_eq : ∀ t t', ∀ q ∈ cyl, power (F t) q = power (F t') q
  memory_eq : ∀ t t', ∀ n ∈ sky, memory (F t) n = memory (F t') n
  moment_eq : ∀ t t' i, ∀ n ∈ sky, moment (w i) (F t) n = moment (w i) (F t') n

/-- Considering only physical metric, allowing any change of scale. -/
def Similar {N N' : Mfd 4} (g : Lor N) (M : Set N) (g' : Lor N') (M' : Set N') : Prop :=
  ∃ f, BijOn f M M' ∧ CdOn N N' ∞ f M ∧
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ M, pull (g'.mat (f x)) (jac N N' f x) = c ^ 2 • g.mat x

def Inequivalent (F : HilbertCube → News) : Prop :=
  ∀ t t', t ≠ t' →
  ∀ (N N' : Mfd 4) (g : Lor N) (M : Set N) (g' : Lor N') (M' : Set N'),
    g.Retarded M (F t) → g'.Retarded M' (F t') →
    (∃ p : Tangent N, p.base ∈ M ∧ g.IsCausal p ∧ BddAbove (g.life M p)) →
    g'.PastComplete M' →
    ¬ Similar g M g' M'

/-- Supported on a given time interval. -/
def OnBand (a b : ℝ) (f : News) : Prop := ∀ q ∈ cyl, q 0 ∉ Icc a b → f q = 0

/-- On pulses supported in any fixed compact interval, openness
relative to the smooth news in C^k norm on that interval. -/
def BandOpen (k : ℕ) (s : Set News) : Prop :=
  ∀ a b, ∀ f ∈ s, OnBand a b f →
    ∃ ε > 0, ∀ g, Smooth g → OnBand a b g →
      (∀ l : List (Fin 4), l.length ≤ k →
        ∀ p ∈ cyl, p 0 ∈ Icc a b → ‖pds l (g - f) p‖ ≤ ε) →
      g ∈ s

class CubeAPI : Prop where
  cube (f₀ : News) (center : Center f₀) (J : V 3 → ℝ)
      (positive : ∀ n ∈ sky, ContDiffAt ℝ ∞ J n ∧ 0 < J n)
      (k : ℕ) (ε : ℝ) (he : 0 < ε)
      (p : ℕ) (w : Fin p → ℝ → ℝ) (hw : ∀ i, Continuous (w i)) :
    ∃ F, Cube p w F ∧ Inequivalent F ∧
      (∀ t, Control k 3.9 (F t - f₀) ε) ∧
      ∃ δ ∈ Ioo (0:ℝ) 1, ∀ t, Match f₀ J δ (F t)
  bandOpen (k : ℕ) (s : Set News) : OpenAtOrder k s → BandOpen k s

end Power

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.News
