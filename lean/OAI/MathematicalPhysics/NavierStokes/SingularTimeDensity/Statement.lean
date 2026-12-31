module

public import OAI.MathematicalPhysics.NavierStokes.LerayHopf.Statement
public import OAI.MathematicalPhysics.NavierStokes.ViscosityControl.Statement


open OAI.Analysis.Fourier.WeightedSobolev OAI.Analysis.HeatKernel OAI.Analysis.LorentzSpace
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.StableCascade
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace SingularTimeDensity

open LerayHopf
open Set Filter _root_.MeasureTheory
open scoped FastVector FastLp FastSob ContDiff Topology Real

/-! ## Densities -/

/-- Viscosity band. -/
def band (p : ℤ) : Set ℝ := Ico (2 ^ p) (2 ^ (p + 1))

def Costs (L U : ℝ → ℝ) : Prop :=
  (∃ l : ℕ → ℝ, Summable (fun p => 4 ^ p * l p) ∧
    ∀ (p : ℕ), ∀ ν ∈ band p, L ν ≤ l p) ∧
  ∃ B : ℝ, ∀ (p : ℕ), ∀ ν ∈ band p, 4 ^ p * U ν ≤ B

/-- Fraction of indices below `N` passing the test. -/
def fraction (A : Set ℕ) (N : ℕ) : ℝ := by
  classical
  exact ((Finset.range N).filter (· ∈ A)).card / (N : ℝ)

/-- The two (lower and upper) density lower bounds for a single set. -/
def Shares (A : Set ℕ) (l u : ℝ) : Prop :=
  (∀ z < l, ∀ᶠ N in atTop, z ≤ fraction A N) ∧
  (∀ z < u, ∃ᶠ N in atTop, z ≤ fraction A N)

/-- Simultaneous conclusion of the theorem. `floor` and `visits`
mean (for positive c) that for each `p`, the pointwise infimum of the fractions
over the viscosity band has liminf at least c times the supremum
of L there, and limsup at least c times the supremum of U. -/
structure SharesUniform (A : ℝ → Set ℕ) (c : ℝ) (L U : ℝ → ℝ) : Prop where
  floor (p : ℕ) : ∀ a ∈ band p, ∀ z < c * L a, ∀ᶠ N in atTop,
    ∀ ν ∈ band p, z ≤ fraction (A ν) N
  visits (p : ℕ) : ∀ a ∈ band p, ∀ z < c * U a, ∃ᶠ N in atTop,
    ∀ ν ∈ band p, z ≤ fraction (A ν) N
  positive (K : Set ℝ) : IsCompact K → K.Nonempty → K ⊆ Ioi 0 →
    ∃ b > 0, ∀ᶠ N in atTop, ∀ ν ∈ K, b ≤ fraction (A ν) N

/-! ## Frequency condition -/

/-- Fourier shells; Hartley variable ξ in cycles per unit length,
shells in angular frequencies. -/
def shell : ℕ → Set R3
  | 0 => {ξ | 2 * π * ‖ξ‖ ≤ 1}
  | k + 1 => {ξ | 2 * π * ‖ξ‖ ∈ Ioc (2 ^ k) (2 ^ (k + 1))}

/-- xₖ = 2^(k/2) times shell L² norm (Fourier projection). Using the equivalent
Hartley norm on radial regions, as in Base.Sob. -/
def size (f : H0) (k : ℕ) : ℝ :=
  Real.sqrt (2 ^ k * ∫ ξ in shell k, ‖f.hartleyTransform ξ‖ ^ 2)

structure Admissible (w : ℕ → ℝ) : Prop where
  pos (k) : 0 < w k
  first : w 0 = 1
  anti : Antitone w
  doubling : ∃ c > 0, ∀ k, c * w k ≤ w (2 * k)

/-- Membership in X (solenoidality imposed separately). -/
def InX (f : H0) : Prop :=
  ∀ w, Admissible w → Summable w → Summable fun k => w (2 * k) * size f k ^ 2

/-- All Sobolev orders below 1/2. -/
def BelowHalf (f : H0) : Prop :=
  ∀ s : ℝ, s < 1 / 2 → Integrable (fun ξ => (1 + (2 * π * ‖ξ‖) ^ 2) ^ s * ‖f.hartleyTransform ξ‖ ^ 2)

/-! ## Events and main result -/

/-- Perturbed viscosity-`ν` solution. Datum g, weak L³ radius δν. -/
def Perturbed (ν δ : ℝ) (g : H0) (u : ℝ → H0) : Prop :=
  ∃ h : H0, Solenoidal h ∧ WeakThree h (δ * ν) ∧ LerayHopf.IsSolution ν (g + h) u

def window (n : ℕ) : Set ℝ :=
  Icc ((2 ^ n)⁻¹) (2 * (2 ^ n)⁻¹)

/-- Smooth in a neighborhood of the window (smooth velocity
representative on an open time set). -/
def Regular (n : ℕ) (u : ℝ → H0) : Prop :=
  ∃ I : Set ℝ, IsOpen I ∧ window n ⊆ I ∧
  ∃ v : ℝ → R3 → R3, ContDiffOn ℝ ∞ (Function.uncurry v) (I ×ˢ univ) ∧
    ∀ t ∈ I, v t =ᵐ[volume] u t

/-- Event in the window and region O, after regular restart:
on an interval ending at the event time the solution agrees with
a strong solution with that singularity, having one singular site
and satisfying the Type I spatial envelope.
Agreement on `[s, s + e.1)`, in L² at each time.

`s` is restart time. The window constraint is only on event time,
not on restart time. -/
def EventIn (ν : ℝ) (n : ℕ) (O : Set R3) (u : ℝ → H0) : Prop :=
  ∃ s ≥ 0, ∃ f : H3, Solenoidal f ∧ ∃ e : Event, ∃ C,
    ViscosityControl.First C ν f e ∧
    s + e.1 ∈ interior (window n) ∧ e.2 ∈ O ∧
    ∀ t ∈ Ico 0 e.1, u (s + t) = LerayHopf.toH0 (SobolevSolution.solution ν 1 f t)

/-- Possible indices. -/
def possible (g : H0) (δ ν : ℝ) : Set ℕ :=
  {n | ∃ u, Perturbed ν δ g u ∧ ¬ Regular n u}

/-- Compulsory indices in O. -/
def compulsory (g : H0) (δ : ℝ) (O : Set R3) (ν : ℝ) : Set ℕ :=
  {n | ∀ u, Perturbed ν δ g u → EventIn ν n O u}

/-- There is a datum in solenoidal X that meets the targets for possible windows. -/
def PossibleBounds (δ : ℝ) (L U : ℝ → ℝ) : Prop :=
  ∃ g : H0, Solenoidal g ∧ InX g ∧ ∃ c > 0,
    ∀ ν ≥ 1, Shares (possible g δ ν) (c * L ν) (c * U ν)

/-- A datum in solenoidal X that meets even the simultaneous targets for
compulsory windows (singularities near zero in space). -/
def Realizes (g : H0) (δ : ℝ) (L U : ℝ → ℝ) : Prop :=
  Solenoidal g ∧ InX g ∧ ∃ c > 0, ∀ O ∈ 𝓝 0, SharesUniform (compulsory g δ O) c L U

/-- Additional properties of the realizing datum; `r` the prescribed support radius. -/
def Bonuses (g : H0) (m : ℕ) (r : ℝ) : Prop :=
  BelowHalf g ∧
  ∃ v : R3 → R3, v =ᵐ[volume] g ∧ ContDiffOn ℝ ∞ v ({0}ᶜ) ∧
    Function.support v ⊆ Metric.closedBall 0 r ∧ HasVanishingMoments m v

def Sharp : Prop :=
  ∀ m : ℕ, ∃ δ₀ > 0, ∀ δ ∈ Icc (0 : ℝ) δ₀,
    ∀ (L U : ℝ → ℝ), (∀ ν ≥ 1, 0 ≤ L ν) → (∀ ν ≥ 1, 0 ≤ U ν) →
      (PossibleBounds δ L U ↔ Costs L U) ∧
      (Costs L U ↔ ∃ g, Realizes g δ L U) ∧
      (Costs L U → ∀ r > 0, ∃ g, Realizes g δ L U ∧ Bonuses g m r)

end SingularTimeDensity

end

end OAI.MathematicalPhysics.NavierStokes
