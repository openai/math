module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzADM

/-!
# Reduced Hamiltonian in slice time (definitions)

A future causal momentum is parametrized by its spatial part `p`. Following
the manuscript, all norms used for frequency are Euclidean on components
unless explicitly stated otherwise. The parameter `μ` here is **mass squared**.
For null rays set `μ = 0` throughout. In conformally rescaled coordinates
`μ` can vary over spacetime.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray

set_option autoImplicit false

/-- Phase space (spatial point and spatial momentum). -/
abbrev Phase (n : ℕ) := X n × X n

variable {n : ℕ}

def radicand (g : Mat (n+1)) (μ : ℝ) (p : X n) : ℝ :=
  g.slice.inv.bil p p + μ

/-- Frequency as seen by the slice normal (energy). -/
def energy (g : Mat (n+1)) (μ : ℝ) (p : X n) : ℝ :=
  Real.sqrt (radicand g μ p)

/-- Minus the temporal component of momentum; Hamiltonian in slice time. -/
def ham (g : Mat (n+1)) (μ : ℝ) (p : X n) : ℝ :=
  g.lapse * energy g μ p - g.shift ⬝ᵥ p

def cov (g : Mat (n+1)) (μ : ℝ) (p : X n) : X (n+1) :=
  X.cons (-ham g μ p) p

def vel (g : Mat (n+1)) (μ : ℝ) (p : X n) : X (n+1) :=
  g.inv.mv (cov g μ p)

/-- Derivative of affine parameter in slice time for constant mass. -/
def clock (g : Mat (n+1)) (μ : ℝ) (p : X n) : ℝ :=
  g.lapse / energy g μ p

def freq (z : Phase n) : ℝ := len z.2

def dil (a : ℝ) (z : Phase n) : Phase n := (z.1, a • z.2)

def dir (z : Phase n) : Phase n := dil (freq z)⁻¹ z

/-- Tautological form. -/
def taut (z w : Phase n) : ℝ := z.2 ⬝ᵥ w.1

/-- Symplectic form, here d(p dx). -/
def omega (z w : Phase n) : ℝ := taut z w - taut w z

/-- Hamilton vector field (`omega v (hamil f z) = Df(z) v`). -/
def hamil (f : Phase n → ℝ) (z : Phase n) : Phase n :=
  ((fun i => pd (.inr i) f z), (fun i => -pd (.inl i) f z))

def event (t : ℝ) (z : Phase n) : X (n+1) := X.cons t z.1

variable (G : X (n+1) → Mat (n+1)) (μ : X (n+1) → ℝ)

/-- Minus temporal momentum. -/
def H (t : ℝ) (z : Phase n) : ℝ :=
  ham (G (event t z)) (μ (event t z)) z.2

def rhs (t : ℝ) : Phase n → Phase n := hamil (H G μ t)

/-- Instantaneous log frequency rate along null flow. -/
def rate (t : ℝ) (z : Phase n) : ℝ :=
  (z.2 ⬝ᵥ (rhs G 0 t z).2) / freq z ^ 2

/-- Conditions for the Hamilton flow of a C² metric near a state.
Require positivity of the square-root argument but not of μ itself. -/
structure Good (t : ℝ) (z : Phase n) : Prop where
  metric : TemporalAt 2 G (event t z)
  mass : CAt 2 μ (event t z)
  rad : 0 < radicand (G (event t z)) (μ (event t z)) z.2

/-- A solution in slice time. -/
structure Sol (z : ℝ → Phase n) (I : Set ℝ) : Prop where
  good : ∀ t ∈ I, Good G μ t (z t)
  deriv : ∀ t ∈ I, HasDerivWithinAt z (rhs G μ t (z t)) I t

/-- Low derivative size. -/
def size (x : X (n+1)) : ℝ :=
  temporalSize (G x) + ‖fderiv ℝ G x‖ + ‖fderiv ℝ (fderiv ℝ G) x‖

/-- Regularity condition sufficient for global null flow. -/
def Regular (C : ℝ) : Prop :=
  ∀ x, TemporalAt 2 G x ∧ size G x ≤ C

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray
