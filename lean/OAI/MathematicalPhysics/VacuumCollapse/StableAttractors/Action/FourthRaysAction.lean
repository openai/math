module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.AxialWave
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSymbol

/-!
# Action forms

ERays.5. Smooth displacement norms for the triangular blocks of
the principal wave transport. Quadratic forms avoid local choice of
screen frame. All formulas for either sign without changing frequency.

Theorem API: `ActionAPI`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Action

set_option autoImplicit false

open Fourth ER ER.Raw
open scoped Matrix

/-- Block labels, higher blocks can source lower.
Reduced system: gauge, TT, constraint, in that order.
Standalone auxiliary system: the same form on each block. -/
abbrev Block := Fin 3

/-- Regular null data. -/
structure Cone (g : Ten ℝ) (ξ : X 4) : Prop where
  temporal : Temporal (unpack g)
  null : quad (invTen g) ξ = 0
  ne : ξ ≠ 0

/-- Euclidean length of spatial frequency. -/
def freq (ξ : X 4) : ℝ := len (X.tail ξ)

/-- Weight squared of the displacement norm, in slice half-density convention.
On a regular null covector, positive and homogeneous of degree zero. -/
def weight (g : Ten ℝ) (ξ : X 4) : ℝ :=
  Real.sqrt |Mat.det (unpack g)| * |mv (invTen g) ξ 0| / freq ξ

/-- Pairing on metric fluctuations, per block, before scalar weight. -/
def redPair (b : Block) (g : Ten ℝ) (n : Norms) (ξ : X 4) (h k : Ten ℝ) : ℝ :=
  let u := invTen g
  let η := timePartner u ξ
  match b with
  | 0 => bil n.1 (readX u ξ η h) (readX u ξ η k) * freq ξ ^ 2
  | 1 => deWitt u (projTT g u ξ η h) (projTT g u ξ η k)
  | 2 => bil n.2 (symC u ξ h) (symC u ξ k) / freq ξ ^ 2

def blockPair (k : Shape) (b : Block) (g : Ten ℝ) (n : Norms) (ξ : X 4) :
    (k.Idx → ℝ) → (k.Idx → ℝ) → ℝ :=
  match k with
  | .red => redPair b g n ξ
  | .x => bil n.1
  | .c => bil n.2

/-- The squared-norm matrix for displacement on a block. -/
def form (k : Shape) (b : Block) (g : Ten ℝ) (n : Norms) (ξ : X 4) :
    Matrix k.Idx k.Idx ℝ := Matrix.of fun i j =>
  weight g ξ * blockPair k b g n ξ (Pi.single i 1) (Pi.single j 1)

/-- Block quadratic form. -/
def q (k : Shape) (b : Block) (g : Ten ℝ) (n : Norms) (ξ : X 4) (u : k.Idx → ℝ) : ℝ :=
  u ⬝ᵥ (form k b g n ξ *ᵥ u)

/-- Frequency power in the rate of growth of the block norm (not squared). -/
def power (k : Shape) (b : Block) : ℝ :=
  match k, b with
  | .red, 0 => 1 / 2
  | .red, 2 => -3 / 2
  | _, _ => -1 / 2

/-- The auxiliary decay applies to every block except the middle one in the reduced system. -/
def damp (k : Shape) (b : Block) (σ : ℝ) : ℝ :=
  match k, b with
  | .red, 1 => 0
  | _, _ => σ

/-! ## Rates and conditioning -/

/-- Hamilton vector field on full spacetime cotangent, normalized per slice time. -/
def v (g : TenF) (x ξ : X 4) : X 4 × X 4 :=
  let u := invTen (g x)
  (mv u ξ 0)⁻¹ • (mv u ξ, freqDrift u (grad4 g x) ξ)

/-- Instantaneous rate of log spatial frequency. -/
def logRate (g : TenF) (x ξ : X 4) : ℝ :=
  fderiv ℝ (fun p => Real.log (freq p)) ξ (v g x ξ).2

/-- Rate from the physical scale. -/
def scaleRate (s : Frozen) (g : TenF) (x ξ : X 4) : ℝ :=
  -(z (s.a x) ⬝ᵥ (v g x ξ).1)

/-- Rate for displacement norm on one block. -/
def rate (k : Shape) (b : Block) (s : Frozen) (g : TenF) (x ξ : X 4) (σ : ℝ) : ℝ :=
  scaleRate s g x ξ + power k b * logRate g x ξ + damp k b σ

def Positive (n : Norms) : Prop :=
  Mat.PosDef (unpack n.1) ∧ Mat.PosDef (unpack n.2)

/-- Weak inequality analogue of the damping test. Both signs. -/
def LeRate (u N : Ten ℝ) (dN : Four (Ten ℝ)) (drift : X 4 → X 4 → X 4) (σ : ℝ) : Prop :=
  ∀ ξ, quad u ξ = 0 → mv u ξ 0 ≠ 0 → ∀ w,
    (quad (gDrift u dN ξ) w + 2 * bil N w (drift ξ w)) / mv u ξ 0 ≤ 2 * σ * quad N w

abbrev NormsF := X 4 → Norms

/-- Lyapunov norms at a point; test with upper rate `σ`. -/
structure Decay (s : Frozen) (g : TenF) (n : NormsF) (x : X 4) (σ : ℝ) : Prop where
  pos : Positive (n x)
  xrate : LeRate (invTen (g x)) (n x).1 (fun i => (grad4 n x i).1)
    (xDrift (invTen (g x)) (s.a x) (s.C g x)) σ
  crate : LeRate (invTen (g x)) (n x).2 (fun i => (grad4 n x i).2)
    (cDrift (g x) (invTen (g x)) (s.a x) (s.C g x)) σ

/-- Compactness parameter for the coefficients. -/
def conditioning (g : Ten ℝ) (n : Norms) : ℝ :=
  temporalSize (unpack g) + ‖n‖ + ‖invTen n.1‖ + ‖invTen n.2‖

/-- Cost for off-diagonal couplings, up to constant depending on conditioning. -/
def cost (s : Frozen) (g : TenF) (n : NormsF) (x : X 4) (σ : ℝ) : ℝ :=
  (1 + ‖grad4 g x‖ + ‖grad4 n x‖ + ‖s.a x‖ + |σ|) ^ 2

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Action
