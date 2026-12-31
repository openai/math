module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Time
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Collar.CommonEmptyGeoCollar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WAction.WaveWBaseActionCore

/-!
# The reflecting wall

The background is AdS in stereographic disk coordinates. See `Collar`
for notation; we refer to ADS qecho, in particular the Legendre
construction. Here we define the boundary operators and classes.

Use FG coordinates near the wall, with defining function `y`.
Translate time as needed for the tangential coordinates. In particular
at a fixed wall point `(t,w)` (always `w ⬝ᵥ w = 1`), the tangential
coordinates are centered at `t`. Hence the 3×3 tangential block uses
`w` for the time direction, `w⊥` for angular directions.

Input `k` is the **compact** tensor (the metric, or a variation)
with respect to `z`. We convert to FG compact using the factor
`(y/z)²`. Thus the radial slot of the metric should be `dy²` near the
wall in the FG representation; or, in the original coordinates,
`k − background` annihilates the radial direction in one slot.

All predicates here are pointwise conditions; they do not include
background assumptions such as symmetry, smoothness, or metric
nondegeneracy. Those should be imposed separately.

* `Radial`: good radial slot (imposed usually in a collar).
* `pack`, `gamma`: compact tensor in FG, and its tangential block.
* `wall`, `coef`: wall value and Taylor coefficients of `gamma`.
* `Clean`: FG tangential coefficients obey Einstein through the trace
  condition on the cubic. I.e., first coefficient zero, second
  coefficient `target` (negative Schouten), cubic trace free. (No
  divergence condition.)
* `RadialVar`, `CleanVar`: linearizations.

We also use weaker conditions on the normal jet in calculations
that don't require exact radial gauge.

* `Soft`: value pure tangential; tensor mirror even through order
  three except possibly for the tangential cubic ('mirror': y ↦ −y).
* `Quiet`: zero through order two, cubic pure tangential.

These do *not* include the trace condition (`CubicTF`).

Finally we include smooth division `strip` of any scalar field by a power
of `z`, using Taylor at the wall. In particular, `res` divides the compact
Euler tensor density by `z^4`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.FG

set_option autoImplicit false

@[expose] public section

noncomputable section

open Collar Cal Filter Ext WAction
open scoped Matrix

abbrev Disk (F E : Type) := V4 F → M4 E
abbrev Wall (F E : Type) := F → V3 F → M3 E

variable {F E : Type} [Field F] [Field E] [Algebra F E]
variable [Algebra ℚ E] [Spots F E] [Streets F]

/-- Neighborhood in the wall. Use at unit `w`. -/
def hoodWall (t : F) (w : V3 F) : Filter (F × V3 F) :=
  hoodJoint t w ⊓ 𝓟 {q | q.2 ⬝ᵥ q.2 = 1}

/-- Background compact metric (with scalars extended if needed). -/
def base (E : Type) [Field E] [Algebra F E] (x : V4 F) : M4 E :=
  (g x).map (algebraMap F E)

/-- Compact variation annihilates the radial vector. -/
def RadialVar (h : Disk F E) (x : V4 F) : Prop :=
  h x *ᵥ (algebraMap F E ∘ put 0 (tail x)) = 0

/-- Radial slot as in the background. -/
def Radial (k : Disk F E) (x : V4 F) : Prop :=
  RadialVar (k - base E) x

/-- Compact tensor in centered FG coordinates. -/
def pack (k : Disk F E) (y t : F) (w : V3 F) : M4 E :=
  let A := (frame y w).map (algebraMap F E)
  co y ^ 2 • (Aᵀ * k (pt y t w) * A)

/-- Tangential block of `pack`. -/
def gamma (k : Disk F E) (y t : F) (w : V3 F) : M3 E :=
  (pack k y t w).submatrix Fin.succ Fin.succ

/-- Induced compact tensor on the wall. -/
def wall (k : Disk F E) : Wall F E :=
  gamma k 0

def packCoef (n : ℕ) (k : Disk F E) (t : F) (w : V3 F) : M4 E :=
  coeffM n (fun y => pack k y t w) 0

/-- Taylor coefficient of tangential block in powers of y. -/
def coef (n : ℕ) (k : Disk F E) (t : F) (w : V3 F) : M3 E :=
  coeffM n (fun y => gamma k y t w) 0

/-- Wall tensor in tangential coordinates centered at `p`. -/
def patch (b : Wall F E) (p : F) (v : V3 F) : M3 E :=
  let A := (turn v).map (algebraMap F E)
  Aᵀ * b (p + radius v - 1) (unit v) * A

/-- Compact tensor in FG coordinates centered at `p`. -/
def collar (k : Disk F E) (p : F) (x : V4 F) : M4 E :=
  let A := (jacCol x).map (algebraMap F E)
  co (x 0) ^ 2 • (Aᵀ * k (col p x) * A)

/-- Negative three-dimensional Schouten tensor. -/
def negSch (b : V3 F → M3 E) (v : V3 F) : M3 E :=
  -EE.Spot.ricci b v + (EE.Spot.scalar b v / 4) • b v

def dNegSch (b c : V3 F → M3 E) (v : V3 F) : M3 E :=
  -EE.Spot.linRicci b c v +
    (EE.Spot.linScalar b c v / 4) • b v + (EE.Spot.scalar b v / 4) • c v

/-- Desired quadratic FG coefficient. -/
def target (b : Wall F E) (t : F) (w : V3 F) : M3 E :=
  negSch (patch b t) w

def dTarget (b c : Wall F E) (t : F) (w : V3 F) : M3 E :=
  dNegSch (patch b t) (patch c t) w

/-- Tangential cubic of `h` trace free in compact wall metric `wall k`. -/
def CubicTF (k h : Disk F E) (t : F) (w : V3 F) : Prop :=
  EE.pair (wall k t w)⁻¹ (coef 3 h t w) = 0

structure Clean (k : Disk F E) (t : F) (w : V3 F) : Prop where
  one : coef 1 k t w = 0
  two : coef 2 k t w = target (wall k) t w
  tf : CubicTF k k t w

structure CleanVar (k h : Disk F E) (t : F) (w : V3 F) : Prop where
  one : coef 1 h t w = 0
  two : coef 2 h t w = dTarget (wall k) (wall h) t w
  tf : EE.pair (wall k t w)⁻¹ (coef 3 h t w) +
       EE.pair (EE.linInv (wall k t w)⁻¹ (wall h t w)) (coef 3 k t w) = 0

/-- Radial gauge through third normal jet (variation). -/
def RadialVar3 (h : Disk F E) (t : F) (w : V3 F) : Prop :=
  ∀ n ≤ 3, ∀ i, packCoef n h t w i 0 = 0

def Radial3 (k : Disk F E) (t : F) (w : V3 F) : Prop :=
  RadialVar3 (k - base E) t w

structure Soft (h : Disk F E) (t : F) (w : V3 F) : Prop where
  value (i : Fin 4) : pack h 0 t w i 0 = 0
  one : coef 1 h t w = 0
  radOne : packCoef 1 h t w 0 0 = 0
  mixed (i : Fin 3) : packCoef 2 h t w i.succ 0 = 0
  radThree : packCoef 3 h t w 0 0 = 0

structure Quiet (h : Disk F E) (t : F) (w : V3 F) : Prop where
  lower (n : ℕ) (hn : n ≤ 2) : packCoef n h t w = 0
  rad (i : Fin 4) : packCoef 3 h t w i 0 = 0

/-! ## Smooth division -/

def rayCoef (n : ℕ) (f : V4 F → E) (t : F) (w : V3 F) : E :=
  coeff n (fun y => f (pt y t w)) 0

/-- Divide by `z^n`. At wall, take Taylor coefficient along FG ray. -/
def strip (n : ℕ) (f : V4 F → E) (x : V4 F) : E :=
  open Classical in
  if z x = 0 then rayCoef n f (x 0) (tail x) else (z x ^ n)⁻¹ • f x

variable {ι κ : Type}

def rayCoefV (n : ℕ) (f : V4 F → ι → E) (t : F) (w : V3 F) : ι → E :=
  fun i => rayCoef n (fun x => f x i) t w

def rayCoefM (n : ℕ) (f : V4 F → Matrix ι κ E) (t : F) (w : V3 F) :
    Matrix ι κ E :=
  Matrix.of fun i j => rayCoef n (fun x => f x i j) t w

def stripV (n : ℕ) (f : V4 F → ι → E) (x : V4 F) : ι → E :=
  fun i => strip n (fun y => f y i) x

def stripM (n : ℕ) (f : V4 F → Matrix ι κ E) (x : V4 F) : Matrix ι κ E :=
  Matrix.of fun i j => strip n (fun y => f y i j) x

/-- Vanishing to order n along the ray. -/
def Vanish (n : ℕ) (f : V4 F → E) (t : F) (w : V3 F) : Prop :=
  ∀ j < n, rayCoef j f t w = 0

def VanishV (n : ℕ) (f : V4 F → ι → E) (t : F) (w : V3 F) : Prop :=
  ∀ j < n, rayCoefV j f t w = 0

def VanishM (n : ℕ) (f : V4 F → Matrix ι κ E) (t : F) (w : V3 F) : Prop :=
  ∀ j < n, rayCoefM j f t w = 0

/-- Contravariant residual: tensor density paired with compact variations. -/
def res (μ : V4 F → E) (k : Disk F E) : Disk F E :=
  stripM 4 (S z μ k)

def dres (μ : V4 F → E) (k h : Disk F E) : Disk F E :=
  stripM 4 (dS z μ k h)

/-! ## Correcting the jets -/

/-- Convert a packed tensor value back to disk coordinates, at `pt y t w`. -/
def unpack (y : F) (w : V3 F) (b : M4 E) : M4 E :=
  let A := (invFrame y w).map (algebraMap F E)
  (co y ^ 2)⁻¹ • (Aᵀ * b * A)

/-- The radial variation with prescribed tangential block, at `pt y t w`. -/
def lay (y : F) (w : V3 F) (b : M3 E) : M4 E :=
  unpack y w (block 0 0 0 b)

/-- Correction to quadratic coefficient. -/
def fix2 (k : Disk F E) (t : F) (w : V3 F) : M3 E :=
  target (wall k) t w - coef 2 k t w

/-- Correction to cubic coefficient. -/
def fix3 (k : Disk F E) (t : F) (w : V3 F) : M3 E :=
  let b := wall k t w
  (-EE.pair b⁻¹ (coef 3 k t w) / 3) • b

def dFix2 (k h : Disk F E) (t : F) (w : V3 F) : M3 E :=
  dTarget (wall k) (wall h) t w - coef 2 h t w

def dFix3 (k h : Disk F E) (t : F) (w : V3 F) : M3 E :=
  let b := wall k t w
  let c := wall h t w
  let d := EE.pair b⁻¹ (coef 3 h t w) + EE.pair (EE.linInv b⁻¹ c) (coef 3 k t w)
  (-d / 3) • b + (-EE.pair b⁻¹ (coef 3 k t w) / 3) • c

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.FG
