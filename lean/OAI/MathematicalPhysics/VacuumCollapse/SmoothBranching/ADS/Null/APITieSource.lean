module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIStage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APITieDyad
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APIShell
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APITieT
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APITieSymbol

/-!
# Quantization at the source

We spell out the formula for a block of the quadratic correction `tie`.
Compare ADS Xflat, Quantization at the source.

The response symbol from the source `y` to output `x` uses local
**right** quantization on the exchange variable. On the high pair,
we use local **left** quantization, again at `y`. Everything is
sandwiched between spectral dyadic cutoffs; high inputs also have
a temporal frequency cutoff. The latter ensures precise triangular
structure.

There is a corresponding *ray response* `rayTie`, meant to act on
densities after applying the diagonal rule to high pairs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra Micro RM Years Action
open scoped Matrix

/-- Cap aperture at exchange scale `k`. -/
def Tile.aperture (s : Tile) (k : ℝ) : ℝ := (1 + k * s.R) ^ (-1/3 : ℝ)

/-- Broad annular cutoff, 1 for Euclidean lengths in `[1/4,4]`. -/
def wideRing (ξ : V 4) : ℝ :=
  Real.smoothTransition (2 - (ξ ⬝ᵥ ξ) / 16) *
    (1 - Real.smoothTransition (2 - 64 * (ξ ⬝ᵥ ξ)))

section
variable [Period]

/-- Chart bump and half-density factor. -/
def Tile.curtain (s : Tile) (x : ESU) : ℝ :=
  s.chart.pushFn meshCap (fun _ => 1) x

/-- Frame covector corresponding to local torus mode `l`. -/
def Tile.covector (s : Tile) (y : ESU) (l : Λ 4) : V 4 :=
  s.chart.freq (s.chart.focus y) *ᵥ freq l

variable [TieSym]

/-- The right-quantized response kernel for source direction `π`. -/
def bridge (s : Tile) (k : ℝ) (e : Mat 4 4) (x y : ESU) (π : V 4) :
    Ix.State → ℂ :=
  (s.curtain x * s.curtain y) •
    ∑' l : Λ 4,
      let ξ := s.covector y l
      osc l (s.chart.focus x - s.chart.focus y) •
      wideRing (k⁻¹ • ξ) •
      response y.2 e (s.aperture k) ξ π

/-- Response on a ray, before including sign and tile weight.
The source-point solder is passed explicitly; we will in particular
want the empty-background analogue for comparison purposes. -/
def rayTie (s : Tile) (k : ℝ) (e : Mat 4 4) (y : ESU) (π : V 4) :
    StateField :=
  cut k (coeff (fun x => bridge s k e x y π))

end

variable [Request] [Design]

section
variable [Moment]

/-- Activation rule for a block of the correction. -/
def Tile.Ties (s : Tile) (k p p' : ℝ) : Prop :=
  s.Active k ∧
  2 ^ 20 * k ≤ min p p' ∧
  max p p' ≤ s.G ∧
  max p p' ≤ 2 ^ 16 * min p p'

def hWall (k : ℝ) : ℝ :=
  N ^ (-Dwall * thicken) * k ^ (-Dwall)

/-- Wall sign, smoothed to zero near the wall. -/
def smoothSign (k : ℝ) (y : ESU) : ℝ :=
  sideSign y * Real.smoothTransition (2 * |ESU.z y| / hWall k - 1)

variable [Horizon] [StagePt] [TieSym]

/-- Amplitude for quantization on the high pair.
The first high slot, to which the pseudodifferential operator is applied,
is the column index. -/
def tieAmp (s : Tile) (k p : ℝ) (x y : ESU) (π : V 4) (i : Ix.State) :
    Matrix Ix.State Ix.State ℂ :=
  let e := bothSolder pump y
  (s.weight y * smoothSign k y * wideRing (p⁻¹ • π)) •
    bridge s k e x y π i • rayGram y.2 e π

def tieKernel (s : Tile) (k p : ℝ) (x y z : ESU) (i : Ix.State) :
    Matrix Ix.State Ix.State ℂ :=
  (s.curtain y * s.curtain z) •
    ∑' l : Λ 4,
      osc l (s.chart.focus y - s.chart.focus z) •
      tieAmp s k p x y (s.covector y l) i

def tieKernelOp (s : Tile) (k p : ℝ) (u v : ESU → Ix.State → ℂ)
    (x : ESU) (i : Ix.State) : ℂ :=
  hintegral cylVol fun y => hintegral cylVol fun z =>
    v y ⬝ᵥ (tieKernel s k p x y z i *ᵥ u z)

def tieRaw (s : Tile) (k p p' : ℝ) (u v : StateField) : StateField :=
  cut k (coeff (tieKernelOp s k p (toFn (cutT p u)) (toFn (cutT p' v))))

/-- Block of the correction with a given source tile.
Its reflected counterpart is added separately. -/
def tieBlock (s : Tile) (k p p' : ℝ) (u v : StateField) : StateField := by
  classical
  exact if s.Ties k p p' then
      (2 : ℂ)⁻¹ • (tieRaw s k p p' u v + tieRaw s k p' p v u)
    else 0

attribute [irreducible] bridge tieKernel tieBlock

end

/-- Exact block formula. -/
class TieFormula [Scene] [Mosaic] [Stage] [TieSym] [Tie] : Prop where
  tie_eq : Ev (∀ [Horizon] (u v : StateField), tie u v =
    ∑ k ∈ dyads, ∑ p ∈ dyads, ∑ p' ∈ dyads, ∑ s ∈ tiles k,
      let r := reflectState .wall
      tieBlock s k p p' u v + r (tieBlock s k p p' (r u) (r v)))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null
