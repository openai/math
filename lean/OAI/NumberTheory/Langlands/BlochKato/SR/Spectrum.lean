module

public import OAI.Analysis.Langlands.Age.Valid
public import Mathlib.Analysis.Matrix.Normed

/-!
# Fixed spectral space for the closing argument

Paper 9 SR. We will keep fixed a spectral space on a **small** compact
group, even when using layers made from stages with a larger group.
We also keep it fixed across all catalyst parameters. This file:
data for the interface (further atom condition needed later).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Analysis.Langlands

open scoped Matrix

/-- Data kept fixed across campaigns for approximating the upper bound.

* `ι`: coordinates in a marker block.
* `G`: small compact group.
* `M`: score space, typically Hilbert space of spectral samples.
* `U`: linearly acting on marker coordinates,
  e.g. left multiplication by a unitary matrix on a space of matrices.
* `paint`: locally constant pigment; to keep certain thermal
  prescriptions on one pigment.
-/
structure Spectrum (ι : Type) [Fintype ι] [DecidableEq ι] where
  G : Type
  [group : Group G]
  [top : TopologicalSpace G]
  [compact : CompactSpace G]
  [t2 : T2Space G]
  [second : SecondCountableTopology G]
  [meas : MeasurableSpace G]
  [borel : BorelSpace G]
  [isGroup : IsTopologicalGroup G]
  M : Age.Score G
  valid : M.Valid
  U : G → Matrix ι ι ℂ
  unitary (l : G) : (U l)ᴴ * U l = 1
  continuous_U : Continuous U
  reverse (a b : G) : U (a*b) = U b * U a
  Pigment : Type
  [groupPig : Group Pigment]
  paint : G →* Pigment
  color (l : G) : IsOpen {a | paint a = paint l}

namespace Spectrum

attribute [instance] group top compact t2 second meas borel isGroup groupPig

variable {ι : Type} [Fintype ι] [DecidableEq ι] (R : Spectrum ι)

/-- Pitch × small-label space. -/
abbrev Time := TimeGroup R.G

/-- Transfer slot. Positive age, compact continuous with bounded
continuous spectral pairing kernel. -/
structure Tile (f : Age R.G) : Prop where
  nonneg : 0 ≤ f
  compact : f.Compact
  continuous : Continuous (⇑f)
  test : R.M.Test f

/-- Pitch band of width .08 in a single coset. -/
def Narrow (f : Age R.G) : Prop :=
  ∃ (X : ℝ) (l : R.G), ∀ z : R.Time, f z ≠ 0 →
    |z.1.toAdd - X| ≤ 1/25 ∧ R.paint z.2 = R.paint l

/-- Pigment dependence just a single coset mask. -/
def PureColor (f : Age R.G) : Prop :=
  (∃ l : R.G, ∀ z : R.Time, R.paint z.2 ≠ R.paint l → f z = 0) ∧
  ∀ x (a b : R.G), R.paint a = R.paint b → f (x, a) = f (x, b)

/-- Quadratic cost. -/
def cost (f : Age R.G) : ℝ := R.M.I f f / 2

end Spectrum
end OAI.NumberTheory.Langlands.BlochKato.SR
