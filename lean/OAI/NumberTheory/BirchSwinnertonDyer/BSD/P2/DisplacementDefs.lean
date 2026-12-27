module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ProfileDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PlaceLaws
public import Mathlib.MeasureTheory.Measure.WithDensity


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open MeasureTheory

namespace Displacement

/-- Archimedean density at the identity label. The value at zero doesn't
affect the measure; every neighborhood of zero has infinite mass. -/
def idDensity (t : ℝ) : ℝ :=
  1 / (2 * |1 - Real.exp (-t)|)

/-- Archimedean density at the conjugation label. -/
def conjDensity (t : ℝ) : ℝ :=
  1 / (2 * (1 + Real.exp (-t)))

variable {F : Level}

def archSlice (g : F.G) (ρ : ℝ → ℝ) : Measure F.Time :=
  Measure.map (fun t ↦ ⟨t, g⟩)
    (volume.withDensity fun t ↦ ENNReal.ofReal (ρ t))

variable (w : FPlace F)

def atom (j : ℤ) (g : F.G) : F.Time :=
  ⟨j * Real.log w.p, g⟩

open scoped Classical in
/-- Mass at a single label, finite-place case. -/
def weight (j : ℤ) (g : F.G) : ℝ :=
  if j = 0 then
    if g = 1 then 0
    else Real.log w.p * ∫ u in Set.Ioi (-1 : ℝ), w.ramDist ℚ u g
  else
    Real.log w.p * min 1 (Real.exp (j * Real.log w.p)) * w.frobDist ℚ j g

def atomBand (j : ℤ) : Measure F.Time :=
  Measure.sum (fun g ↦ ENNReal.ofReal (weight w j g) • Measure.dirac (atom w j g))

end Displacement

open Displacement

variable (F : Level)

/-- Displacement measure at one place. -/
def gamma : Place F → Measure F.Time
  | .infinite w => archSlice 1 idDensity + archSlice (w.conjOver ℚ) conjDensity
  | .finite w => Measure.sum (atomBand w)

/-- Sum of displacement measures weighted by place mass. -/
def gammaTotal : Measure F.Time :=
  Measure.sum (fun w ↦ ENNReal.ofReal (F.mass w) • gamma F w)

/-- Kernel `V_w`. The integral need not be well-behaved on supp p in the
archimedean case (we use the Bochner convention of zero when divergent). -/
def potential (w : Place F) (p : Profile) (x : F.Time) : ℝ :=
  x.R * ∫ y, p.down F (x * y) ∂gamma F w

/-- Seam contribution to the local contact at `w`. Used for compact BV `p`, `q`
with zero product almost everywhere, at level `F`. -/
def seamContact (w : Place F) (p q : Profile) : ℝ :=
  F.mass w * ∫ x, p.down F x * potential F w q x

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
