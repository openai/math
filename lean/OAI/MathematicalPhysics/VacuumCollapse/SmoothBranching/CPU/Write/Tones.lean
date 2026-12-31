module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CodeCalendarParam
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPULane
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManBase

/-! # Tones for writing

Cr. Harmonic protocol for replay emissions. At a fixed write job
(stack and lane), the waves have slightly different carriers, indexed
by angular frequencies. We also allow two freedoms in adjusting the
two small angular phases: shearing by a fixed 2×2 matrix, and
precentering by a function of "time" (emission coordinate).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write

set_option autoImplicit false

@[expose] public section

noncomputable section

open Ultra Cal Param Matrix

abbrev Harm := Fin 2 → ℤ

/-- Angular adjustments at a write job (stack, lane). -/
class Angular where
  shear : Hy (ℤ → Lane → Mat 2 2)
  offset : Hy (ℤ → Lane → ℝ → V 2)

/-- Calibration: complex multiplier for the payload (Cr3.2),
chosen for the projected command normalization in Cs6. -/
class Ink where
  ink : Hy (ℤ → Lane → ℂ)

export Angular (shear offset)
export Ink (ink)

/-- Base wavelength for writes. -/
def h [Device] : Hy (ℤ → ℝ) := fun k => cal.h (cal.yearOfStack k)

/-- Additional source scale at dark lanes. -/
def darkScale [Device] : Hy (ℤ → Lane → ℝ) :=
  fun k l => if l.2 = none then 1 else h k ^ (1 - ι)

/-- Real vector of harmonic frequencies. -/
def freq (n : Harm) : V 2 := fun i => (n i : ℝ)

/-- Dyadic box radius (order `h^(-1.01α)`). -/
def radius [Device] : Hy (ℤ → ℕ) :=
  fun k => 2 ^ (cal.level (cal.yearOfStack k) * 256 * 101 / (50 * (2 * invHalf + 1)))

def harmonics [Device] : Hy (ℤ → Finset Harm) :=
  fun k => Fintype.piFinset fun _ => Finset.Icc (-(radius k : ℤ)) (radius k)

/-- Small vector giving frequency slope of the carrier detuning. -/
def slope [Device] : Hy (ℤ → V 2) :=
  fun k => ![h k ^ (0.02 : ℝ), h k ^ (0.02 - 3 * α)]

def Q [Device] : Hy (ℤ → Harm → ℝ) :=
  fun k n => 1 + slope k ⬝ᵥ freq n

/-- Modulation frequencies on slots two and three, after
conjugation incorporated. -/
def ν [Angular] : Hy (ℤ → Lane → Harm → V 2) :=
  fun k l n => (shear k l)ᵀ *ᵥ freq n

/-- Small angle variable, and slope wrt that variable:
`Q = 1 + tilt · ell`. -/
def ell [Device] [Angular] : Hy (ℤ → Lane → Harm → V 2) :=
  fun k l n => h k ^ (3 * α) • ν k l n

def tilt [Device] [Angular] : Hy (ℤ → Lane → V 2) :=
  fun k l => h k ^ (-(3 * α)) • ((shear k l)⁻¹ *ᵥ slope k)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write
