module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSymbol
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAxis
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Raw.WaveEinsteinSymbolRing

-- internal

/-!
# Focal polarization (V K5)

Notation for the complexified plane-wave amplitudes used in the
quartic interaction. `g` is the metric (temporal) at the vertex
and `d` is an angular label in the sky frame.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Quartic

set_option autoImplicit false
@[expose] public section
noncomputable section

open ER

variable (g : Ten ℝ)

/-- Inverse metric over ℂ. -/
def cup : Ten ℂ := fun i => invTen g i

/-- Plane frequency (a covector; components are real). -/
def cq (d : X 3) : Four ℂ := fun i => Mat.skyQ (unpack g) d i

/-- The Lorenz condition on a face amplitude. -/
def Czero (d : X 3) (H : Ten ℂ) : Prop :=
  Raw.symC (cup g) (cq g d) H = 0

/-- Lorenz and circular. -/
def Circular (d : X 3) (H : Ten ℂ) : Prop :=
  Czero g d H ∧ Raw.deWitt (cup g) H H = 0

/-- For Lorenz amplitudes this equals the real part of the Hermitian TT
pairing. -/
def intensity (H K : Ten ℂ) : ℝ :=
  (Raw.deWitt (cup g) (star H) K).re

open ER.Raw
variable {g} {d : X 3} {h : Ten ℂ}

theorem Czero.smul (a : Czero g d h) (z : ℂ) : Czero g d (z • h) := /-impl-/ by
  rw [Czero, (symC_linear _ _).map_smul, a, smul_zero]

theorem Circular.smul (a : Circular g d h) (z : ℂ) : Circular g d (z • h) := /-impl-/ by
  refine ⟨a.1.smul z, ?_⟩
  rw [(deWitt_linear _ _).map_smul, deWitt_comm, (deWitt_linear _ _).map_smul, a.2,
    smul_zero, smul_zero]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Quartic
