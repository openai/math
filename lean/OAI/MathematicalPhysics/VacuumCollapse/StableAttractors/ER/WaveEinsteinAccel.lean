module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSymbol

/-!
# Acceleration-normalization operator
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER

set_option autoImplicit false

namespace Raw
variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Convert stress to acceleration normalization. -/
def stressToF (g u : Ten R) (r : R) (f : Ten R) : Ten R :=
  (-2 * r) • rev g u f

def FToStress (g u h : Ten R) : Ten R :=
  (-half * unpack u 0 0) • rev g u h

/-- Variation in the metric argument (and dependent u and r). -/
def dStressToF (g u : Ten R) (r : R) (δ f : Ten R) : Ten R :=
  getVar (stressToF (withVar g δ) (withU u δ) (withR u r δ) (withVar f 0))

end Raw

/-- From reduced stress residual to acceleration residual. -/
def accel (g f : Ten ℝ) : Ten ℝ := Raw.stressToF g (invTen g) (normalizer g) f

def unaccel (g h : Ten ℝ) : Ten ℝ := Raw.FToStress g (invTen g) h

def density (g : Ten ℝ) : ℝ := Real.sqrt |Mat.det (unpack g)|

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER
