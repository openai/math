module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SpinDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius

/-! # Spin lifts and forms -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching

open Filter
open Complex (I)
open scoped Topology ContDiff ComplexConjugate SmoothBranching.FastInstances

/-- Axial Killing form of the infinitesimal rotation with axial vector a,
in dyad components. -/
def axial (a : V 3) (u : Q) : ℂ := -I * dyad u a

/-- Canonical measurable-style choice of lift on the punctured space.
Not continuous globally. -/
def spinor (x : V 3) : Q :=
  let y := dir x
  if 0 ≤ y 0 then (√(2*(1 + y 0)))⁻¹ • ((1:ℂ) + y 0, (⟨y 1, y 2⟩ : ℂ))
  else (√(2*(1 - y 0)))⁻¹ • ((⟨y 1, -y 2⟩ : ℂ), (1:ℂ) - y 0)

def coordOne : Q →L[ℝ] ℂ := .fst _ _ _
def coordTwo : Q →L[ℝ] ℂ := .snd _ _ _

/-- Normalized vertical form: `vertForm u v = ⟨u,v⟩ / |u|²`. -/
def vertForm (u : Q) : Q →L[ℝ] ℂ :=
  (qsq u)⁻¹ • (conj u.1 • coordOne + conj u.2 • coordTwo)

/-- Half spin connection. -/
def aForm (u : Q) : Q →L[ℝ] ℂ :=
  (-I) • ((Complex.ofRealCLM.comp Complex.imCLM).comp (vertForm u))

/-- Horizontal form; equals dyad applied to `dn`. -/
def zForm (u : Q) : Q →L[ℝ] ℂ :=
  (√2 * (qsq u)⁻¹) • (u.1 • coordTwo - u.2 • coordOne)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP
