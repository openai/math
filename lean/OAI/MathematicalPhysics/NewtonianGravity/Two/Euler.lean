module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Spec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.MassSpec

import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Assembly
import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Hom.HGProofs
import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Conjugacy
import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Planar
import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Physical
import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Step
import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Delay.Charts
import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Delay.Check.Data
import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Delay.Result
import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Delay.Locus

public section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Euler

theorem vFiniteSpec (e : EjectionSpec) (p : PassageSpec) : VFiniteSpec :=
  (Delay.results Delay.chartSpec Delay.Check.verified e p).1

theorem locusSpec (e : EjectionSpec) (p : PassageSpec) (g : GateSpec) : LocusSpec := by
  have h := Delay.results Delay.chartSpec Delay.Check.verified e p
  exact Delay.locus_result p g h.1 h.2

/-- Combined Euler, passage, delay, and planar central-section results. -/
theorem spec (mass : Checks.Mass.Spec) : Spec := by
  have pass := passageSpec ejectionSpec mass
  have vf : VFiniteSpec := vFiniteSpec ejectionSpec pass
  have col := collinearSpec ejectionSpec mass vf.toDelaySpec
  exact
    { ejection := ejectionSpec
      physical := physicalSpec
      planar := planarSpec
      middle := middleSpec
      frame := frameSpec
      armCut := armCutSpec
      hg := Hom.hgSpec
      radial := radialSpec
      collinear := col
      vFinite := vf
      locus := locusSpec ejectionSpec pass col.gates }

end OAI.MathematicalPhysics.NewtonianGravity.Two.Euler
