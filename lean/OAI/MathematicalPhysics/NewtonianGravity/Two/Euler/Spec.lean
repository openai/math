module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.RadialSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.DelaySpec

public section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Euler

/-- Combined results. -/
structure Spec : Prop where
  ejection : EjectionSpec
  physical : PhysicalSpec
  planar : PlanarSpec
  middle : MiddleSpec
  frame : FrameSpec
  armCut : ArmCutSpec
  hg : Hom.HGSpec
  radial : RadialSpec
  collinear : CollinearSpec
  vFinite : VFiniteSpec
  locus : LocusSpec

end OAI.MathematicalPhysics.NewtonianGravity.Two.Euler
