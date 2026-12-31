module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIAlgebraPencil
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsHomExtOp

/-!
# Raw phase operators

Rows of the phase and graph state; the empty-background raw Hessian
before gauge penalties or normalization; the frequency derivative.
See ADS `xlocal` §§1–2.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open CEFE Matrix Reflection RM
open scoped ContDiff Topology
open scoped FastInstances FastInstances.Normed Matrix.Norms.Elementwise
open scoped FastInstances.Elementwise

sb_fix_matrix

/-! ## Fourier rows -/

def phaseA : COp Ix.Phase Ix.a := MatOp.mmul fun _ => Pencil.rowA
def phaseB : COp Ix.Phase Ix.b := MatOp.mmul fun _ => Pencil.rowB
def phaseC : COp Ix.Phase Ix.c := MatOp.mmul fun _ => Pencil.rowC
def phaseF : COp Ix.Phase Ix.F := MatOp.mmul fun _ => Pencil.rowF

def statePhase : COp Ix.State Ix.Phase := MatOp.mmul fun _ => Pencil.rowVals
def stateGrad : COp Ix.State (Ix.one Ix.a) := MatOp.mmul fun _ => Pencil.rowGrad

def phaseTail : COp Ix.Phase Ix.Phase := 1 - phaseA† ⊚ phaseA

def driveB : COp Ix.b Ix.b := MatOp.mmul fun _ => Pencil.drive

def phaseProj [Period] : COp Ix.Phase Ix.Phase :=
  matrixOp fun p => Pencil.proj p.2

/-! ## Hessian -/

def phaseMass [Period] : COp Ix.Phase Ix.Phase :=
  matrixOp fun p => Pencil.mass p.2 1

def phaseKinetic [Period] : COp Ix.Phase Ix.Phase :=
  phaseB† ⊚ (driveB ⊚ (connDiffOp ⊚ phaseA))

/-- Empty-background Hessian, no stabilizer restriction. -/
def phaseK [Period] : COp Ix.Phase Ix.Phase :=
  phaseMass + (phaseKinetic + phaseKinetic†)

/-- Unsymmetrized flux coefficient. -/
def phaseFluxCell : COp Ix.Phase Ix.Phase :=
  let dt : COp Ix.a Ix.b :=
    MatOp.mmul fun _ => wedge₁ (Icon.cx (ESU.leg 0))
  phaseB† ⊚ (driveB ⊚ (dt ⊚ phaseA))

/-- Frequency derivative of the raw Hessian, in convention ∂t = −iτ. -/
def phaseY : COp Ix.Phase Ix.Phase :=
  (-Complex.I) • (phaseFluxCell - phaseFluxCell†)

attribute [irreducible] phaseKinetic phaseK phaseFluxCell phaseY

/-! ## Unsigned reflection matrices -/

abbrev flipA := turnOp (Pack.one Pack.alg) (turnOne turnAlg)
abbrev flipB := turnOp (Pack.two Pack.alg) (turnTwo turnAlg)
abbrev flipC := turnOp (Pack.one Pack.lor) (turnOne turnLor)
abbrev flipF := turnOp (Pack.two Pack.lor) (turnTwo turnLor)
abbrev flipGrad := turnOp (Pack.one (Pack.one Pack.alg)) (turnOne (turnOne turnAlg))

/-! ## Identities -/

class CoreAPI : Prop where
  -- Row orthogonality and partitions of unity.
  AA : phaseA ⊚ phaseA† = 1
  AB : phaseA ⊚ phaseB† = 0
  AC : phaseA ⊚ phaseC† = 0
  AF : phaseA ⊚ phaseF† = 0
  BA : phaseB ⊚ phaseA† = 0
  BB : phaseB ⊚ phaseB† = 1
  BC : phaseB ⊚ phaseC† = 0
  BF : phaseB ⊚ phaseF† = 0
  CA : phaseC ⊚ phaseA† = 0
  CB : phaseC ⊚ phaseB† = 0
  CC : phaseC ⊚ phaseC† = 1
  CF : phaseC ⊚ phaseF† = 0
  FA : phaseF ⊚ phaseA† = 0
  FB : phaseF ⊚ phaseB† = 0
  FC : phaseF ⊚ phaseC† = 0
  FF : phaseF ⊚ phaseF† = 1
  sum_phase : phaseA† ⊚ phaseA + phaseB† ⊚ phaseB + phaseC† ⊚ phaseC + phaseF† ⊚ phaseF = 1
  PP : statePhase ⊚ statePhase† = 1
  PG : statePhase ⊚ stateGrad† = 0
  GP : stateGrad ⊚ statePhase† = 0
  GG : stateGrad ⊚ stateGrad† = 1
  sum_state : statePhase† ⊚ statePhase + stateGrad† ⊚ stateGrad = 1
  projectConn_eq [RawKit] [Period] : projectConn = phaseA ⊚ projectPhase
  tail_eq : phaseTail = MatOp.mmul fun _ => trimA

  -- Stabilizer.
  proj_sq [Period] : phaseProj ⊚ phaseProj = phaseProj
  A_proj [Period] : phaseA ⊚ phaseProj = project₁Op ⊚ phaseA
  proj_A [Period] : phaseProj ⊚ phaseA† = phaseA† ⊚ project₁Op
  B_proj [Period] : phaseB ⊚ phaseProj = project₂Op ⊚ phaseB
  proj_B [Period] : phaseProj ⊚ phaseB† = phaseB† ⊚ project₂Op
  C_proj [Period] : phaseC ⊚ phaseProj = phaseC
  proj_C [Period] : phaseProj ⊚ phaseC† = phaseC†
  F_proj [Period] : phaseF ⊚ phaseProj = phaseF
  proj_F [Period] : phaseProj ⊚ phaseF† = phaseF†
  drive_proj [Period] : project₂Op† ⊚ driveB = driveB ⊚ project₂Op
  mass_proj [Period] : phaseProj† ⊚ phaseMass = phaseMass ⊚ phaseProj
  K_proj [Period] : phaseProj† ⊚ phaseK = phaseK ⊚ phaseProj

  drive_dag : driveB† = driveB
  mass_dag [Period] : phaseMass† = phaseMass
  mass_A [Period] : phaseMass ⊚ phaseA† = 0
  K_dag [Period] : phaseK† = phaseK
  K_A [Period] : phaseK ⊚ phaseA† = phaseB† ⊚ (driveB ⊚ connDiffOp)
  Y_dag : phaseY† = phaseY
  A_Y_A : phaseA ⊚ (phaseY ⊚ phaseA†) = 0

  -- Conjugation.
  A_bar : barMat phaseA = phaseA
  B_bar : barMat phaseB = phaseB
  C_bar : barMat phaseC = phaseC
  F_bar : barMat phaseF = phaseF
  P_bar : barMat statePhase = statePhase
  G_bar : barMat stateGrad = stateGrad
  drive_bar : barMat driveB = driveB
  proj_bar [Period] : barMat phaseProj = phaseProj
  mass_bar [Period] : barMat phaseMass = phaseMass
  K_bar [Period] : barMat phaseK = phaseK
  Y_bar : barMat phaseY = -phaseY

  -- Reflections.
  A_reflect (r) : phaseA ⊚ reflectPhase r = (connSign r • flipA r) ⊚ phaseA
  B_reflect (r) : phaseB ⊚ reflectPhase r = (-connSign r • flipB r) ⊚ phaseB
  C_reflect (r) : phaseC ⊚ reflectPhase r = flipC r ⊚ phaseC
  F_reflect (r) : phaseF ⊚ reflectPhase r = flipF r ⊚ phaseF
  pull_conn (r) : pullOp r (viaConnMat r) = connSign r • flipA r
  P_reflect (r) : statePhase ⊚ reflectState r = reflectPhase r ⊚ statePhase
  G_reflect (r) : stateGrad ⊚ reflectState r = (connSign r • flipGrad r) ⊚ stateGrad
  drive_reflect (r) : driveB ⊚ flipB r = -(flipB r ⊚ driveB)
  proj_reflect [Period] (r) : phaseProj ⊚ reflectPhase r = reflectPhase r ⊚ phaseProj
  mass_reflect [Period] (r) : phaseMass ⊚ reflectPhase r = reflectPhase r ⊚ phaseMass
  K_reflect [Period] (r) : phaseK ⊚ reflectPhase r = reflectPhase r ⊚ phaseK
  Y_reflect (r) : phaseY ⊚ reflectPhase r = reflectPhase r ⊚ phaseY
  flipA_dag (r) : (flipA r)† = flipA r
  flipB_dag (r) : (flipB r)† = flipB r
  flipC_dag (r) : (flipC r)† = flipC r
  flipF_dag (r) : (flipF r)† = flipF r
  flipGrad_dag (r) : (flipGrad r)† = flipGrad r

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action
