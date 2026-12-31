module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIAlgebraPencil
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Pack
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIStage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsStationAPI

/-!
# Basic identities for raw action operators

`RawBasic`: algebra and symmetries.
`RawStation`: orders of empty operators.
`KitCook`: construction of the pump Hessian from these operators.
Compare ADS `xlocal`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open RM Ultra Matrix CEFE
open scoped ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

sb_fix_matrix

def reflectConn (r : Reflection) : COp Ix.a Ix.a :=
  pullOp r (viaConnMat r)

namespace AtI
/-- Raw Hessian at `P` minus raw Hessian at zero. Here `P` takes
ordinary (not signed) connection; the formula is for good `P` with
`P.c = 0`. -/
def baseCell (I : Tcr) (P : Phase) : Matrix Ix.Phase Ix.Phase ℂ :=
  .of fun i j =>
    let u := Pack.vector Pack.phase i
    let v := Pack.vector Pack.phase j
    (bias * (
      quadratic I P.solder u v - quadratic I 1 u v +
      pairBracket u.b P.a v.a + pairBracket v.b P.a u.a + pairBracket P.b u.a v.a) : ℝ)
end AtI

def baseCell (P : Phase) (p : ESU) := AtI.baseCell (ESU.I₀ p) P

def baseMatrix [StagePt] (p : ESU) :=
  baseCell (sideSign p • doublePhase pump p) p

class RawBasic [RawKit] : Prop where
  k_dag [Period] : opEmpty† = opEmpty
  k_bar [Period] : cbarMat opEmpty = opEmpty
  phase_bar [Period] : cbarMat projectPhase = projectPhase
  conn_bar [Period] : cbarMat projectConn = projectConn
  k_reflect [Period] (r : Reflection) :
    opEmpty ⊚ reflectState r = reflectState r ⊚ opEmpty
  phase_reflect [Period] (r : Reflection) :
    projectPhase ⊚ reflectState r = reflectPhase r ⊚ projectPhase
  conn_reflect [Period] (r : Reflection) :
    projectConn ⊚ reflectState r = reflectConn r ⊚ projectConn

  -- Coefficients (tri includes a side sign).
  triCoeff_eq [StagePt] (p a i j) :
    triCoeff p a i j = sideSign p * triCell p.2 (bothSolder pump p) a i j
  quartCoeff_eq (p a b i j) :
    quartCoeff p a b i j = quartCell p.2 a b i j

  tri_real [StagePt] (p a i j) : star (triCoeff p a i j) = triCoeff p a i j
  quart_real (p a b i j) : star (quartCoeff p a b i j) = quartCoeff p a b i j
  tri_comm [StagePt] (p a i j) : triCoeff p a i j = triCoeff p a j i
  quart_comm (p a b i j) : quartCoeff p a b i j = quartCoeff p a b j i
  quart_swap (p a b i j) : quartCoeff p a b i j = quartCoeff p b a i j

  tri_reflect [StagePt] (h : pullPhase .inversion pump = pump)
    (r : Reflection) {p : ESU} (hne : ESU.z p ≠ 0) (x y z) :
    let R := viaPhaseMat r p.2
    triAt p (R *ᵥ x) (R *ᵥ y) (R *ᵥ z) = triAt (r.map p) x y z

  quart_reflect (r : Reflection) (p : ESU) (x y z w) :
    let R := viaPhaseMat r p.2
    quartAt p (R *ᵥ x) (R *ᵥ y) (R *ᵥ z) (R *ᵥ w) =
      quartAt (r.map p) x y z w

  -- Hessian at the pump plus the additional Hessian induced by f.
  baseCell_smooth : ContDiff ℝ ∞ (fun x : Tcr × Phase => AtI.baseCell x.1 x.2)
  baseCell_zero (p) : baseCell 0 p = 0
  baseCell_real (P p i j) : star (baseCell P p i j) = baseCell P p i j
  baseCell_adj (P p) : (baseCell P p)ᴴ = baseCell P p

  base_pow [StagePt] (f : ESU → Phase) (p : ESU) :
    (Pencil.main p.2)ᴴ *
      (baseMatrix p + powMatrix p (Pack.enc Pack.phase (doublePhase f p))) *
      Pencil.main p.2 =
    (Pencil.main p.2)ᴴ *
      (Pencil.mass p.2 (bothSolder (pump + f) p) - Pencil.mass p.2 1) *
      Pencil.main p.2

class RawStation [RawKit] : Prop where
  k : Station 0 opEmpty
  phase : Station 0 projectPhase
  conn : Station (-1) projectConn

class KitCook [Request] [Design] [Scene] [Stage] [RawKit] [Kit] : Prop where
  k_eq : Ev (opK = opEmpty + projectPhase† ⊚ (matrixOp baseMatrix ⊚ projectPhase))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action
