module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.Split
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyCartanBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Fiber
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Config

/-!
# Geometric fields of the regular action

Conventions on the cylinder; comparison with the split Cartan equations and
their exterior residuals. See ADS `xlocal.1–2`.
All forms and metrics here are in canonical frame components unless indicated.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action

set_option autoImplicit false

@[expose] public section
noncomputable section

open CEFE
open scoped FastInstances FastInstances.Normed

/-- Invariant indefinite pairing on the conformal algebra. -/
def algPair (a b : TAlg) : ℝ :=
  -(a.lam * b.lam) + mdot a.e b.p + mdot a.p b.e -
    dot a.γ.1 b.γ.1 + dot a.γ.2 b.γ.2

/-- Hodge operation on high and middle weights of trivectors. -/
def starSlot (m : CEFE.Slot) : CEFE.Slot :=
  (m.1.dual, m.2.2, -m.2.1)

/-- Dual coordinate computed from the split fields. Its pairing with connection
curvature will use `algPair`. -/
def conjugateB (z : Split) : Two TAlg :=
  map₂ (fun m => couple z.I (starSlot m)) z.m

namespace Phase

def split (u : Phase) (p : ESU) : Split :=
  (ESU.I₀ p, ESU.A₀ + u.a, u.F, u.c)

def solder (u : Phase) : Mat 4 4 :=
  legsMat (legs (ESU.A₀ + u.a))

open Matrix in
def metric (u : Phase) : Mat 4 4 :=
  u.solderᵀ * ESU.eta * u.solder

/-- Algebraic conditions at a point on actual fields of the action. -/
structure Good (u : Phase) (p : ESU) : Prop where
  fixes : ∀ i, (u.a i).act (ESU.I₀ p) = 0
  dual : u.b = conjugateB (u.split p)

end Phase

def ofSplit (z : Split) : Phase :=
  (z.U - ESU.A₀, conjugateB z, z.a, z.b)

def splitDeriv (z : ESU → Split) (p : ESU) : SplitD :=
  (Ed (fun x => (z x).I) p,
   Ed₁ (fun x => (z x).U) p,
   Ed₂ (fun x => (z x).b) p,
   Ed₁ (fun x => (z x).a) p)

def toSplit (f : ESU → Phase) (p : ESU) : Split := (f p).split p

def toRaw (f : ESU → Phase) (p : ESU) : Raw :=
  let z := toSplit f
  (z p).raw (splitDeriv z p).da

/-- The residuals in divergence formulation, without matter source. -/
def residual (f : ESU → Phase) (p : ESU) : Res :=
  let z := toSplit f
  (z p).resDiv (splitDeriv z p) 0

/-! ## Background derivatives and graph augmentation -/

/-- Flat covariant exterior derivative on Algebra-valued 1-forms. -/
def connDiff (a : ESU → Frm TAlg) (p : ESU) : Two TAlg :=
  Ed₁ a p + w11 TAlg.br ESU.A₀ (a p)

/-- High-weight projected covariant exterior derivative on 1-forms. -/
def highDiff (a : ESU → Frm LorAlg) (p : ESU) : Two LorAlg :=
  Ed₁ a p + w11 TAlg.op ESU.A₀ (a p)

/-- Combined Levi-Civita and flat covariant gradient. -/
def connGrad (a : ESU → Frm TAlg) (p : ESU) : Frm (Frm TAlg) :=
  fun i j => ED₁ a p i j + (ESU.A₀ i).br (a p j)

def graph (f : ESU → Phase) (p : ESU) : State :=
  (f p, connGrad (fun x => (f x).a) p)

/-! ## Pump data -/

open Ultra

/-- Background at one ultrafilter index. -/
class StagePt where
  /-- Extended smoothly throughout; only values on physical side
  represent actual pump data. This is the pump about which we take
  the action Hessian; the empty AdS reference for the variables
  themselves is encoded as zero. -/
  pump : ESU → Phase

export StagePt (pump)

/-- Background for the reversal experiments. -/
class Stage where
  pt [UIdx] : StagePt

attribute [instance_reducible, instance] Stage.pt

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action
