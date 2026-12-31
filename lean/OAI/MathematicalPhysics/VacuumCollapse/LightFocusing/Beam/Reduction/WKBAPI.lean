module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.Factory
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.ReductionGeoAPI
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.TwoLayer
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RF.PairModel

/-!
# Beam spectrum pair model

Two-symbol information for slots suffices for the packed covariance
transport. This is checked for the unmodified `base`: the abstract
renderer takes care of passage to its actual equation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

open SmoothBranching.Micro SmoothBranching.Ultra SmoothBranching.Stat SmoothBranching.Stat.Rf

open SmoothBranching.CEFE

variable {Y : Mfd 3} [Pack Y] (a : Auxiliary Y)

def nextU₁ (t : ℝ) (z : PS 3) : MatC State In₁ :=
  inRight Leg (Two LorAlg) *
    F.behind (a.dSpin.principal t) (fun w => mtx (a.dSpin.K t w.1))
      (a.eval topSpin t) 0 z

/-- Slots equipped with second symbols. Only symbols material to the
pair equation are prescribed:
* In `U₁`, the connection derivative with a pure-left reconstruction of
  the connection's temporal component. Possible contributions two orders
  below (the coframe piece of the output) do not enter.
* In `V₀`, pure-left.
* The other path through the generator is purely coframe at these orders.
-/
structure Weave (o : Ops Y) where
  u : ℝ → PS 3 → MatC State In₀
  v : ℝ → PS 3 → MatC Out₁ State
  mute (t z) : mSnd LegSp SpinSp * v t z = 0
  U₀ : TwoLayer (a.bundle State) (a.bundle In₀) 0 o.U₀ (a.eval topU₀) u
  U₁ : TwoLayer (a.bundle State) (a.bundle In₁) 1 o.U₁ (a.eval topU₁) (nextU₁ a)
  V₀ : TwoLayer (a.bundle Out₀) (a.bundle State) 0 o.V₀ (a.eval topV₀) (fun _ _ => 0)
  V₁ : TwoLayer (a.bundle Out₁) (a.bundle State) 1 o.V₁ (a.eval topV₁) v

def Weaves (o : Ops Y) : Prop := Nonempty (Weave a o)

class WKBAPI : Prop where
  pairModel [Freq] {Y : Mfd 3} [Pack Y] (a : Auxiliary Y) (p : Plan Y) (o : Ops Y)
      (hp : Conforms a p) (ho : ReadyOps a o) (hw : Weaves a o) :
    RF.PairModel (stage a p o) (a.q Freq.N)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction
