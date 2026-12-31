module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.CapsJacMode
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Geo.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.LaunchFig
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanBridgeAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KV.Tractor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIReflection
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.CapsChargeSymphony

/-!
# Calibration of compact curvature signals

`eyeMix` is a solution in the free Weyl representation.
Here are the properties used in evaluating charges:
two Cartan curvature two-forms built from the Weyl data transform
correctly under the time and rotation generators, solutions lift
to free fields for the regular action, and the Weyl tensor is
the one obtained from the free metric perturbation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra Wave Wave.WStable Geo Action CEFE
open scoped FastInstances FastInstances.Normed FastInstances.Euclidean

/-- The compact infinitesimal symmetry action on covariantly closed
curvature forms, in Cartan form (time translation plus spatial rotation). -/
def compactLie (a : ℝ) (b : V 3) (P : ESU → Two TAlg) (p : ESU) : Two TAlg :=
  let X := KV.genAt (a, b, 0, 0)
  connDiff (fun q i => ∑ j, (X q).e j • (P q).get j i) p - map₂ (X p).br (P p)

variable [Request] [Design]

def eyeP [Moment] (x : Tune) (p : ESU) : Two TAlg :=
  map₂ (insertJ (ESU.I₀ p)) (eyeMix x p)

def eyeB [Moment] (x : Tune) (p : ESU) : Two TAlg :=
  -map₂ (insertJ (ESU.I₀ p)) (map₂ LorAlg.dual (eyeMix x p))

class Compass [Scene] [SecMetric] : Prop where
  eye_price : ∃ C : ℝ, Ev (∀ x : Tune, Tune.cut low x = x → ‖x‖ ≤ low →
    ∀ w : List (Fin 4), w.length ≤ 1 → ∀ p, ‖Ederivs w (eyeMix x) p‖ ≤ d ^ (-C))
  realize [Moment] (x : Tune) :
    ∃ v, Plain Set.univ v ∧
      (∀ p ∈ ESU.half, (v p).F = eyeMix x p) ∧
      (Tune.inv x = x → ∀ p ∈ ESU.half, pullPhase .inversion v p = v p)
  lie_P [Moment] (x : Tune) (a : ℝ) (b : V 3) {p : ESU} (hp : 0 < ESU.z p) :
    compactLie a b (eyeP x) p = eyeP (Tune.cardLie a b x) p
  lie_B [Moment] (x : Tune) (a : ℝ) (b : V 3) {p : ESU} (hp : 0 < ESU.z p) :
    compactLie a b (eyeB x) p = eyeB (Tune.cardLie a b x) p
  launch [Moment] (x : Tune) (y : V 4) (hy : 0 ≤ defZ y) :
    WGeo.launchFig x y = defZ y •
      lowerR (Skin.disk.jac y) (pull₂ (Skin.disk.jac y) (eyeMix x (Skin.disk.showP y)))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft
