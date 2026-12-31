module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Pin.Dynamics

/-!
# Locality of pin data

Exact through-germ agreement for the shooting device, and on the cage
for tangency. Used to extend the expanding metric after calibration.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Pin

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Topology Bichar

class CongrAPI : Prop where
  trapped {g g' : Met} {K : Set (V 3)} {e : Phase} (ht : Trapped g K e)
    (h : ∀ x ∈ cage K, g =ᶠ[𝓝 x] g') : Trapped g' K e
  ray_eq {g g' : Met} {K : Set (V 3)} {e : Phase} (ht : Trapped g K e)
    (h : ∀ x ∈ cage K, g =ᶠ[𝓝 x] g') : ray g 0 e = ray g' 0 e
  tangent {g g' : Met} {P : ℝ} {K : Set (V 3)} {e : Phase} (ht : Tangency g P K e)
    (h : ∀ x ∈ cage K, g =ᶠ[𝓝 x] g') : Tangency g' P K e
  armed {g g' : Met} {P k : ℝ} {U : Set (V 4)} {D : Device} (ha : D.Armed g P k U)
    (h : EqOn g g' (interior U)) : D.Armed g' P k U
  shots {g g' : Met} {P k : ℝ} {U : Set (V 4)} {D : Device} (ha : D.Armed g P k U)
    (h : EqOn g g' (interior U)) : D.shot g P = D.shot g' P

variable [CongrAPI] {g g' : Met} {P k : ℝ} {K : Set (V 3)} {e : Phase}

theorem Trapped.congr (ht : Trapped g K e) (h : ∀ x ∈ cage K, g =ᶠ[𝓝 x] g') :
    Trapped g' K e := CongrAPI.trapped ht h

namespace Trapped
export CongrAPI (ray_eq)

theorem pRay_eq (ht : Trapped g K e) (h : ∀ x ∈ cage K, g =ᶠ[𝓝 x] g') :
    pRay g 0 e = pRay g' 0 e := by
  funext t; unfold pRay; rw [ht.ray_eq h]

end Trapped

theorem Tangency.congr (ht : Tangency g P K e) (h : ∀ x ∈ cage K, g =ᶠ[𝓝 x] g') :
    Tangency g' P K e := CongrAPI.tangent ht h

namespace Device

variable {U : Set (V 4)} {D : Device}

namespace Armed

variable (ha : D.Armed g P k U) (h : EqOn g g' (interior U))
include ha h

theorem congr : D.Armed g' P k U := CongrAPI.armed ha h

theorem shot_eq : D.shot g P = D.shot g' P := CongrAPI.shots ha h

theorem state_eq : D.state g P = D.state g' P := by unfold state; rw [ha.shot_eq h]

theorem read_eq : D.read g P = D.read g' P := by unfold read; rw [ha.shot_eq h]

theorem axis_eq : D.axis g P = D.axis g' P := by unfold axis; rw [ha.shot_eq h]

theorem shape_eq : D.shape g P = D.shape g' P := by
  unfold shape; rw [ha.state_eq h, ha.axis_eq h]

theorem scale_eq : D.scale g P = D.scale g' P := by
  unfold scale; rw [ha.read_eq h, ha.shape_eq h]

end Armed

theorem Centered.congr (hc : D.Centered g P U e) (h : EqOn g g' (interior U)) :
    D.Centered g' P U e where
  toArmed := hc.toArmed.congr h
  state_eq := (hc.toArmed.state_eq h).symm.trans hc.state_eq
  read_zero := (hc.toArmed.read_eq h).symm.trans hc.read_zero

end Device

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Pin
