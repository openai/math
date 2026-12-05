module

public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Normed ball and sphere models for the cubical constructions. -/

namespace OAI

@[expose] public section

namespace GeometricTopology

set_option autoImplicit false
noncomputable section
open Set Topology Metric

/-- Convenient TOP disk convention: cubes (product norm). -/
abbrev Plane := ℝ × ℝ
abbrev ProductThreeSpace := Plane × ℝ

abbrev Ball (V : Type*) [NormedAddCommGroup V] := ↥(Metric.closedBall (0 : V) 1)

def rim {V : Type*} [NormedAddCommGroup V] : Set (Ball V) := {x | ‖x.val‖ = 1}

def center {V : Type*} [NormedAddCommGroup V] : Ball V := ⟨0, by simp⟩

variable {V : Type*} [NormedAddCommGroup V]

theorem rim_closed : IsClosed (rim : Set (Ball V)) :=
  isClosed_eq (continuous_norm.comp continuous_subtype_val) continuous_const

theorem ball_bound (x : Ball V) : ‖x.val‖ ≤ 1 := mem_closedBall_zero_iff.mp x.prop

theorem within_ball (x : Ball V) : x ∉ rim ↔ ‖x.val‖ < 1 :=
  ⟨(lt_of_le_of_ne (ball_bound x) ·), (ne_of_lt ·)⟩

@[simp] theorem center_not_rim : (center : Ball V) ∉ rim := by simp [rim, center]

abbrev Disk := Ball Plane
abbrev ThreeBall := Ball ProductThreeSpace
abbrev SquareBoundary := ↥(rim : Set Disk)
abbrev TwoSphere := ↥(rim : Set ThreeBall)

instance disk_rim_compact [ProperSpace V] : CompactSpace ↥(rim : Set (Ball V)) :=
  isCompact_iff_compactSpace.mp rim_closed.isCompact

example : CompactSpace SquareBoundary := inferInstance
example : CompactSpace TwoSphere := inferInstance

end
end GeometricTopology

end

end OAI
