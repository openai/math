module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.Scene.SceneFit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MergerRun
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchTarget

/-!
# Station parameters for the horizon construction

These are for Theorem A, in chamber E.

Station-level data independent of the stride are `SceneData`.
The verification requirement on these data is `SceneOK`. Then,
for sufficiently long stride we can also choose `SceneRadius` to
have `SceneStride`, by `Scene.FitAPI`. This gives access to the
graph construction for configurations fitting the conditions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section

class SceneData where
  /-- Source angle at seam. -/
  src : V 3
  /-- Sink angle at seam. -/
  sink : V 3
  χ : ℝ
  inner : ℝ

def SceneData.s [BaseStation] [ECore] [SceneData] : Graph.Scene where
  P := BaseStation.P
  g := BaseStation.e
  Γ := ECore.Γ
  src := SceneData.src
  sink := SceneData.sink
  χ := SceneData.χ

class SceneOK [Target] [BaseStation] [ECore] [SceneData] : Prop where
  valid : SceneData.s.Valid (Target.r + 10000) SceneData.inner
  pin : ∀ t, ECore.src t = sp (SceneData.s.pinPt t)

class SceneRadius where
  radius : ℝ

def SceneData.model [BaseStation] [ECore] [SceneData] [SceneRadius] : Graph.NSModel :=
  SceneData.s.model SceneRadius.radius

class SceneStride [Target] [BaseStation] [ECore] [SceneData] [Stride] [SceneRadius] : Prop where
  ready : SceneData.s.Ready (Target.r + 10000) Stride.T SceneRadius.radius

open Filter in
theorem SceneOK.stride [Graph.Scene.FitAPI]
    [Target] [BaseStation] [ECore] [SceneData] [SceneOK] :
    ∀ᶠ n : ℕ in atTop, ∀ [Stride], Stride.reps = n → ∃ _ : SceneRadius, SceneStride := by
  refine SceneOK.valid.ready.mono fun n hn => ?_
  intro _ he
  obtain ⟨r, hr⟩ := hn
  subst n
  let : SceneRadius := ⟨r⟩
  exact ⟨inferInstance, ⟨hr⟩⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
