module

public import OAI.Geometry.Langlands.EF.World

/-! # Excluding frames -/

public section

namespace OAI.Geometry.Langlands.EF

class FrameAPI : Prop where
  no_frame : ∀ {W : World} {k}, W.RankLE k → ∀ {V} {d : V → V → ℝ}, W.Has d →
    ∀ (x : Axis (k+1) → V) {r : ℝ}, 0 < r →
      (∀ a, d (x a) (x (axisOpp a)) = 2*r) →
      (∀ a b, a.1 ≠ b.1 → d (x a) (x b) ^ 2 ≤ 2*r^2) →
      False

alias World.RankLE.no_frame := FrameAPI.no_frame

end OAI.Geometry.Langlands.EF
