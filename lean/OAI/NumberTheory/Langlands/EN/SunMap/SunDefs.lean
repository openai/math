module

public import OAI.NumberTheory.Langlands.Tits.TitsDefs

/-!
# Solar pairing

Given a norm-preserving nonexpansion, points of the source cone determine
directions in the target. Pair with a point there via minus Busemann.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.EN

/-- A norm-preserving nonexpansion. -/
structure SunMap (X Y : Type) [MetricSpace X] [Zero X] [MetricSpace Y] [Zero Y] where
  toFun : X → Y
  norm (x : X) : dist (toFun x) 0 = dist x 0
  dist_le (x x' : X) : dist (toFun x) (toFun x') ≤ dist x x'

namespace SunMap

variable {X Y : Type} [MetricSpace X] [Zero X] [MetricSpace Y] [Zero Y]

instance : CoeFun (SunMap X Y) (fun _ => X → Y) := ⟨toFun⟩
attribute [coe] toFun

/-- Identity sun map. -/
def id (X : Type) [MetricSpace X] [Zero X] : SunMap X X :=
  ⟨_root_.id, fun _ => rfl, fun _ _ => le_rfl⟩

/-- Image direction (when `X` is a cone, `Y` complete CAT(0)). -/
def dir (R : SunMap X Y) (x : X) : Tits Y :=
  Classical.epsilon fun ξ => ∀ t : ℝ, 0 ≤ t → ξ.ray 0 t = R (dilate t x)

/-- Solar pairing (loss). -/
def J (R : SunMap X Y) (x : X) (z : Y) : ℝ :=
  -(R.dir x).busemann 0 z

end SunMap
end OAI.NumberTheory.Langlands.EN
