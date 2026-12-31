module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.FarShapeJet
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.Shape.ShapeAlgebra

/-!
# Projection operations
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.Shape

set_option autoImplicit false

public section
noncomputable section

open SmoothBranching.Ultra
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {d : Drum} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (s : Shape E) (u v : Jet d.zone E) (K K' : Jet d.zone (End E))

lemma q_eq : s.q u = u - s.p u := rfl

lemma p_sub : s.p (u - v) = s.p u - s.p v :=
  Jet.ext fun _ => map_sub _ _ _

lemma q_sub : s.q (u - v) = s.q u - s.q v :=
  Jet.ext fun _ => map_sub _ _ _

lemma pp_sub : s.pp (K - K') = s.pp K - s.pp K' := by
  ext
  simp

lemma pp_ap : (s.pp K).ap u = s.p (K.ap (s.p u)) := rfl

lemma p_ap : s.p (K.ap u) = (s.pp K).ap u + s.p (K.ap (s.q u)) :=
  Jet.ext fun z => s.P_split _ (K z) (u z)

/-- Model properties at a zone point. -/
lemma Good.loc {s : Shape E} (hs : s.Good) [UIdx] (z : d.zone.Loc) : s.At (ang z) :=
  hs.sphere (rad_ang (d.good.x_lt z.property))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.Shape
