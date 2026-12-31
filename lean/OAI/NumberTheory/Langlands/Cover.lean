module

public import OAI.NumberTheory.Langlands.WireSys.Action
public import OAI.NumberTheory.Langlands.LevelScalar
public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.RegularLabel

/-!
# Horizontal covers

Paper 2, fc:lev:cover. We require a regular label on a whole wire of
mass 1, not merely on a scalar interval. No attainment requirement.

For use with a valid base and a compact Lie group (or in some applications
a compact second countable group), with Borel sigma algebra.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {G : Type} [Group G] [TopologicalSpace G]

/-- Projection to the scalar motion group. -/
def TimeGroup.scalar : TimeGroup G →ₜ* TimeGroup Unit :=
  TimeGroup.map 1

namespace FundamentalCurve

/-- A wire-based horizontal cover. -/
structure IsCover (B : Base) [B.R.NeutralTensor] [MeasurableSpace G]
    (D : B.R.wires.SubRightAct (TimeGroup G)) : Prop where
  complete : D.sub.sys.Complete
  continuous : D.IsContinuous
  fix : D.fiber.fix Set.univ = B.D.sub
  extends_scalar : B.D.comp TimeGroup.scalar.toMonoidHom ≤ D
  scales : D.ScalesDegree
  dense : D.sub.CodesDense
  regular : ∃ (X : B.R.N) (m : B.R.wires.Label X G),
    B.R.wires.mass X = 1 ∧ D.fiber.RegularLabel m

end FundamentalCurve
end OAI.NumberTheory.Langlands
