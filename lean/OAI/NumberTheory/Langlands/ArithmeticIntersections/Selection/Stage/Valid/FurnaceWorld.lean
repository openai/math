module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Stage.Valid.Furnace
public import OAI.NumberTheory.Langlands.LMS.JAPI
import OAI.NumberTheory.Langlands.EN.PrintWorld.OK.WorldPrintLaw
import OAI.Geometry.Langlands.BasepointDisplacement
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SolarTitsAPI
import OAI.NumberTheory.Langlands.BT.CAT

/-! # Height law for the kiln -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Stage.Valid

open Geometry.Langlands
open Arith EN
attribute [local instance] Stock.evalPure

variable [HaveSun] [Equipment] {K : LabelKit} {o : Loom K} {B : Base}
    [Full B.R] [Stock B.R] {S : Stage B o} (h : S.Valid)
open ProbabilityTheory _root_.Filter _root_.Topology

theorem world {V : Type} (f : V → B.R.Place)
    (hc : Pairwise fun v w => (f v).Coprime (f w)) :
    WorldLaw (h.kiln.ambient.world f) := by
  let P : PrintWorld (h.kiln.ambient.world f) (B.R.setup f) S.proto.toSGFun 1 :=
    ⟨h.rail.stamp, fun i => (h.loc (f i)).stamp⟩
  have hp : P.OK := ⟨S.proto.neutral,rfl,
    fun x => (one_mul _).symm, fun _ _ _ => rfl⟩
  have : IsCone (h.kiln.ambient.world f).gen := inferInstanceAs (IsCone h.rail.geo)
  apply hp.law (Stock.theory f hc).toGood
  intro A t
  change B.R.rowCost (h.rail.stamp (EN.anchor h.rail.geo A t)) = _
  rw [h.rail.stamp_anchor,h.clear]

theorem dye_dilate (A) (x : State h.rail.geo A)
    (hx : h.dye.clean x) (r) (hr : 0 ≤ r) : h.dye.clean (dilate r x) := by
  show IsGaussian _
  rw [Print.map_dilate]
  have := BTMetric.rankCC (B.R.generic (S.proto.row A))
  exact isGaussian_displacement_zero_dilate hx hr

theorem detect [LMS.JTheory.{0}] (v : B.R.Place) {A} {x y : State h.rail.geo A}
    (e : ∀ r : ℝ, 0 < r → h.sun v (dilate r x) = h.sun v (dilate r y)) : x = y := by
  let X := h.rail.stamp x
  let Y := h.rail.stamp y
  have ht := v.canSpec.tendsto_ratio X Y
  refine dist_eq_zero.mp ?_
  change dist X Y = 0
  refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with r hr
  change 0 = dist (v.canSun (dilate r (h.rail.stamp x))) (v.canSun (dilate r (h.rail.stamp y))) / _
  rw [← Print.map_dilate, ← Print.map_dilate, ← h.stamp_sun, ← h.stamp_sun,
    e r hr, dist_self, zero_div]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Stage.Valid
