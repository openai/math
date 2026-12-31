module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Stage.Valid.FurnaceWorld
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Kiln.KilnReady
import OAI.NumberTheory.Langlands.LabelFamily.Absorb
import OAI.NumberTheory.Langlands.EN.TablesUltra
import OAI.NumberTheory.Langlands.RailPad

/-! # The kiln is ready for selection -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Stage.Valid
open Arith EN
attribute [local instance] Stock.evalPure

private theorem wide_absorb (F : OrdFrame) : Absorb F.wide :=
  F.labScale.family.absorb_oversized

private theorem wide_control (F : OrdFrame) (G : Geo F.wide) : Control G :=
  Tables.control (tables_ultra (fun _ => tables_finiteKit) (fun _ => True.intro)) G

variable [HaveSun] [Equipment] {K : LabelKit} {o : Loom K} {B : Base}
    [Full B.R] [Stock B.R] {S : Stage B o} (h : S.Valid)

omit [HaveSun] [B.R.Stock] in
private theorem control {L : LMS B.R.B} {c} (rail : L.Rail S.proto.toSGFun c) :
    Control rail.geo := by
  have := wide_control o.proto (L.centerGeo S.wide.toSGFun)
  exact LMS.Rail.hasControl (f := o.proto.enlarge) (F := S.wide.toSGFun) rail

omit [HaveSun] [B.R.Stock] in
private theorem swap {L : LMS B.R.B} {c} (rail : L.Rail S.proto.toSGFun c)
    (pad : ∀ A B, B.bdl.Neutral → L.Pad A B) :
    SwapSplit rail.geo :=
  LMS.Rail.swapSplit (f := o.proto.enlarge) (F := S.wide.toSGFun) rail
    (wide_absorb _) (fun _ _ => pad _ _ (S.wide.neutral _))

theorem ready [LMS.JTheory.{0}] : h.kiln.Ready where
  world := h.world
  dilate_clean := h.dye_dilate
  detect v := h.detect v
  paste v := by
    classical
    intro u hu
    exact (h.guard v).pastingOn u
      (fun _ x y => (Stock.paste v).represents x y hu.nullMeasurableSet)
  controlGen := control h.rail
  controlLoc v := control (h.loc v)
  controlFiber e := control (h.fiber e)
  swapGen := swap h.rail Stock.padGen
  swapLoc v := swap (h.loc v) (Stock.padLoc v)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Stage.Valid
