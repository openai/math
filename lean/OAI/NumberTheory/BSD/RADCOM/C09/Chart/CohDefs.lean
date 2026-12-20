module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.CohDefs
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet

variable (W : Coh) [W.Strict]

abbrev shell : Shell W.G where
  F := W.C.Ob
  Ok := W.Bundle
  η := W.η.ob
  plus := (· ⊞ ·)
  ok_plus := Bundle.plus
  eta_plus := W.η.ob_plusT

def chart : Chart W.shell ℝ where
  D := W.D

def shapes : W.shell.Shapes where
  sub := W.pre
  quot := W.post
  move := W.transport

def shellBox : W.shell.Box W.shell W.shell where
  box := fun A B => (A : W.C.Ob) * B
  ok := Bundle.mul
  eta_box A B := (W.η.splits.split_on A B).src.symm.trans <|
    congrArg Arr.src (Sheet.Map.StrictMul.split_id A B
      (W.η.dom_all _) (W.η.dom_all _))

@[simp] theorem shell_ok : W.shell.Ok = W.Bundle := rfl
@[simp] theorem shell_eta : W.shell.η = W.η.ob := rfl
@[simp] theorem shell_plus : W.shell.plus = ((· ⊞ ·) : W.C.Ob → _ → _) := rfl
@[simp] theorem chart_D : W.chart.D = W.D := rfl
@[simp] theorem chart_reg : W.chart.Reg = W.Reg := rfl
@[simp] theorem chart_deg : W.chart.deg = W.deg := rfl
@[simp] theorem chart_slope : W.chart.slope = W.slope := rfl
@[simp] theorem shapes_sub : W.shapes.sub = W.pre := rfl
@[simp] theorem shapes_quot : W.shapes.quot = W.post := rfl
@[simp] theorem shapes_move : W.shapes.move = W.transport := rfl
@[simp] theorem shellBox_box : W.shellBox.box = ((· * ·) : W.C.Ob → _ → _) := rfl

class ChartTheory : Prop where
  chart_law (W : Coh) [W.Strict] : W.chart.Law
  chart_full (W : Coh) [W.Strict] : W.chart.Full W.shapes
  chart_closed (W : Coh) [W.Strict] [W.Metric] : W.chart.Closed
  chart_monoidal (W : Coh) [W.Strict] :
    W.chart.Monoidal W.shellBox (1 : W.C.Ob)
  chart_integral (W : Coh) [W.Strict] {A B g} :
    W.chart.Integral A B g ↔ W.Integral A B g
  chart_tight (W : Coh) [W.Strict] {A B g} :
    W.chart.Tight A B g ↔ W.Integral A B g ∧ W.Saturated B (W.lift A B g).im
  chart_isom_eq (W : Coh) [W.Strict] {A B} :
    W.chart.Isom A B (W.η.ob A).id → A = B

export ChartTheory
  (chart_law chart_full chart_closed chart_monoidal chart_integral chart_tight chart_isom_eq)

end OAI.NumberTheory.BSD.RADCOM.Coh
