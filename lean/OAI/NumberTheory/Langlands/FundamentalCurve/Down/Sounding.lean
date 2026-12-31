module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Atlas
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Paycheck
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Yaw
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Crest

/-! Studio crest characterization of Ward threshold cuts. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open Var Spindle
open scoped Ac

/-! Bit selects interval above graph vs below. -/
namespace Pier

abbrev col : Col := Col.one.plus Col.one

def wage : Bool → ℝ
  | true => 2
  | false => -2

variable {C : Ac.{0}} [Abel C]

def lo {X : C} (r : Mor X X) : Bool → Sb (bip X X)
  | true => r.graph
  | false => ⊥

def hi {X : C} (r : Mor X X) : Bool → Sb (bip X X)
  | true => ⊤
  | false => r.graph

/-- Send a cut in the graph or over it back to width zero. -/
def reel {X : C} : Bool → Sb (bip X X) → Sb X
  | true => bip.inr.pull
  | false => bip.fst.push

end Pier

variable {M : ModeAlg} {Λ I : Type} [MeasurableSpace Λ] [Fintype I]

def Ward.flag (b : Bool) (k : I → Knob M) (x : I → ℤ) (t : ℝ) :
    Set (Ward M Λ I) :=
  {ω | t ≤ Pier.wage b * ω.read k x}

theorem Ward.meas_flag (b : Bool) (k : I → Knob M) (x : I → ℤ) (t : ℝ) :
    MeasurableSet (flag (Λ := Λ) b k x t) :=
  measurableSet_le measurable_const (measurable_const.mul (Ward.meas ..))

variable {C : Ac.{0}} [Abel C] [Tensor C] [Measured C] [LengthComplete C]
    {X : C} {w : Tree}

def Pier.bay (s : Studio M X) (r : Mor (w.eval X) (w.eval X)) (b : Bool) :
    Set (Studio.cut X w col) :=
  {P | s.reg w col P ∧ lo r b ≤ P ∧ P ≤ hi r b}

structure Sounding (s : Studio M X) (y : Yaw X)
    (m : Meter (Sb (w.eval X)) (Ward M Λ w.pos)) : Prop where
  graph (x : w.pos → ℤ) : x ≠ 0 → s.reg w Pier.col (y.y w (draw x)).graph
  flag (x : w.pos → ℤ) (hx : x ≠ 0) (b : Bool) (k : w.pos → Knob M) (t : ℝ) :
    ∃ P,
      Crest (Pier.bay s (y.y w (draw x)) b) ((aim k).degree s Pier.col) t P ∧
      m.cell (Ward.flag b k x t) = Pier.reel b P

end OAI.NumberTheory.Langlands.FundamentalCurve.Down
