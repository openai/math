module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Stage.Valid.Bisque
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Good
public import OAI.NumberTheory.Langlands.LMS.JAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Stage.Celadon
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Stage.Valid.Brush
import OAI.NumberTheory.Langlands.BisqueSpan
import OAI.NumberTheory.Langlands.LMS.Disintegration.DyadicTail
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Stage.Valid.FurnaceReady
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Grid.GridMin
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Kiln.KilnBlue
import OAI.NumberTheory.Langlands.EN.PrintWorld.OK.WorldPrintParallel
import OAI.NumberTheory.Langlands.EN.PrintWorld.OK.WorldPrintCost

/-! # Minimizers stay in the selected world -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Stage.Valid
open Arith EN
attribute [local instance] Stock.evalPure

variable [HaveSun] [Equipment] {K : LabelKit} {o : Loom K} {B : Base}
    [Full B.R] [Stock B.R] {S : Stage B o} (h : S.Valid)

variable {V : Type} (f : V → B.R.Place) {A : Lab K}
local notation "W" => h.draft.sky.world f
local notation "P" => h.draft.lift.world f
local notation "D" => B.R.setup f

theorem world_ok (t : PosReal) : (P t).OK where
  neutral := (S.regs t).neutral
  wt := rfl
  height := h.height t
  sun i := h.solar t (f i)

private theorem site_woven (p) (x : State ((W).geo p) A) :
    S.Woven (fun t => (P t).site p x) := by
  cases p
  · exact h.wovenGen _
  · exact h.wovenLoc _ _

private theorem loc_tail (v : B.R.Place) (x : State (h.draft.sky.loc v) A) (t : Time) :
    DyadicTail (fun n => displacement 0 (h.draft.loc (t.dyadic n) v x)) :=
  v.sections.dyadicTail_displacement ((h.wovenLoc v x).isSquare t) Stock.eval
    (fun _ => (h.clean_iff _).mp ((h.tile v).tint.clean_rep (R := o.grid) x _))

private theorem site_tail (p) (x : State ((W).geo p) A) (t : Time) :
    DyadicTail (fun n => displacement 0 ((P (t.dyadic n)).site p x)) := by
  cases p
  · exact (h.repGen t x).dyadicTail Stock.generic
  · exact h.loc_tail _ x t

variable (hc : Pairwise fun i j => (f i).Coprime (f j))
include hc
open ProbabilityTheory

private theorem span_min [WorldLaw (W)] {s : RefSpec V} (hs : s.Valid (W).wt)
    (z : (W).Refs s A) :
    ∃ y, ∀ t, h.draft.gen t y = (D).minimizer s ((P t).refs z) := by
  let a t := (P t).refs z
  let m t := (D).minimizer s (a t)
  have hw i : S.Woven (fun t => a t i) := h.site_woven f (s.site i) (z i)
  have hr t i : rk (a t i) = 0 := Print.rk_image _ _
  have hd := Stock.theory f hc
  apply h.spans.gen (x := m)
  · exact o.grid.coherent_minimizer hd S.proto.neutral hs a hr hw
  · exact fun t => (h.world_ok f t).parallel_minimizer hd.toGood hs z
  intro (t : Time)
  have hrep : B.R.generic.IsReplicated (S.link A t) (fun n => m (t.dyadic n)) :=
    hd.isReplicated_minimizer Stock.generic (fun _ => (S.regs _).neutral A) hs
      (fun n => a (t.dyadic n))
      (fun i => (hw i).isSquare t) (fun _ => hr _) (fun i => h.site_tail f _ (z i) t)
  have hg : IsGaussian (displacement 0 (m t)) := hrep.gaussian 0
  have rk0 : rk (m t) = 0 := hrep.rk 0
  rw [displacement_eq_gaussianReal hg,rk0,dist_comm]
  simp

theorem world_law [LMS.JTheory.{0}] : WorldLaw (W) := by
  have := h.ready
  exact h.kiln.law o.grid f hc

theorem mapsMin [LMS.JTheory.{0}] (t) : (P t).MapsMin := by
  intro s hs A z
  have := h.world_law f hc
  have := this.cone
  obtain ⟨y,hy⟩ := h.span_min f hc hs z
  exact (h.world_ok f t).map_min (Stock.theory f hc).toGood hs z ⟨y,hy t⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Stage.Valid
