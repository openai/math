module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Microwave.Test
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Ingot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Symbol.Wicket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Fairy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloDawn
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.DetAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloBinderPassportRegistry
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloTick
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# The inputs to the atlas at a compact step

This file supplies two interfaces:

* From the compact yearly data at a step of the iteration, one can
  open the book with preambles and determinant-test condition.
* Given those and admissible G inputs, one can choose a G sprite and
  an atlas with all E packets passing the specified tests.

See ADS `dann`, F.D.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place

set_option autoImplicit false

@[expose] public section
noncomputable section

section

open ZoomCalc T.Glide G.Head
open Stage Stage.Scenario Desk Calendar

variable [Request] [Design] [Forecast]

variable [Touch.Battery]

abbrev Book.Touched [Zoom] (b : Book) : Prop :=
  Touch.Ready Touch.Battery.tests b.ann b.lam b.mz b.w

variable [Block] [Aperture] [Silo.Vista] [Bell] [AlmanacTables] [Script]

class WindowOK : Prop where
  holds [Zoom] [Desk] [Compact] [Scenario] {i : ℤ} :
    letI := Scenario.calendar
    let b := Book.openSet (slip i) hall
    Run i → b.Ready ∧ b.Touched

theorem supplied [Forecast.Ready] [T.Glide.Safe] [T.Det.Receipt] : WindowOK where
  holds {_ _ _ _ i} := by
    let := Scenario.calendar
    intro b hi
    let fee := T.Glide.fee (xw i) (menu i)
    have hb : 1000 * fee ≤ b.w := by
      change _ ≤ xw i / ((menu i).v 245 : ℝ) ^ 80
      unfold fee T.Glide.fee
      eprice [xw_pos i]
    have hpos : 0 ≤ fee := div_nonneg (xw_pos i).le (by positivity)
    have hsmall : fee ≤ b.w := le_trans (by linarith : fee ≤ 1000 * fee) hb
    have hg := annulusFee_gt hi
    have htime := timing hi
    have hc : hall.Coins dw := Silo.arenaK_coins _ _
    refine ⟨⟨rfl, (Safe.holds.regular i hi).mono hsmall, hc.lam.price.mono ?_, hc.mz_int,
      hc.mz.pos, hc.mz.price.mono ?_, htime.inherited_int, htime.inherited_pos,
      htime.inherited_price⟩, (T.Det.Receipt.ready i hi).mono hb⟩
    · have := dw_nonneg
      exact (neg_nonpos.mpr (hpos.trans hsmall)).trans (by positivity)
    · split
      · exact neg_nonpos.mpr (hpos.trans hsmall)
      simp only [neg_le_neg_iff, mul_assoc]
      refine le_trans ?_ (hg.le.trans hsmall)
      exact mul_le_mul_of_nonneg_left (by split <;> eprice []) dw_nonneg

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.E.Place.supplied

section

open ZoomCalc Engine Elastic Elastic.Symbol G.Head

variable [Request] [Design] [Forecast] [Boards] [Quill] [Wicket] [Ingot]

def testPack [Zoom] (b : Book) : Assay :=
  ⟨Microwave.slide, cutProbe, squareProbe, Ingot.checks b⟩

variable [FrameTheory] [Touch.Battery] [Flute]

class Nominee : Prop where
  nominate [Zoom] {i : G.Issue} : i.Credible → (program i).Ready → (program i).Touched →
    ∃ s : Sprite (program i) i.roll, s.Faithful ∧ ∃ a : Atlas (program i),
      a.Credential s (testPack (program i)) Touch.Battery.tests

theorem nominated [Microwave.TestLaw] [Fairy] [Maker] : Nominee where
  nominate {_ i} hc hb h := by
    obtain ⟨tc, ht⟩ := h
    obtain ⟨s, hs, hf⟩ := Fairy.call hc hb
    refine ⟨s, hf, Maker.openAtlas hb ht s hs _ ?_⟩
    refine ⟨Microwave.TestLaw.valid, Wicket.cut_valid, Wicket.square_valid,
      Wicket.cut_read, fun _ _ => Ingot.valid .., ?_⟩
    intro C ys hy he
    have hr := FrameTheory.read hb.regular ht
    refine Ingot.readable _ _ (fun k => ?_) ?_
    · exact (hr.germ _).comp hy (fun c _ => he c)
    · unfold Touch.Chart.frequency
      have hframe := hr.frame.comp hy (fun c _ => he c)
      exact (LiftsOn.const _).mul (hframe.entry ..)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.E.Place.nominated

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place
