module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Microwave.Round
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Guide
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Microwave.Tint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Screen

/-!
# Assembling star power
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Microwave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Matrix

open Place

section
variable [Request] [Design] [Forecast] [Geo.PostTheory] [ElemTheory]
  [FrameTheory] [Zoom]

theorem apron {b roll} {s : Sprite b roll} {o tests} {a : Atlas b}
    (h : a.Record s o tests) (d) :
    Apron a d := by
  have g : Band.Shelter a := ⟨h.toFieldOK, h.ready.width, h.ready.regular⟩
  have gap : Age.α b (d.val + 0.85) < Age.α b (d.val + 0.75) :=
    Age.α_strict _ (by gcongr; norm_num)
  exact ⟨_, h.read.y.post (g.angle gap).wide.lifts, fun _ => (g.angle gap).price _,
    fun _ => g.shades_supp gap, fun _ => g.shades_one gap⟩

open Elastic Elastic.Symbol G.Head Geo

variable [E.Size] [Flute] [Boards] [Quill] [Wicket] [Ingot] [Touch.Battery]
    [Camera] [Pen.Press] [G.Heads]
    [TestLaw] [Tree.Theory] [IntegrationTheory] [Wire]
    [GenericTheory] [Ark.RootTheorem] [MosaicLaw] [BlinkLaw]

theorem boiler {i z} {o : Office (program i)}
    (h : Guide i z o.oracle o.toJar)
    (market : ∀ t : Trial o, t.Market)
    (pole : ∀ s : Shot o, s.Paid) :
    ∃ s : Flame o.a, Stable o s := by
  obtain ⟨_, _, cred⟩ := h.sprite
  have r := cred.toRecord
  exact (cashier r rfl (pane r) (by
    rw [h.roll]
    have j := h.credible.receipt.well.register
    exact (khuge_iff j.limit_pos.le).mpr j.growing)
    (apron r) market pole).flame

end

namespace Query

open Band Geo Velocity
variable [Request] [Design] [Forecast] [FrameTheory] [Zoom] [E.Size]
  {b : Book} {o : Office b} {q : Query o}

abbrev wide (q : Query o) := disc (2.15 * b.d) q.X ×ˢ disc 0 q.p₀

omit [FrameTheory] [E.Size] in
lemma fuzz {x} (hx : Price (2 * b.d) x) : Fuzzy |x| (10 * b.dial.Hdiam) := by
  have hi : High (largeCost b) x := hx.high (by linarith only [large_d b, Band.d_pos b])
  have pos := b.yr.nextScale.Hdiam_pos
  have g := hi.abs_lt b.yr.nextScale.Hdiam.low
  rw [abs_of_pos pos] at g
  exact .of_le (g.le.trans (le_mul_of_one_le_left pos.le (by norm_num)))

namespace Viewport
variable (h : q.Viewport)
include h

lemma shelter : Shelter o.a :=
  ⟨h.venue.toFieldOK, h.ready.width, h.ready.regular⟩

lemma pad_level {x} (m : x ∈ q.pad) : Price (2 * b.d) (b.ann.level x) := by
  have hyp : x ∈ disc (Shelter.radius b) q.X :=
    disc_anti (h.shelter.radius_bound.trans (show _ ≤ 0.75 * hum b by eprice [b.yr.pos])) m
  have level : Price (2 * b.d) (b.ann.level q.X) := by
    rw [Shot.X, h.shelter.chart_level (q.walk.2.mono (small_cost b))]
    exact q.walk.2
  simpa using (Door.high_level h.ready.regular hyp).price.add level

lemma tube : q.pad ⊆ b.ann.tube :=
  fun _ m => h.shelter.tube ((h.pad_level m).mono (small_cost b))

lemma halo {x} (m : x ∈ q.pad) :
    Fuzzy |b.ann.level x| (10 * b.dial.Hdiam) := fuzz (h.pad_level m)

lemma scan [StaffTheory] [OrthoTheory] :
    q.u ∈ b.ann.pocketBand ∧ Fuzzy |q.u 2| (10 * b.dial.Hdiam) ∧
    Ark.Plain b.yr q.p₀ ∧ Ark.Slant b.yr b.ann q.u q.p₀ :=
  ⟨h.stand.band, fuzz q.walk.2,
   h.stand.plain (h.stand.draw ..) q.price_r q.price_s,
   Stand.slant (h.stand.draw ..) q.sr q.ss⟩

end Viewport

omit [FrameTheory] in
lemma sub_wide (q : Query o) : q.tube.set ⊆ q.wide := fun _ m =>
  ⟨disc_anti (show _ ≤ 0.75 * hum b by eprice [b.yr.pos]) m.1,
   disc_anti (show _ ≤ b.i 20 by eprice [b.yr.pos]) m.2⟩

end Query

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Microwave
