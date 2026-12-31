module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Invoice.RSiloInvoiceGuarantee
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Invoice.Panel.Chimes
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.BLinkChair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Badge

/-!
# Pairing via chimes

A local criterion: even if programs differ, they need only agree
on certain samples (according to a test that includes nearby-slope
and remote samples). Given a common needle, we then get seed agreement.
This is used for stability under marker edits.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Invoice.Panel

set_option autoImplicit false

public section

open ZoomCalc Pen Score Rotate

variable [Request] [Design] [Forecast] [Press] [Chief] [Zoom]
variable [Pen.Theory] [Pen.SpotTheory]
variable {U : Set K4} {W : World} {p r : Panel}

theorem Chimes.glyphDiff (h : Chimes U p r) (hp : p.Good) (q : ℝ) :
    p.GlyphDiff r U q := by
  intro ct cm ch x hx n act g base flare t
  have stat := Pen.Theory.static hp.ready
  obtain ⟨a, fit, live⟩ := stat.foot act base
  have mem : p.snap.hit n.wing a ∈ U := fit.1 ▸ hx
  have read := stat.record act fit live ch
  obtain ⟨offset, sample⟩ := samples_of_record hp.ready mem live.1 read flare
  have e : p.ink n.lane n.wing t g.take = r.ink n.lane n.wing t g.take :=
    h n.lane _ _ offset sample
  rw [e, sub_self]
  exact Price.zero

variable [Guarantee]

theorem Same.pair_of_chimes (h : p.Same r) (hp : p.Good) (hr : r.Good)
    (ink : Chimes U p r) (g : p.Gated U) (v : p.Visible W) :
    p.Pair r W U :=
  ⟨g, v, h.pilots, (ink.glyphDiff hp _).seedDiff hp hr h⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Invoice.Panel
