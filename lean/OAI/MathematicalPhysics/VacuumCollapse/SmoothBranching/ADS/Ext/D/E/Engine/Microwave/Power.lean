module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Microwave.Flame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Arrow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineVoucherStub

/-!
# Paying for non-axial optical data

ADS dann, F D7. Contract for a star bank. Programs at every date;
usable across age variants. One leg per transaction is a linear
marker launch; clients can install and use the others even before
they know what to pay. Payment is measured by the mixed receipt
Kiln.Batch.bid (at the pilot); not to be confused with the leg's
'bill' (cash label). We encode also the hollow test used for exact
cancellations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Microwave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open Place Aurora Kiln

section
variable [Request] [Design] [Forecast] [Size] [Socket] [Zoom] {b : Book}
  (o : Office b) (s : Flame o.a)

/-- Service guarantees once there is a jet request. Besides leg
conditions for the focused packet, a leading-order calibration for
the **sum**, modulo axial mean, of all transactions for this date
(encoded here by the one Batch bid). -/
structure Burn (d : Date b.page) (F : AXJet b.page) (e : Age) : Prop where
  bill {k} : (s.tick d F) k ≠ 0 → k.bill ≠ 0
  near {k} : (s.tick d F) k ≠ 0 → ∃ p v, Focus o.a k.c p ∧ F v p ≠ 0
  price {q} : Price q F → Price (q - (Rung.order - 1 : ℝ) * b.flameLeaf d.val) (s.tick d F)
  good : Batch.Good o.toJar (s.act d F) e
  night : Batch.Night (s.act d F) d
  self : Batch.Self (s.act d F)
  hollow : Batch.Hollow (s.act d F) d
  bid {q} : Price q F → ∀ v p, Walk b p →
    Price (q + b.i 8) (feeZ b (Batch.bid o (s.act d F) 0 e.j) v p - F v p)

/-- Standing launches with marker leg blank and a service guarantee
for requested activation. The cash-label condition ('free') distinguishes
non-marker launches. -/
structure Stable : Prop where
  mark (d) : s.blank d dims.mark = 0
  blank (d : Date b.page) : Price (b.flameLeaf d.val) (s.blank d)
  self (d) : Batch.Self (s.blank d)
  good (d) {e : Age} : e.Valid b → Batch.Good o.toJar (s.blank d) e
  offers (d i) {w : Widths} : b.blank ≤ w.x → (Age.idle.showing o.toJar).Offers w (s.blank d i)
  night (d) : Batch.Night (s.blank d) d
  hollow (d) : Batch.Hollow (s.blank d) d
  free {d i k} : s.blank d i k ≠ 0 → k.bill = 0
  burn {d : Date b.page} {F : AXJet b.page} {e : Age} : e.Valid b →
    e.stage ≠ .idle → e.j ≤ d.val → F.Ready o.a d e.t → Burn o s d F e

end

/-- One office, programming interface. -/
class Power [Request] [Design] [Forecast] [Size] [Socket] [Charter] : Prop where
  flame [Zoom] (i) (z) (o) : Office.Honest i z o → ∃ s, Stable o s

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Microwave
