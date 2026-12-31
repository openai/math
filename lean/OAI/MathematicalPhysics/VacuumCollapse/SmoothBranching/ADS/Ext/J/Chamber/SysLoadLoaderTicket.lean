module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Chamber.RunnerChamber
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Clip.Arcade
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Pass
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio.Sync

/-!
# Eligibility for a junction solve with load

Besides precision and placement conditions, working in the
junction chamber requires assumptions on angular widths and
the geometry of chord moves. This is to handle load (ADS dann,
dstations) and work with relatively simple profiles on this
piece of the construction. We use a pass from previous
computations, and require the local ray geometry for the new
computations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Chamber

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc D

variable [Request] [Design] [Forecast] [Zoom]

variable (c : Chamber) (s : Stage)

/-- Operating with both WKB procedures in the relevant chamber. -/
structure Setup (d : Slip) : Prop where
  age : d.age ≠ 0
  page : d.oldPage = s.m
  old : d.old = c.y.x
  weight : d.x = s.weight
  dial : c.dial = d.dial
  arcade : Clip.Arcade c.ann d true c.full.air

/-- Geometric and angular clearance. -/
structure LoaderTicket : Prop where
  setup : ∃ d, c.Setup s d
  subcue : c.silent.air.cue ⊆ c.full.air.cue
  submove : c.silent.air.move ⊆ c.full.air.move
  rotates : c.full.Rotates
  rotates' : c.silent.Rotates
  voucher : (Pass.board s.toParams c.dial.a s.fast s.slow).Voucher
    c.ann c.dial.a id c.lead c.ledger

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Chamber
