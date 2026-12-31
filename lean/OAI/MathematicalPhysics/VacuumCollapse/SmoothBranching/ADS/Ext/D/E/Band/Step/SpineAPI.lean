module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Step.Column
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Reserve
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Zeal.Shuttle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Foil
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Badge

/-!
# Linearized comparison at an axial auction

For ADS dann ("Axial reduction and the exposed exterior"), invoking
F D9 on the step of axial reduction.

The proof hinges on a linearized estimate to recover certain retained
slots from measured force (see Column: `Profitable`). For the host slots
we allow a certain slack on the force side of this estimate while imposing
an anchoring condition (`Plumb`) on the field side. For the fresh slots
we must track two prices: how well the primary explains these slots,
and at a finer price, how well our debt prediction explains the violations
of axial frequency. Rather than proving a particular amount of smallness,
we prepare these differences as `Profitable` so that their eventual
estimates can interlock with other slots and nonlinear errors in the
comparison. We also give two results on launches that feed into this:
our debt can be installed cleanly; and in the vacuum chamber the
macro solve launch of a solution is identified up to small errors
with its (oscillatory) retained field.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Step

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Place Engine Engine.Kiln Elastic

variable [Request] [Design] [Forecast] [E.Size] [Socket]

structure Spine [Zoom] {b : Book} (o : Office b) (j : ℕ) : Prop where
  interest {d : Date b.page} : d.val = j → ∀ {K},
    Yarn o j K → keep (.weak (j+1)) K = K →
    companion K = K → Price (rent b j (-0.65)) K →
    Only {X | Age.Choke o.a j X} K →
      Token o d (0, debt o K) ∧
      (K = 0 → debt o K = 0) ∧
      ∀ p l, CartInt l → Packet.seats (debt o K) p l ≠ 0 →
        channel l.1 ∈ Kin.weak (j+1)
  smoke {Y x} : Warp o j Y x → ClearAir o j Y x
  host {u f g ceiling} :
    Yarn o j u → keep (.host j) u = u →
    Only (rail o.a (j-0.18)) u →
    Zeal.Slack o j f → Plumb o j ceiling u g →
    Profitable o j ceiling f u
  fresh {u s esc Y x} :
    Grant o j u s esc → Warp o j Y x →
    let hp := premiere o j u s esc
    let K := invest o j esc
    let f := o.seed (spark o j s esc)
    let z := keep (.fresh j) (tt o x)
    Clean o f →
    Prints o j Y (f + debt o K) →
    Agrees (span o.a j (coreTime j)) (forceP o u hp) 0 ∧
    Profitable o j (b.pay j 3) 0 (z - hp) ∧
    Profitable o j (rent b j 0.25) 0 (off o z - K)

class SpineTheory [Charter] : Prop where
  spine [Zoom] {i z o j} : Badge i z o → Shift o.a j → Spine o j

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Step
