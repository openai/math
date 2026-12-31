module

public import OAI.MathematicalPhysics.VacuumCollapse.VICoreOut
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Sweep
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Star.Extraction

/-!
# Core production with a row-wise law

`Pattern` allows additional guarantees indexed by a common code. The
conclusion of the launch stage is `Achieved` at order `Target.r - 50000`.

We use `ADS.Star.actual` with the common (short) stride and placeholders for
the emitter parameters. The additional guarantees may involve longer
strides in the same chambers. Relabeling with stride and emitter parameters
is harmless to the extraction stability argument; so here we describe the
launch goal allowing those parameters to be set freely *after* construction
of the core.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.CoreOut

set_option autoImplicit false

@[expose] public section
open SmoothBranching

open Filter SmoothBranching.ADS.Star

class Pattern where
  Code : Type
  holds : Code → Core → Prop

/-- Angle continuity for queries around the sample. -/
def Responsive (o : Offer) (r : ℕ) : Prop :=
  ∀ c : ℕ → Core, (∀ i, o.reply (c i)) →
    Approach r (fun i => (c i).toInp) o.sample.toInp →
    Core.AnglesVary (fun i => (c i).h) o.sample.h

/-- Desired production at order `k`. -/
def Achieved [Pattern] (k : ℕ) : Prop :=
  ∃ (row : Row) (p : Pattern.Code), row.Valid k ∧ Responsive row.toOffer (k + 50000) ∧
    ∀ c, row.reply c → Pattern.holds p c

class LaunchWin [Pattern] [Target] : Prop where
  achieved : Achieved (Target.r - 50000)

/-- Planned codes (shared across all probing choices). -/
class RowPlan [Pattern] where
  code : ℕ → Pattern.Code

/-- Success on the run. -/
class PlanOK [Pattern] [RowPlan] [ECore] [Run] [Chambers] [EmitterStart] [Closed.Passage]
    [Folds] : Prop where
  ev : ∀ᶠ n in atTop, ∃ T x decay, (actual n).T ≤ T ∧
    Pattern.holds (RowPlan.code n) {actual n with T, x, decay}

lemma Cert.relabel {r : ℕ} {c : Core} (hc : Cert r c)
    (T : ℝ) (x : V 3) (d : ℝ) (hle : c.T ≤ T) :
    Cert r {c with T, x, decay := d} where
  toClean := {
    input := hc.input
    horizon := hc.horizon
    b_pos := hc.b_pos
    section_lb := hc.section_lb
    regular := hc.regular
    vacuum := hc.vacuum
    leg := hc.leg
  }
  fills := hc.fills
  null_ge := hc.null_ge
  reg_ge := hc.reg_ge
  brief := hc.brief
  agrees := hc.agrees
  smooth := hc.smooth
  tip := hc.tip
  chatter := {
    pos := hc.chatter.pos.trans_le hle
    release := hc.chatter.release.of_le Set.ordConnected_Ici hc.chatter.pos.le hle
    flash := hc.chatter.flash.of_le hle
    itube := hc.chatter.itube
    etube := hc.chatter.etube
  }

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.CoreOut
