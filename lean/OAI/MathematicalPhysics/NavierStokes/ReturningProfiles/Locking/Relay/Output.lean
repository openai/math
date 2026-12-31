module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.SecantChallenge
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Feeds

/-!
# Three passage bills

§11: second-order secant control through the travel stages.
At each passage we pay:

* payload(s), through the grade needed next;
* vorticity report (full challenges), on the closed time interval of the passage;
* on Issue also wall emission, to close the challenge.

Absolute high norms reset at Minus departure. For a low-grade
challenge the first passage can use the lower grade; after that
even a low-grade challenge earns high packet norms.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates
open scoped OAI.Analysis.VectorCalculus

@[expose] public noncomputable section
namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Relay

open Analysis.AsymptoticField StableCascade.CapsuleExposure StableCascade.Mesh StableCascade.PhysicalCascade Set
open scoped Analysis.VectorCalculus.FastVector

section
variable [Scale] [Params] [Width] [Calendar] [Almanac] [Markers]
variable [SlotSession] [Intake] [Command] [Swept] [TripFeed]
variable {i : ℕ}

def Report (c : Challenge i) (p : Passage) : Prop :=
  c.full = true → ∀ t ∈ p.leg,
    c.P.Jets (m+2) (m+1) m (high 947.9 i) (high 947.9 i)
      (fun b => TripFeed.tripQ (c.s b) p t) univ

section
variable [Arrival]

structure DockBill (c : Challenge i) : Prop where
  cargo : c.P.Cargo .late .accept c.kb c.kd (high 929.9 i) (high 930.1 i)
    (fun b => Arrival.cargo (c.s b))
  q : Report c .dock

class Docked : Prop where
  good : Ev i, ∀ c : Challenge i, DockBill c

end

section
variable [Midpoint]

structure SailBill (c : Challenge i) : Prop where
  cargo : c.P.Cargo .early .pass (m+2) (m+1) (high 929.5 i) (high 944.95 i)
    (fun b => Midpoint.cargo (c.s b))
  pass : c.P.Cargo .late .pass (m+2) (m+1) (high 929.5 i) (high 944.95 i)
    (fun b => Midpoint.pass (c.s b))
  q : Report c .sail

class Sailed : Prop where
  good : Ev i, ∀ c : Challenge i, SailBill c

end

section
variable [Post]

structure IssueBill (c : Challenge i) : Prop where
  packet : c.P.Cargo .late .issue (m+2) (m+1) (high 929.6 i) (high 946 i)
    (fun b => Post.packet (c.s b))
  wall : c.P'.Bill (1/2) (fun b => Post.wall (c.s b))
  q : Report c .issue

class Issued : Prop where
  good : Ev i, ∀ c : Challenge i, IssueBill c

end

/-- Through all three passages. -/
class Reported : Prop where
  good : Ev i, ∀ c : Challenge i, ∀ p, Report c p

end

theorem report : WStep (Docked Sailed Issued) (: Reported) := by
  filter_upwards
  intros
  constructor
  filter_upwards [Docked.good, Sailed.good, Issued.good] with j d s f c
  exact fun
    | .dock => (d c).q
    | .sail => (s c).q
    | .issue => (f c).q

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Relay
