module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Engine
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Feeds

/-!
# Snapshots on sessions; connection with engine

For the final slot charges we'll combine two resources:
film-level claims on e.g. the years (`Shown`, `Guarded`, `Snapshots`),
and claims through ties and prefix agreements (`Display`).
-/

open OAI.Analysis.Calculus.JetBounds

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates
open scoped OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.Mesh

open Analysis.AsymptoticField Calendar PhysicalCascade

variable [Scale] [Params] [Width] [Calendar]
variable [SlotSession] [Command] [Intake] [Post] [Swept] [Telegraph]
variable [PoseLine] [Camera]

/-- Session-level snapshot qualifications. -/
class Display (i : ℕ) : Prop where
  causal {s s' : SlotSession.Session i} {a l} : Trial s → Trial s' → Now s s' a l →
    movie s a l = movie s' a l
  adjacent {s s' : SlotSession.Session i} {a l} : Linked s s' a l →
    Joined i a l (movie s (a+1) l) (movie s' a l)
  issue {s s' : SlotSession.Session i} : Trial s → Trial s' → Posted s s' → relayed i (movie s) (movie s')
  extra {s : SlotSession.Session i} {a} : Trial s → Morning s a →
    JetBoundOn (m + 10) 1 1 (movie s a 0).q Set.univ (high 948 i)

class Displays : Prop where
  good : Ev i, Display i

/-! ## The sessions behind the playout -/

open ReturningProfiles.Locking

open scoped Analysis.VectorCalculus.FastVector FastCol Fast

def message {i} (s : SlotSession.Session i) : Port i :=
  Port.post (fun a l => Telegraph.k s a l) (fun a l => Telegraph.j s a l)
    (fun a l => Telegraph.d s a l) (fun a l => Telegraph.w s a l)
    (Post.packet s)

variable [Engine]

def absolute {i} (x : Row i) : Port i := Engine.chair i + x.1

/-- One trial has exactly these port and control inputs,
with the indicated outputs. -/
structure Connection {i} (x : Row i) (s : SlotSession.Session i) : Prop where
  trial : Swept.Trial s
  k : Intake.k s = recv (absolute x).Ks
  j : Intake.j s = recv (absolute x).Js
  d : Intake.d s = recv (absolute x).Ds
  w : Intake.w s = recv (absolute x).Ws
  packet : Intake.packet s = (absolute x).b
  ctrl : Command.ctrl s = x.2
  film : movie s = Engine.movie x
  message : message s = Engine.chair i + Engine.give x

class Hub : Prop where
  connect {i} (x : Row i) : ‖x.1‖ ≤ Mesh.outer i → ∃ s, Connection x s
  pad (i) : Connection (Engine.slot i).padded (Swept.padRun i)

end StableCascade.Mesh

end

end OAI.MathematicalPhysics.NavierStokes
