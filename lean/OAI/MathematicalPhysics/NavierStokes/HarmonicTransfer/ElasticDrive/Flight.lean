module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ElasticDrive.Wake
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ResonanceTuning.Statement
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ReadoutAndReference

/-!
# In flight

The full solution has the same pressure matching and jet
control properties as the tuned (masked) engine. Here
"full" refers to solving the ideal equations everywhere;
there remains a separate release step to solve with actual
particles, closing a feedback through `Feed`.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public section

namespace HarmonicTransfer.ElasticDrive

open Analysis.AsymptoticField Packet
open scoped FastPack

variable [Scale] [Capacity] [Challenge] [Playbook] [Vacuum]

section Tune
open ResonanceTuning

variable [Plate] [DirectMap] [Certificate]

class Flight : Prop where
  tuned {s} (hs : Full s) (w) : Tuned w.width (s w).input
  same {s} (hs : Full s) (w) : (s w).mismatch = (directSolve true (s w).input).mismatch
  good {s} (hs : Full s) (w) : Good w.width (s w).mismatch
  kp {s} (hs : Full s) (w) : Packet.kp (s w).mismatch = (s w).mismatch

end Tune

class ReadFlight [Meters] [Shade] [Demand] : Prop where
  read {q : Request} (hq : q.OK) (w) : Rectification.StateReads (run q w) (q.arg w).2

end HarmonicTransfer.ElasticDrive

end

end OAI.MathematicalPhysics.NavierStokes
