module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Engine
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.SecantChallenge
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Sec.Image

/-!
# Through-slot sensitivity

Effective tests on all the primary inputs suffice to pay for a
high-regularity outgoing packet. Enough regularity on the incoming
packet, and we pay for the whole supply and movie.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates
open scoped OAI.Analysis.VectorCalculus

@[expose] public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking

open Analysis.AsymptoticField StableCascade.RegularStages StableCascade.Budget
  StableCascade.Calendar StableCascade.Mesh StableCascade.PhysicalCascade
open scoped Analysis.VectorCalculus.FastVector FastCol Fast Arrow.RawVS

namespace FastPort

variable [Scale] [Params] [Width] [Calendar] {i : ℕ}

-- Cache some instances used in port bills and secant arithmetic.
fast_instances FrameRegistration.HighJet [NormedAddCommGroup, NormedSpace ℝ]
fast_instances (Mesh.Regular i) [NormedSpace ℝ, SMul ℝ]
fast_instances (Singular i) [NormedSpace ℝ, SMul ℝ]
fast_instances (Packet i) [SMul ℝ]
fast_instances (Mesh.Port i) [NormedSpace ℝ, SMul ℝ, Add, Sub, Module ℝ]

end FastPort

open scoped FastPort

section

variable [Scale] [Params] [Width] [Calendar] [Almanac] [Markers]
variable {i : ℕ}

/-- Three row inputs with a priced secant. -/
structure Sec.Test (P : Sec) (x : Fork → Row i) : Prop where
  small : P.Small (high 951 i)⁻¹
  norm (b) : ‖(x b).1‖ ≤ Mesh.outer i
  port : P.Bill 1 (fun b => (x b).1)
  ctrl (a) : a ≤ maxAge → ∀ j, P.Cabling i a j (fun b => (x b).2 a j)

variable [Engine]

/-- Extra regularity of the incoming packet. -/
abbrev Sec.Receives (P : Sec) (x : Fork → Row i) : Prop :=
  P.Cargo .late .issue (m+2) (m+1) (high 929.8 i) 1
    (fun b => (Engine.chair i).b + (x b).1.b)

/-- Extra regularity of the outgoing packet. -/
abbrev Sec.Sends (P : Sec) (x : Fork → Row i) : Prop :=
  P.Cargo .late .issue (m+2) (m+1) (high 929.6 i) (high 946 i)
    (fun b => (Engine.chair i).b + (Engine.give (x b)).b)

structure Sec.Score (P : Sec) (x : Fork → Row i) : Prop where
  give : P.Bill (high 949.2 i) (fun b => Engine.give (x b))
  movie (a) : a ≤ maxAge → P.Movie i a (fun b => Engine.movie (x b))

/-- Engine-level secant guarantee. -/
class Sensitive (i : ℕ) : Prop where
  sends {P : Sec} {x : Fork → Row i} : P.Test x → P.Sends x
  score {P : Sec} {x : Fork → Row i} : P.Test x → P.Receives x → P.Score x

class Sensitivity : Prop where
  good : Ev i, Sensitive i

end

/-! ## Increasing the price -/

namespace Sec

variable {P Q : Sec}

variable [Scale] [Params] [Calendar] [Almanac] [Markers]
variable {i : ℕ}

theorem Test.upsize [Width] {x : Fork → Row i} (h : P.Test x) (r : P.Relax 1 Q 1)
    (s : Q.Small (high 951 i)⁻¹) : Q.Test x where
  small := s
  norm := h.norm
  port := h.port.relax r
  ctrl a ha j := (h.ctrl a ha j).upsize r

end Sec
end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking
