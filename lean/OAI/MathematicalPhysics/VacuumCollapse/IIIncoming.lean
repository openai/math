module

public import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Reference.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Radiation.Statement
public import OAI.MathematicalPhysics.VacuumCollapse.IITipVertex

import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.NewsRecover

-- Providers
import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Registry
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Maximal.CausalMaximalExistence
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Observer
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.Change.ChangeImpl
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.Ell
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Positive
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Strong
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchWideEmbed
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorNormalProof
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPushProof
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Seeley.ManSeeleyProof
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.ConeWave
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.CE.Proof
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.G.Integral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.G.Proof.Transport
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NewsGYM
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.ModelCePersistence
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Plane.Kernel.Assembly
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.Cotton
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.EM.ModelFieldCone
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.Gauge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.Kelvin.Proof
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.Mark
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.ModelMeterTerminal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.Pipe
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.Sphere.Solver
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.News.Power.Radar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.RCurrent
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.RUniqueness
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Wave.First
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Patch.CommonPatchProof
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Static.AspectProof
import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Radiation.Frames
import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Radiation.Universal

/-!
# II.C (incoming news)

Here, assemble UniversalAPI and the recovery theorem. As a bonus
we include the VertexCE corollary.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse

set_option autoImplicit false
open scoped SmoothBranching.Assembly.Main NullInfinity.Assembly
set_option synthInstance.maxSize 3000

open SmoothBranching

open NullInfinity.Radiation
open scoped ContDiff

namespace NullInfinity

public theorem universal_property : UniversalAPI := inferInstance

/-- Paper II principal theorem C, universality part.
Uniqueness: see also `News.Universal.equiv`. -/
public theorem exists_universal {N : Mfd 4} {g : Lor N} {M : Set N} {X : News.Collar}
    {e : V 4 → N} {f : News} (h : News.Retarded g M X e f) :
    ∃ (N : Mfd 4) (g : Lor N) (σ : V 3 → N),
      g.MG Set.univ σ ∧ g.Retarded Set.univ f := by
  let := universal_property
  exact UniversalAPI.exists_universal h.collar

/-- Paper II principal theorem C, existence part (any marking). -/
public theorem incoming {L : Reference} {d v} (h : L.Past ∞ d v) :
    (∃ f, Carries L.c.g L.c.Ω (L.face \ {v}) f) ∧
      ∀ f, Carries L.c.g L.c.Ω (L.face \ {v}) f → RecoversNear d L.m f :=
  Reference.recover h

end NullInfinity

public theorem SmoothBranching.News.Collar.Valid.vertexCE {f : News} {X : News.Collar} (h : X.Valid f) :
    X.VertexCE :=
  NullInfinity.Tip.VertexAPI.through h

end OAI.MathematicalPhysics.VacuumCollapse
