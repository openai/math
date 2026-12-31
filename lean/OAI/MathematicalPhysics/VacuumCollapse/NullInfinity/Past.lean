module

public import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Reference.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.QuietCenter

import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Reference.Sew
import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.PastWide.Stability

-- Providers
import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Registry
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Edge.Internal.Control
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Maximal.CausalMaximalExistence
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Observer
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.CausalRoughProof
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalSkyFarProof
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Physical.BuildPatch
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Normalize.SolveNormal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Strip
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Sys.Grade
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchWideEmbed
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Eikonal.Solve
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorNormalProof
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.GeometryUnbend
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.Collar.Proof
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.LR.Energy.Integral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.LR.Link
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.Scri.Proof
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.WP.Proof
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PastWedgeFarProof
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.Wedge.WedgeGeometry

/-!
# II.B (past stability)

Here, sew the leg, use PastWide.stable, and discharge all assumptions.
Also include explicitly that there is a maximal development (for the
smooth-category property of MG see DevAPI assembled in SmoothBranching.Proof).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.NullInfinity

set_option autoImplicit false
open scoped SmoothBranching.Assembly.Main Assembly
set_option synthInstance.maxSize 3000

open SmoothBranching

/-- Paper II principal theorem B, past part. -/
public theorem past_stability {L : Reference} {d v} (h : L.Past 4000 d v) :
    ∃ ε > 0, ∀ e : Data, e.SmoothVac → wideSq 1000 (e - d) < ε →
      Past.Complete e ∧
      ∃ (N : Mfd 4) (g : Lor N) (σ : V 3 → N), g.MG Set.univ σ ∧ g.data σ = e := by
  obtain ⟨l, hl, hd, -⟩ := Reference.sew (k := 3985) (n := 2000)
    (by decide) (by decide) (by decide) h
  obtain ⟨ε, he, r⟩ := PastWide.stable hl
  rw [hd] at r
  exact ⟨ε, he, fun e sm b => ⟨r e sm b, Data.SmoothVac.exists_mg sm⟩⟩

end OAI.MathematicalPhysics.VacuumCollapse.NullInfinity
