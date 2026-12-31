module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Reflect
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cor.Statement
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cor.Diagonal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Diamond
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Magnify
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Glue
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Static.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assemble.TacticAssemble
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSRegistry

/-!
# Independent radiation

See `independent` below.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

open scoped Assemble
namespace PRS

open ADS ADS.Tangent Cor

/-- Independent limits of the two radiation fields. See `Cor/Statement`.

One diamond has the realization property with any reference family,
in particular those in the reflecting result. We also solve the
realization problem more generally. -/
public structure Independent : Prop where
  references : ∃ (R : ℕ → Scale) (O : ℕ → Offset), Reference R O ∧
    ∀ n, Formed (R n).ref ∧ (R n).Beacon (n + 1)
  diamond : ∃ C : Canvas, G.Capsule C ∧ C.Input ∧ ∀ R O, Reference R O → C.Output R O
  general : DiagonalResult

/-- Apply with hypotheses as in `Results.reflecting`. -/
public theorem reference {R : ℕ → Scale} {O : ℕ → Offset}
    (hg : ∀ n, (R n).Good (n + 1) ∧ Formed (R n).ref ∧ (R n).Beacon (n + 1))
    (hE : ∀ E ∈ Eligible, E.Valid ∧ Regular R O E) : Reference R O := by
  have : Contrast := reflecting.marking.contrast
  exact ⟨fun n => (hg n).1, fun E he => (hE E he).2.exact_tail⟩

private theorem finish [G.RectangleAPI] [DiagonalAPI] : Independent := by
  obtain ⟨_, R, O, _, hg, _, hE, _⟩ := reflecting.reflecting
  have hr := reference hg hE
  obtain ⟨C, hC, hI⟩ := G.RectangleAPI.result
  exact ⟨⟨R, O, hr, fun n => (hg n).2⟩,
    ⟨C, hC, hI, fun _ _ r => DiagonalAPI.result _ _ r C hI⟩, DiagonalAPI.result⟩

end PRS

-- Final assembly, as in `SmoothBranching.Reflect`.

set_option Elab.async false
set_option maxHeartbeats 40000000

/-- Independent limits on the same references. -/
public theorem independent : PRS.Independent := by
  assemble PRS.finish
    (axes := [Ultra.UIdx])
    (scopes := [SmoothBranching.Assembly.Main, SmoothBranching.Assembly.PRS])

/-! For use with `Magnify`. -/

public theorem PRS.staticAPI : Static.API := by
  solve_assembled
    (axes := [Ultra.UIdx])
    (scopes := [SmoothBranching.Assembly.Main, SmoothBranching.Assembly.PRS])

public theorem PRS.edgeAPI : Quiet.EdgeAPI := by
  solve_assembled
    (axes := [Ultra.UIdx])
    (scopes := [SmoothBranching.Assembly.Main, SmoothBranching.Assembly.PRS])

public theorem PRS.weylAPI : Quiet.WeylAPI := by
  solve_assembled
    (axes := [Ultra.UIdx])
    (scopes := [SmoothBranching.Assembly.Main, SmoothBranching.Assembly.PRS])

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
