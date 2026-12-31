module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectPastTubeWardLines
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.WardReduction

/-!
# The soft retarded solver

A linear inversion lemma in tube continuation, the analogue of
"Retarded solution for the soft fields" and "Variation on the tube"
(ADS, atube), adapted to a physical-space construction with size
bookkeeping. Use zero gauge data.

The parametrix has "hard" and "soft" components; here we treat the
soft (non-fast-oscillating) component. Its task includes reacting to
the current of opposite hard charges. Thus we must handle sources with
singular profiles concentrated on the tubes. Moreover, we need the
cancellation of the principal speed change due to a particular leading
current (null square) on one sheet. These describe the retarded
linearized operator itself, independently of how the hard components
are constructed and how their interactions give the sources.

See `Seam` for the tube continuation setup, `Profile.Rays` for profile
notation (`FogSource`, `FogVector`, `RayCore`), `Ward.Lines` for `speed`
and `whole`, and `Ward.Reduction` for `Reduced`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra CEFE
open scoped ContDiff FastInstances FastInstances.Normed Fleet

namespace Soft

variable [Setup]

/-- The null-square current of one sheet, as an element of the kinetic row.
Use its smooth global extension (as in `Lines.whole`). -/
def pp [Load] (s : Bool) (x : V 4) : Tri HP :=
  fun i => (0, Lines.whole s x i)

/-- Speed correction of a soft perturbation, in ray coordinates. -/
def shift [Load] (s : Bool) (u : Fld Split) (z : V 4) : ℝ :=
  Lines.speed s (chart s z) (u (chart s z)).e

/-- A leading source contributed from one sheet. -/
structure Lead [Pick] (s : Bool) (f : HF Res) : Prop where
  profile : Rod q s 2 2 f
  slots : Ev (∀ x, (f x).E = 0 ∧ (f x).F = 0)
  aligned : Ev (∀ x ∈ slab, ∃ r : ℝ, (f x).H = r • pp s x)

/-- Source condition for the improved speed estimate. After leading
and early sources are removed, the remainder enjoys a size improvement
on the rods. We don't require the individual parts to be quiet. -/
def Directed [Pick] (g : HF Res) : Prop :=
  ∃ quick early lhs rhs : HF Res,
    Ev (g = quick + early + lhs + rhs) ∧
    FogSource q 2.5 1.98 quick ∧
    FogSource q 2 1.98 early ∧
    Ev (∀ x ∈ slab, crossing ≤ x 0 → early x = 0) ∧
    Lead false lhs ∧ Lead true rhs

/-- A linear solver, internal and parameterized. -/
abbrev Solver := Hy (Par → Fld Res →ₗ[ℝ] Fld Split)

/-- Properties of the soft solver. -/
structure Works (S : Solver) : Prop where
  /-- Continuity in parameters -/
  family :
    Ev (∀ g : Par → Fld Res,
      Family g → (∀ p, Quiet (g p)) → Family (fun p => S p (g p)))
  /-- Reduced equations and support -/
  solves [Pick] :
    Ev (∀ g : Fld Res, Quiet g →
      Quiet (S param g) ∧
      Reduced frame (linT refSol (S param g) - g) (S param g) ∧
      (past.EqOn g 0 → past.EqOn (S param g) 0))
  /-- Main profile estimate -/
  softens [Pick] {g : HF Res}
      (hq : Ev (Quiet g)) (hp : Ev (past.EqOn g 0))
      (hf : FogSource q 2 1.98 g) :
    FogVector q 2 1.95 (S param g)
  /-- Variation on the tube -/
  variation [Pick] {g : HF Res}
      (hq : Ev (Quiet g)) (hp : Ev (past.EqOn g 0)) (hd : Directed g)
      (s : Bool) {z : Hy (V 4)} (hz : RayCore z) (ht : Ev (separated ≤ z 0)) :
    Size (2+b/10) (shift s (S param g) z - shift s (S param g) (middleRay z))

end Soft

/-- The soft solver lemma. -/
class SoftAPI : Prop where
  solve [Setup] [Ready] : ∃ S, Soft.Works S

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube
