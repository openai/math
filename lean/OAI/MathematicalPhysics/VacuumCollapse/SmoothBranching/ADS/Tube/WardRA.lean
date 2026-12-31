module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectPastTubeWardLines
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.WardReduction
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.ProfileModes

/-!
# Separation and recovery for amplitude residuals

Two results for the parametrix on the radiating slab.

* Amplitudes separate: negligible synthesis implies negligible soft
  and hard amplitudes. Used on the opening region (after cutoff).
* Recovery of the full equations from the tests used in the fixed
  point problem: `RA.recover`. On soft residuals test by the background
  retarded projection; on hard residuals by symbol rows.

See ADS, atube (parametrix construction and recovery). The envelope
hypothesis here is coarse: we use separation of derivative scales
and of carrier frequencies.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open CEFE
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise Fleet

sb_fix_matrix
open Ultra

/-- Separation. -/
class SepAPI : Prop where
  ghost [Setup] [Ready] [Pick] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] {c : Hy Chord} (hc : Tune c)
      {v : ℝ} {y : HF E} {a : Hy (Hard E)} (ha : Envelope v y a)
      (h : Ghost (Spot slab 2) (y + perform c a)) :
    Ghost (Spot slab 1) y ∧ ∀ k : Hy Charge, Ghost (Spot slab 1) (a k)

open Lines

/-- Residual recovery for the parametrix. The hypotheses are on an
approximate solution candidate u matching history, and on a pair
(soft amplitude y, hard amplitudes a) representing the residual
modulo negligible fields. -/
class RA : Prop where
  recover [Setup] [Ready] [Pick]
      {u : HF Split} (hu : ThroughBounds (u - refSol)) (huK : Ev (known.EqOn u history))
      {c : Hy Chord} (hc : Tune c)
      {v : ℝ} {y : HF Res} {a : Hy (Hard Res)} (ha : Envelope v y a)
      (hap : Ghost (Spot slab 2) ((T u - target) - (y + perform c a)))
      (hy : Ev (Quiet y))
      (hP : Ghost (Spot slab 2) (project frame y))
      (hcmp : ∀ k : Hy Charge, Ev (k ≠ 0 ∧ Band k) →
          Ghost (Spot slab 2) (fun x => playC (Lines.cmp k x) (a k x)))
      (hcok : ∀ k : Hy Charge, Ev (k ≠ 0 ∧ Band k) →
          Ghost (Spot slab 2) (fun x => playC (cok k x) (mapC Res.H (a k x)))) :
    Ghost (Spot slab 2) (T u - target)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube
