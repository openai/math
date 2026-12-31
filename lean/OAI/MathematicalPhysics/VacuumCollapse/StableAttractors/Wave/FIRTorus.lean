module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRTorDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRTorAux

-- internal

/-!
# Torus evolution with delayed feedback

Wellposedness and linearity of `LinearBlock.run`. For bounds also uniform
along sequences of varying blocks see FIR.Robust.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory Torus
open scoped Topology

variable {ι : Type} [Fintype ι]

namespace LinearBlock

variable {b : LinearBlock ι} {t u s r : ℝ}
  {x y : State ι} {f g h : ℝ → State ι}

namespace TorValid
variable (hb : b.TorValid t u s)
include hb

theorem unique (hh : (Y ι).ContOn s h (Icc t u)) (hsol : b.Solves t u h f)
    (hf : (Y ι).Intble s f (volume.restrict (Icc t u))) :
    EqOn h (b.run t u (h t) f) (Icc t u) := /-impl-/ by
  exact hb.fixed_unique fun _ hr => hb.eqn.duhamel hh hsol (hf.add (hb.feed_int _)) hb.left hr

theorem op_run : ∃ C, ∀ r ∈ Icc t u,
    (Y ι).Op s (Y ι) s (fun x => b.run t u x 0 r) C := /-impl-/ by
  obtain ⟨_, hc⟩ := hb.eventually_bounds.exists
  exact ⟨_, fun _ hr => hc.op_run hr⟩

variable (hx : (Y ι).Has s x) (hf : (Y ι).Intble s f (volume.restrict (Icc t u)))
include hx hf

theorem cont_run : (Y ι).ContOn s (b.run t u x f) (Icc t u) := /-impl-/ by
  exact hb.cont hx hf

theorem solves_run : b.Solves t u (b.run t u x f) f := /-impl-/ by
  exact hb.solves hx hf

-- `hf` not needed for the initial value

set_option linter.unusedSectionVars false in -- internal
theorem run_initial : b.run t u x f t = x := /-impl-/ by
  exact (hb.fixed x f hb.left).trans (hb.eqn.run_initial hb.left hx _)

theorem run_add (hy : (Y ι).Has s y) (hg : (Y ι).Intble s g (volume.restrict (Icc t u)))
    (hr : r ∈ Icc t u) :
    b.run t u (x + y) (f + g) r = b.run t u x f r + b.run t u y g r := /-impl-/ by
  exact hb.add hx hf hy hg hr

theorem run_smul (z : ℂ) (hr : r ∈ Icc t u) :
    b.run t u (z • x) (z • f) r = z • b.run t u x f r := /-impl-/ by
  exact hb.smul hx hf z hr

theorem bar_run (hr : r ∈ Icc t u) :
    (Y ι).bar (b.run t u x f r) =
      b.run t u ((Y ι).bar x) (fun p => (Y ι).bar (f p)) r := /-impl-/ by
  exact hb.bar hx hf hr

end TorValid

end LinearBlock

-- proof doesn't require the separate `htu` hypothesis

set_option linter.unusedVariables false in -- internal
/-- Classical reading agreement in the periodic case (velocity
separate). Sensor support contained in the slab. -/
theorem LF.reading_eq {f : LF ι} {t u : ℝ}
    (htu : t ≤ u) (hs : Continuous f.sensor) (hc : HasCompactSupport f.sensor)
    (hsupp : tsupport f.sensor ⊆ cyl (interior (cube 3)) t u)
    {p v : X 4 → ι → ℝ}
    (hp : COn 1 p {x | x 0 ∈ Icc t u})
    (hv : ContinuousOn v {x | x 0 ∈ Icc t u})
    (hper : ∀ r ∈ Icc t u, Per (slice p r) ∧ Per (slice v r)) :
    f.reading t u (fun r => ofRealFields (slice p r) (slice v r)) = f.read p v := /-impl-/ by
  exact FIR.reading_eq hs hc hsupp hp hv (fun r hr => (hper r hr).1)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave
