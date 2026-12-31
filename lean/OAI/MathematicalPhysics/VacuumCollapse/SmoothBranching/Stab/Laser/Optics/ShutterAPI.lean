module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Globe
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabDeskStory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Keyed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.MR.Field
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteAssets
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RenderWitness

/-!
# Locking the optical outputs

After the allocator lock. The optical lock is one more restriction of
parameter space; now we can recover the calibrated geometric data
at the actual metric. For this, ultimately, we can narrow the mark kit.
And we carry along a rank property for these outputs on the pre-lock arc.
See Ho2, Ho4, Xo.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Optics

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra Cal

variable [SiteCore] [SiteData] [Keys]

/-- Geometry and optical rank at the tuned output. Besides the rank
for the final lock (output: pin and mark rows), here is the identification
of **detuning** derivatives for the tightened kit, so we can also
access earlier rank data. -/
structure Portrait (e : Env) (s₀ : Show e.θ) (c₀ : Cmd)
    (a : Album e.θ) (vel : Cue e → Album e.θ) (site : Site) (c : Cmd) : Prop where
  p : site.p = s₀.site.p
  g : site.g = Ha.plant s₀.site.g s₀.u s₀.v a.band.u a.v
  story : Story e true ⟨a.run s₀.toRun, site⟩
  hem : Hem e true ⟨a.run s₀.toRun, site⟩
  witness : Render.Witness (Cyl.cut 0.196) site.g
  marks : SiteMarks e site
  keyed : Keyed e site c
  job : c.job = c₀.job
  transfer {du : Ground (EAlg.Ten ℝ)} (h : MR.Clean (1+c.job.loss) Set.univ du)
    (hp : Function.Periodic du s₀.P)
    (i : c₀.job.c.nodes) (j : c.job.c.nodes) (he : i.val = j.val) :
    (a.run s₀.toRun).dtune c₀.rack du i = (a.run s₀.toRun).dtune c.rack du j
  rank (b : Meter → ℝ) : ∃ v dk,
    (∀ k, k ∉ c.job.knobs → dk k = 0) ∧
      ∀ i ∈ board c.job ∅,
        (a.run s₀.toRun).doutputs c (vel v).band.u (vel v).v (vel v).xi dk i = b i

class ShutterAPI [Requested] [Port.Control.Base] [Booth] [Album.Base]
    [CutD] [FixM] [Next.East] [Door] : Prop where
  shoot {e : Env} (he : Requested.valid e) :
    ∃ t : Tilt e, t.Good 2 3 ∧
      ∀ p : Hy (Cue e), Ev (‖p‖ < 2) →
        Ev (∃ site c, Portrait e (Port.Control.Base.show0 e) (Booth.cmd e)
          ((Door.arc e).fn (t.fn p)) ((Door.arc e).vel (t.fn p)) site c)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Optics
