module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Globe
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabDeskStory
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Keyed
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.MR.Field
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Assets
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Firewall
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Gallery
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.OpticsReserve
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Optics

/-!
# Locking the optical outputs

After the allocator lock. The optical lock is one more restriction of
parameter space; now we can recover the calibrated geometric data
at the actual metric. For this, ultimately, we can narrow the mark kit.
And we carry along a rank property for these outputs on the pre-lock arc.
See Ho2, Ho4, Xo.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open SmoothBranching.Ultra Cal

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
  marks : SiteMarks e site
  keyed : Keyed e site c
  job : c.job = c₀.job
  device : c.device = c₀.device
  keys : Set.EqOn c.knobs a.knobs ↑c₀.device.keys
  retained : EastMount e site c₀.device a.knobs
  transfer {du : Ground (EAlg.Ten ℝ)} (h : MR.Clean (1+c.job.loss) Set.univ du)
    (hp : Function.Periodic du s₀.P)
    (i : c₀.job.c.nodes) (j : c.job.c.nodes) (he : i.val = j.val) :
    (a.run s₀.toRun).dtune c₀.rack du i = (a.run s₀.toRun).dtune c.rack du j
  rank (b : Meter → ℝ) : ∃ v dk,
    (∀ k, k ∉ c.adjust → dk k = 0) ∧
      ∀ i ∈ board c.job ∅ c.device.rows,
        (a.run s₀.toRun).doutputs c (vel v).band.u (vel v).v (vel v).xi dk i = b i

class ShutterAPI [Requested] [Port.Control.Base] [Booth] [Album.Base]
    [Ray.Layout] [CutD] [FixM] [Next.East] [Door] : Prop where
  shoot {e : Env} (he : Requested.valid e) (hp : Fireproof e) :
    ∃ t : Tilt e, t.Good 2 3 ∧
      ∀ p : Hy (Cue e), Ev (‖p‖ < 2) →
        ∀ {W : Set (V 4)}, Reserve e W →
          ∃ (site : Hy Site) (c ci : Hy Bichar.Corr),
            Ev (∃ k, Portrait e (Port.Control.Base.show0 e) (Booth.cmd e)
              ((Door.arc e).fn (t.fn p)) ((Door.arc e).vel (t.fn p)) site k) ∧
            HeaderLimit e.farm (cap false) site.shell c ci (Port.Control.Base.show0 e).site.shell ∧
            Reserves site.shell W

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Optics
