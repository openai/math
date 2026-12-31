module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Rim.Processor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.Run
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.Camera

/-!
# Closing the gauge on the WKB construction

`SealAPI` takes over after saturation and the physical construction.
It includes nonlinear constraint and actuator errors, the linear-response
seam estimate with forcing on one side, and a readout estimate for pinning.
`ProjectionAPI` is an intermediate step, giving the modulated profiles
before applying wave or averaging arguments.

See `Rim.Processor` for the rebase construction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Rim

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open Optic Ultra Cyl Filter Stab.Laser Stab.Laser.GlobalK
open Render (grav gravLin rj1)
open House
open scoped Topology Matrix Real ContDiff Matrix.Norms.Elementwise

/-! ## Saturated recovery -/

def actual (s : Site) (G : Fabric) (u : Film) : Cmd :=
  gau s.T G + (s.mint.calib + u.β)

def reply (s : Site) (G h : Fabric) (v : Film) : Cmd :=
  lin s.T G h + v.β

/-- Data for closing on a saturated packet. -/
structure Last (w : Theater) (d : Hy Games.Gain) (G : Hy Fabric) (u : Hy Film) : Prop where
  proper : Proper w .run d
  weather : ∃ R : Bool → Hy (V 4 → ℝ),
    w.desk.WeightOK R ∧ Brick.Cuff w.box R ∧ w.desk.Gust G R
  smooth : Ev (IsCd ∞ G)
  rate (n : ℕ) : Optic.Rate w .run d n 0 (fun _ => u)
  image : Ev (Set.EqOn G (w.site.mint.metric (cam w.site u)) w.site.exterior)
  residual : CdNegl w.site.K (grav G + cut w.site.T G (actual w.site G u) + u.j)

class SealAPI : Prop where
  close {w : Theater} {d : Hy Games.Gain} {G : Hy Fabric} {u : Hy Film} :
    Last w d G u →
    CdNegl w.site.K (actual w.site G u) ∧ CdNegl w.site.K u.j ∧
      CdNegl w.site.K (grav G) ∧ w.desk.Dew G ∧ ∀ n, Muffled w n u
  free {w : Theater} {d : Hy Games.Gain} {G : Hy Fabric} {u : Hy Film}
      (j : Job) (v : Hy (Duo Film)) (i : Bool) (h : Hy Fabric)
      (M : Hy (V 4 → Mat 10 10)) :
    Last w d G u → j.Valid w d → ¬j.pin →
    (∀ n, Optic.Rate w (.reply j) d n u v) →
    CdPoly w.site.K h → Ev (IsCd ∞ h) →
    Ev (Set.EqOn h (w.site.mint.dMetric (cam w.site u) (dcam w.site u (v i))) w.site.exterior) →
    CdPoly w.site.K M →
    CdNegl w.site.K (gravLin G h + cut w.site.T G (reply w.site G h (v i)) + (v i).j -
      fun x => M x *ᵥ j.f i x) →
    CdPoly w.site.K (reply w.site G h (v i)) ∧
      Brick.RimNegl w.site.K j.side 0.13 (reply w.site G h (v i)) ∧
      CdNegl w.site.K ((v i).j - w.box.act (reply w.site G h (v i)))

  peek {w : Theater} {d : Hy Games.Gain} {G : Hy Fabric} {u : Hy Film}
      (j : Job) (v : Hy (Duo Film)) (i : Bool) (h : Hy Fabric) :
    Last w d G u → j.Valid w d → j.pin →
    (∀ n, Optic.Rate w (.reply j) d n u v) →
    Ev (Set.EqOn h (dcam w.site u (v i)) w.site.exterior) →
    w.site.listen j.side j.band h - w.scale.a ^ 4 * (Replay.probe i * j.goal).re ≺[w.scale.poly] 1

/-! ## Profiles -/

structure Display {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (w : Theater) (u : Hy Film)
    (A : Hy (V 4 → ℝ)) (c m : Hy (V 4 → E)) (C : Hy (V 4 × ℝ → E)) : Prop where
  eval : Ev (∀ x ∈ w.site.exterior, c x = C (x, Optic.angle w.site u x))
  jet {x : Hy (V 4)} : Ev (x ∈ w.site.exterior) → ∀ θ : Hy ℝ,
    CJfast w.scale.sub (A x) C x θ
  per : Ev (∀ x ∈ w.site.exterior, Function.Periodic (fun θ => C (x, θ)) (2*π))
  quiet : Ev (∀ x ∈ w.site.exterior, x ∉ w.site.aperture →
    ∀ᶠ y in 𝓝 x, ∀ θ t, C (y, θ) = C (y, t))
  mean : Ev (∀ x ∈ w.site.exterior, circleMean (fun θ => C (x, θ)) = m x)
  slow {x : Hy (V 4)} : Ev (x ∈ w.site.exterior) → CJ w.scale.sub (A x) m x

structure Negative (w : Theater) (r : Ask) (u : Hy Film)
    (j : Hy Fabric) (c m : Hy Cmd) (C : Hy RollCmd) : Prop
    extends Display w u 1 c m C where
  tape : CdNegl w.site.K (j - w.box.act m)
  trace {x : Hy (V 4)} : Ev (x ∈ r.cue.brim) → ∀ θ : Hy ℝ, ‖C (x, θ)‖ ≺[w.scale.poly] 1
  trace_mean {x : Hy (V 4)} : Ev (x ∈ r.cue.brim) →
    ‖rj1 m x‖ ≺[w.scale.poly] 1

class ProjectionAPI : Prop where
  negative {w : Theater} {d : Hy Games.Gain} {G : Hy Fabric} {u : Hy Film} :
    Last w d G u →
    Negative w .run u u.j (actual w.site G u) (tone w.site u) (reel w.site w.site.K⁻¹ u)
  free {w : Theater} {d : Hy Games.Gain} {G : Hy Fabric} {u : Hy Film}
      (j : Job) (v : Hy (Duo Film)) (i : Bool) (h : Hy Fabric) :
    Last w d G u → j.Valid w d → ¬j.pin →
    (∀ n, Optic.Rate w (.reply j) d n u v) →
    Ev (Set.EqOn h (w.site.mint.dMetric (cam w.site u) (dcam w.site u (v i))) w.site.exterior) →
    (∀ x : Hy (V 4), Ev (x ∈ (Ask.reply j).cue.brim) → ∀ θ : Hy ℝ,
      ‖reel w.site w.site.K⁻¹ u (x, θ)‖ ≺[w.scale.poly] 1) →
    ∃ (m : Hy Cmd) (C : Hy RollCmd),
      Negative w (.reply j) u (v i).j (reply w.site G h (v i)) m C
  pin {w : Theater} {d : Hy Games.Gain} {G : Hy Fabric} {u : Hy Film}
      (j : Job) (v : Hy (Duo Film)) (i : Bool) (h : Hy Fabric) :
    Last w d G u → j.Valid w d → j.pin →
    (∀ n, Optic.Rate w (.reply j) d n u v) →
    Ev (Set.EqOn h (dcam w.site u (v i)) w.site.exterior) →
    ∃ C : Hy WaveFn, Display w u (w.site.weight j.z) h (v i).g C

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Rim
