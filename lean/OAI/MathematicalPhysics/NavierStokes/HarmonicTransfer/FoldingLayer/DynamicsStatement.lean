module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.PrimStatement
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayerExponents
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Slot
public import OAI.Analysis.AsymptoticField.Stress.Definition
public import OAI.Analysis.AsymptoticField.Signature.Sig.Schedule


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.Signature OAI.Analysis.AsymptoticField.Stress
open scoped OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.FoldingLayer
open Analysis.AsymptoticField Set Metric
open scoped Matrix.Norms.Elementwise

section
variable [Scale] [p : Params]

/-- Driving wave, normalized subtime (per step), backwards. -/
structure Gesture where
  f : 𝓡 → AsymptoticVector3 → AsymptoticVector3
  cmd : 𝓡 → AsymptoticVector3 → AsymptoticVector3

/-- Thick time interval for a normalized folding step. -/
abbrev times : Set 𝓡 := {t | ‖t‖ ≤ 1}
abbrev waveWidth := Real.exp (-0.1)
abbrev maxClock := Real.exp (-p.S 190)
abbrev minError := Real.exp (-p.S 191)

omit p in
lemma Dyn.times_open : IsOpen times := by
  simpa [closedBall, times] using IsUltrametricDist.isOpen_closedBall (0 : 𝓡) one_ne_zero

namespace Gesture

/-- Plays through a symmetry schedule. The second leg in each pair retraces
the first. No condition here on the command. -/
def Replays (w : Gesture) (s : Sig.Schedule) : Prop :=
  ∃ f : 𝓡 → AsymptoticVector3 → AsymptoticVector3, ∀ i ∈ s.idx, ∀ t ∈ Icc 0 1, ∀ x,
    w.f (s.t i + t * s.L⁻¹) ((s.g i).act x) = (s.g i).act (f t x) ∧
    (i ≠ s.n - 1 →
     w.f (s.t i + s.L⁻¹ + t * (s.w i * s.L⁻¹)) ((s.g i).act x) =
      (s.g i).act (f (1 - t) x))

/-- A wave which drives the posed placement on step i. The map and
velocity are given everywhere; jet, determinant and ODE are needed
only on labels. -/
structure Good (w : Gesture) (r : Route) (i : 𝓡) : Prop where
  joint : RegularOn (Function.uncurry w.f) (times ×ˢ univ)
  start (x) : w.f 0 (r.place i x) = r.place i x
  finish {x} (hx : 1 ≤ r.level i x) :
    w.f 1 (r.place i x) = r.place (i + 1) (r.fwd i x)
  inj {t} (ht : t ∈ times) : Function.Injective (w.f t)
  det {t} (ht : t ∈ times) (x) : (jacobianWithin univ (w.f t) (r.place i x)).det = 1
  jet {t} (ht : t ∈ times) (x) :
    JetBound (closedBall 0 waveWidth ×ˢ closedBall 0 1)
      (Function.uncurry w.f) (t, r.place i x) 1
  ode {t} (ht : t ∈ times) (x) :
    HasDerivAt (fun s => w.f s (r.place i x)) (w.cmd t (w.f t (r.place i x))) t
  reg {t} (ht : t ∈ times) : Regular (w.cmd t)
  symm : ∃ s : Sig.Schedule, s.symm ∧ ‖s.n‖ ≤ minError⁻¹ ∧ w.Replays s

/-- Vacuum sites clear of the posed layer. -/
def Far (w : Gesture) (r : Route) (i t : 𝓡) (y : AsymptoticVector3) : Prop :=
  ∀ x, 2 ≤ r.level i x → 1 ≤ ‖w.f t (r.place i x) - y‖

end Gesture

/-- Wave on every step. -/
structure Drive (r : Route) (w : 𝓡 → Gesture) (μ : 𝓡) : Prop where
  clock : ‖μ‖ ≤ maxClock
  expansion : ‖r.q r.N‖ = de 1
  ni : NearlyInternalOn (fun p => (w p.1).f p.2.1 p.2.2) (r.steps ×ˢ times ×ˢ univ)
  wave {i} (hi : i ∈ r.steps) : (w i).Good r i

/-- Solution over one folding step: physical fields and auxiliary tag. -/
structure Piece where
  raw : 𝓡 → Raw
  tag : 𝓡 → AsymptoticVector3 → 𝓡 × AsymptoticVector3

abbrev coarse := de 100
abbrev quiet := scalePowerNorm (-0.9)

namespace Piece

structure Good (q : Piece) (r : Route) (w : Gesture) (i μ τ : 𝓡) : Prop where
  picture : Raw.Picture times w.cmd (fun _ => μ) (fun _ => τ) coarse q.raw
  confined : Raw.Confined times q.raw
  jet {t} (ht : t ∈ times) (x) :
    JetBound (closedBall 0 coarse⁻¹) (Function.uncurry q.raw) (t, x) coarse

  tag_support {t} (ht : t ∈ times) : Function.support (q.tag t) ⊆ closedBall 0 1
  tag_reg : RegularOn (Function.uncurry q.tag) (times ×ˢ univ)
  tag_jet {t} (ht : t ∈ times) (x) :
    JetBound (closedBall 0 coarse⁻¹) (Function.uncurry q.tag) (t, x) 1
  advects {t} (ht : t ∈ times) (x) :
    dirDerivWithin univ (1, (q.raw t).vel (w.cmd t) μ x) (Function.uncurry q.tag) (t, x) = 0

  calm {t} (ht : t ∈ times) (x) : ‖(q.raw t).b x‖ ≤ 1
  calm_deriv {t} (ht : t ∈ times) {x} (hx : ‖(q.raw t).ω x‖ ≤ 1) :
    ‖jacobianWithin univ (q.raw t).b x‖ ≤ 1

  vacuum {t} (ht : t ∈ times) {x} (hx : w.Far r i t x) : q.raw t x = 0
  far {t} (ht : t ∈ times) {x} (hx : w.Far r i t x) :
    JetBound (closedBall 0 waveWidth ×ˢ closedBall 0 1)
      (fun p => (q.raw p.1).b p.2) (t, x) quiet

/-- Parameter dependence. We ask that the full raw fields vary analytically
at least at the coarse scale. Far velocities still vary on the unit disc. -/
structure Plot (q : 𝓡 → Piece) (r : Route) (w : Gesture) (i : 𝓡) : Prop where
  raw {t} (ht : t ∈ times) (x) {δ : 𝓡} (hδ : ‖δ‖ ≤ coarse⁻¹) :
    Disc fun z => (q (δ * z)).raw t x
  far {t} (ht : t ∈ times) {x} (hx : w.Far r i t x) :
    Disc fun z => ((q z).raw t).b x

end Piece

/-- Type of input data to the folding stage (one call to `run`
for each such datum). -/
structure Start where
  sample : Sample
  tension : 𝓡

/-- Physical dynamics with output label sample. -/
structure Story where
  piece : 𝓡 → Piece
  last : Sample

variable {r : Route}

structure Start.Valid (s : Start) (t : Tube r (ps 1)) (σ : ℝ) : Prop where
  profile : s.sample.Profile r 0 (t.b 0) (r.rate (ps 1) 0) 70 1 σ
  full : s.sample.Full
  mass_le : mass s.sample.alpha ≤ quiet
  tension_le : ‖s.tension‖ ≤ Slot.sigLoose

structure Start.Plot (s : 𝓡 → Start) : Prop where
  sample : Sample.Plot fun z => (s z).sample
  tension : Disc fun z => (s z).tension

/-- A solution through the stage. The incoming field is represented by
the input sample; tags encode initial positions on its support. At the
end we supply a terminal sample with quantitative increment control,
as needed by the restoration theorem. -/
structure Story.Good (v : Story) (t : Tube r (ps 1)) (σ : ℝ)
    (w : 𝓡 → Gesture) (μ : 𝓡) (s : Start) : Prop where
  piece {i} (hi : i ∈ r.steps) : (v.piece i).Good r (w i) i μ s.tension
  seam {i} (hi : i ∈ r.steps) (hj : i + 1 ∈ r.steps) :
    (v.piece i).raw 1 = (v.piece (i + 1)).raw 0
  seam_tag {i} (hi : i ∈ r.steps) (hj : i + 1 ∈ r.steps) :
    (v.piece i).tag 1 = (v.piece (i + 1)).tag 0
  ni : NearlyInternalOn (fun p => (v.piece p.1).raw p.2.1 p.2.2) (r.steps ×ˢ times ×ˢ univ)
  ni_tag : NearlyInternalOn (fun p => (v.piece p.1).tag p.2.1 p.2.2) (r.steps ×ˢ times ×ˢ univ)
  enter : s.sample.Represents r 0 ((v.piece 0).raw 0)
  enter_tag (x) : ((v.piece 0).tag 0 x).2 = ((v.piece 0).tag 0 x).1 • x
  marker {x} (hx : (v.piece 0).raw 0 x ≠ 0) : ((v.piece 0).tag 0 x).1 = 1
  last : t.Last σ v.last
  full : v.last.Full
  leave : v.last.Represents r r.N ((v.piece (r.N - 1)).raw 1)

structure Story.Plot (v : 𝓡 → Story) (r : Route) (w : 𝓡 → Gesture) : Prop where
  piece {i} (hi : i ∈ r.steps) : Piece.Plot (fun z => (v z).piece i) r (w i) i
  last : Sample.Plot fun z => (v z).last

structure Solves (t : Tube r (ps 1)) (σ : ℝ) (w : 𝓡 → Gesture) (μ : 𝓡)
    (run : Start → Story) : Prop where
  good {s} (hs : Start.Valid s t σ) : (run s).Good t σ w μ s
  plot {s} (hs : ∀ z, ‖z‖ < 1 → Start.Valid (s z) t σ) (hp : Start.Plot s) :
    Story.Plot (fun z => run (s z)) r w

end
end HarmonicTransfer.FoldingLayer

end

end OAI.MathematicalPhysics.NavierStokes
