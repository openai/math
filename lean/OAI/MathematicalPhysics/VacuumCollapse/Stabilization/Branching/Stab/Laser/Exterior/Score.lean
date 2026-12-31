module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Press
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board.Audio
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Wedge.StabPlayTailTangent
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior

open scoped Names

open_stabilization_methods

/-!
# Waves and sources in the exterior WKB expansion

Here we specify decay rates of the eikonal and wave sources in the scaled
core sector. These rates correspond both to inputs of the exterior
transport solver and to estimates over families used for differentiating
the nonlinear eikonal and wave equations.

In estimating the wave source, terms with two or more factors of oscillatory
amplitude already more than suffice; it is at degree one where we need
extra decay. We give criteria for the linear terms (and eikonal) at band
points. In a variation we express this directly on jets, using Eulerian
variations of the fields and moving over the sector.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open Filter Topology SmoothBranching.Ultra
open scoped ContDiff
open scoped Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

open Branching.EAlg SmoothBranching.EAlg SmoothBranching.Stab.Laser.Next Branching.WJ SmoothBranching.WJ
open Branching.Stab.Laser.GlobalK (PhaseFn WaveFn)

namespace Board

variable {θ : Turf}
variable {P R : Type} [NormedAddCommGroup R] [NormedSpace ℝ R]
variable [NormedAddCommGroup P] [NormedSpace ℝ P]
variable (B : Board θ)

/-! ## Screens for `Sound` and its variants -/

def score (z : Hy ℂ) (d : ℝ) : Screen (Sp → R) :=
  (.and (.window (.flat B.flat (B.fee z))) (.window (B.lens z d)))

def rayScore (z : Hy ℂ) (w d : ℝ) : Screen (Sp → R) :=
  (.and (.window (.flat (B.flat ∩ B.rays w) (B.fee z)))
    (.window ((fun x => ⟨B.cam x, 0, B.feeBand z d x⟩) ''
      (B.S.band ∩ B.X ⁻¹' B.rays w))))

def scoreA (z : Hy ℂ) (d : ℝ) : Screen (Pad → R) :=
  (.and (.window (.flat (padded B.flat) (B.fee z ∘ Prod.fst)))
    (.window ((fun y => ⟨B.camA y.1, (0, y.2), B.feeBand z d y.1⟩) '' padded B.S.band)))

theorem score_valid (z : Hy ℂ) (d : ℝ) :
    (B.score z d (R := R)).Valid :=
  .and .window .window

theorem rayScore_valid (z : Hy ℂ) (w d : ℝ) :
    (B.rayScore z w d (R := R)).Valid :=
  .and .window .window

theorem scoreA_valid (z : Hy ℂ) (d : ℝ) :
    (B.scoreA z d (R := R)).Valid :=
  .and .window .window

section
variable {B} {z : Hy ℂ} {w d : ℝ} {U : Set P} {β : Budget} {A : Hy ℝ}

theorem score_test {f : Hy (Sp → R)} :
    (B.score z d).test β A f ↔
      (∀ x : Hy Sp, Ev (x ∈ B.flat) → AllJetAt β (A * B.fee z x) f x) ∧
      (∀ x : Hy Sp, Ev (x ∈ B.S.band) →
        AllJetAt β (A * B.feeBand z d x) (f ∘ B.cam x) 0) :=
  and_congr tests_flat tests_image

theorem score_family {f : Hy (P → Sp → R)} :
    (B.score z d).family β A U f ↔ B.Sound β A z U d f :=
  (and_congr family_flat family_image).trans
    ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.flat, h.band⟩⟩

theorem rayScore_test {f : Hy (Sp → R)} :
    (B.rayScore z w d).test β A f ↔
      (∀ x : Hy Sp, Ev (x ∈ B.flat ∩ B.rays w) → AllJetAt β (A * B.fee z x) f x) ∧
      (∀ x : Hy Sp, Ev (x ∈ B.S.band) → Ev (B.X x ∈ B.rays w) →
        AllJetAt β (A * B.feeBand z d x) (f ∘ B.cam x) 0) := by
  refine and_congr tests_flat (tests_image.trans ⟨?_, ?_⟩)
  · exact fun h x hx kx => h x (hx.and kx)
  · exact fun h x hx => h x (hx.mono fun m => m.1) (hx.mono fun m => m.2)

theorem rayScore_family {f : Hy (P → Sp → R)} :
    (B.rayScore z w d).family β A U f ↔ B.RaySound β A z U w d f := by
  refine (and_congr family_flat family_image).trans ⟨?_, ?_⟩
  · exact fun h => ⟨h.1, fun p hp x hx kx => h.2 p hp x (hx.and kx)⟩
  · exact fun h => ⟨h.flat, fun p hp x hx =>
      h.band p hp x (hx.mono fun m => m.1) (hx.mono fun m => m.2)⟩

theorem scoreA_test {f : Hy (Pad → R)} :
    (B.scoreA z d).test β A f ↔
      (∀ x : Hy Sp, Ev (x ∈ B.flat) → ∀ t : Hy ℝ, AllJetAt β (A * B.fee z x) f (x, t)) ∧
      (∀ x : Hy Sp, Ev (x ∈ B.S.band) → ∀ t : Hy ℝ,
        AllJetAt β (A * B.feeBand z d x) (f ∘ B.camA x) (0, t)) := by
  refine (and_congr tests_flat tests_image).trans ⟨?_, ?_⟩
  · exact fun h => ⟨fun x hx t => h.1 (x, t) hx, fun x hx t => h.2 (x, t) hx⟩
  · exact fun h => ⟨fun y hy => h.1 y.1 hy y.2, fun y hy => h.2 y.1 hy y.2⟩

theorem scoreA_family {f : Hy (P → Pad → R)} :
    (B.scoreA z d).family β A U f ↔ B.SoundA β A z U d f := by
  refine (and_congr family_flat family_image).trans ⟨?_, ?_⟩
  · exact fun h => ⟨fun p hp x hx t => h.1 p hp (x, t) hx, fun p hp x hx t => h.2 p hp (x, t) hx⟩
  · exact fun h => ⟨fun p hp y hy => h.flat p hp y.1 hy y.2,
      fun p hp y hy => h.band p hp y.1 hy y.2⟩

end

/-! ## Phase and wave sources -/

def phaseShine (_ : Board θ) := 0.2 * θ.α - 1

def waveShine := B.S.r.m + B.phaseShine

def phaseScreen (z : Hy ℂ) : Screen (Duo PhaseFn) :=
  ((B.rayScore z 12 B.phaseShine).tup Bool).and
    (.require (Repeats z (tx B.P 0) (B.rays 12)))

def waveScreen (z : Hy ℂ) : Screen (Duo WaveFn) :=
  ((B.scoreA z B.waveShine).tup Bool).and
    (.require (Repeats z (tx B.P 0, 0) (padded B.E)))

theorem phaseScreen_valid (z : Hy ℂ) : (B.phaseScreen z).Valid :=
  .and (B.rayScore_valid ..).tup (.require (.of_forall (Repeats.stable ..)))

theorem waveScreen_valid (z : Hy ℂ) : (B.waveScreen z).Valid :=
  .and (B.scoreA_valid ..).tup (.require (.of_forall (Repeats.stable ..)))

def PhaseSource (z : Hy ℂ) (s : Hy (Duo PhaseFn)) : Prop :=
  (B.phaseScreen z).Ok B.ω.sub 1 s

def BeamLit (w : ℝ) (f : WaveFn) : Prop :=
  ∀ x ∈ B.E, x ∉ B.rays w → ∀ t, f (x, t) = 0

structure WaveSource (z : Hy ℂ) (n : ℕ) (s : Hy (Duo WaveFn)) : Prop where
  ok : (B.waveScreen z).Ok B.ω.sub 1 s
  musical : ∃ m : ℕ, Ev (∀ i, ∀ x ∈ B.E, Musical m n (fun t => s i (x, t)))
  support {w : ℝ} : 0 < w → Ev (∀ i, B.BeamLit w (s i))

def drift (φ : Scalar) (g : TenField) (fr : ℝ → Frame.Slot θ.a) : Scalar :=
  B.key.h φ g - B.key.D φ (fun x => fderiv ℝ φ x (B.move fr x))

end Board

/-! ## Waves on a slow background -/

def echoLC (m : EnvFn) (r : Rep) (x : Sp) : LC SymIx ℝ :=
  Reduced.form.lin (m x, j2 r.g x)

def echo1 (m : EnvFn) (r : Rep) (y : Pad) :=
  (echoLC m r y.1).resid (jFast r.amp y).1

def echoT (m : EnvFn) (r : Rep) (y : Pad) :=
  (echoLC m r y.1).transport (jCov r.φ y.1) (jFast r.amp y).2.1

variable {θ : Turf}
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

namespace Board

variable (B : Board θ)

structure Spark (U : Set P) (l : Hy (P → Lilt θ))
    (w : Hy (P → Wave)) : Prop where
  flash : Ev (∀ p ∈ U, B.Flash (l p) (w p))
  echo : Ev (∀ p ∈ U, B.WaveEcho (l p) 1 (fun _ => w p))
  shine : Ev (∀ p ∈ U, B.Shine 2 (l p) (w p))
  phase : B.Sound .base 1 1 U 0 (fun p => (w p).φ ∘ (l p).Y)
  amp : B.SoundA .base 1 1 U B.baseDrop (fun p => (w p).amp ∘ (l p).YA)

structure SparkPair (z : Hy ℂ) (U : Set P) (l : Hy (P → Lilt θ))
    (dl : Hy (P → Duo (Lilt θ))) (w : Hy (P → Wave)) (dw : Hy (P → Duo Wave)) : Prop where
  flash : Ev (∀ p ∈ U, ∀ i, B.Flash (l p) (dw p i))
  echo : Ev (∀ p ∈ U, B.WaveEcho (l p) z (dw p))
  shine : Ev (∀ p ∈ U, ∀ i, B.Shine 2 (l p) (dw p i))
  phase (i) : B.Sound .base 1 z U 0 (fun p => (l p).follow (dl p i) (w p).φ (dw p i).φ)
  amp (i) : B.SoundA .base 1 z U B.baseDrop
    (fun p => (l p).followA (dl p i) (w p).amp (dw p i).amp)

end Board

/-! ## Gains on the band

Introduce a scalar to take variations. The fields vary affinely,
as does the motion of the chart (which we follow).
-/

section

variable (r dr : P → Scroll θ)

def beamLine (s : ℝ) (p : P) : Rep := (r p).rep + s • (dr p).rep

def trackLine (cam : Endo) (s : ℝ) (p : P) (x : Sp) :=
  (r p).l.Y (cam x) + s • (dr p).l.ξ (cam x)

def trackLineA (cam : Endo) (s : ℝ) (p : P) : Pad → Pad :=
  Prod.map (trackLine r dr cam s p) id

end

namespace Board

variable (B : Board θ)

open SmoothBranching.Wedge (TJetAt)

/-- The needed gain at a band point. In the sector the setting field
is frozen at `B.τ.tip.env`. -/
structure Streak (z : Hy ℂ) (r dr : Hy (P → Scroll θ)) (p : Hy P) (x : Hy Sp) : Prop where
  phase : TJetAt .base (B.fee z x) (B.S.ρ (sp x) ^ B.phaseShine)
    (fun s (u : P × Sp) =>
      eik (beamLine r dr s u.1) (trackLine r dr (B.cam x) s u.1 u.2)) (p, 0)
  slow (t : Hy ℝ) : TJetAt .base (B.fee z x) (B.S.ρ (sp x) ^ B.waveShine)
    (fun s (u : P × Pad) =>
      echo1 B.τ.tip.env (beamLine r dr s u.1) (trackLineA r dr (B.cam x) s u.1 u.2)) (p, 0, t)
  fast (t : Hy ℝ) : TJetAt .base (B.fee z x) (B.S.ρ (sp x) ^ B.waveShine)
    (fun s (u : P × Pad) =>
      echoT B.τ.tip.env (beamLine r dr s u.1) (trackLineA r dr (B.cam x) s u.1 u.2)) (p, 0, t)

def Comet (z : Hy ℂ) (U : Set P) (r dr : Hy (P → Scroll θ)) : Prop :=
  ∀ p : Hy P, Ev (p ∈ U) → ∀ x : Hy Sp, Ev (x ∈ B.S.band) → Ev (B.X x ∈ B.rays 12) →
    ‖sp x‖ ≺ 1 → B.Streak z r dr p x

end Board

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior
