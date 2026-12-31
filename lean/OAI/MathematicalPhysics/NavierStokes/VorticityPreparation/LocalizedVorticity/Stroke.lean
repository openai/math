module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Block
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Passive.Statement
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Lens.Frame
import OAI.Analysis.AsymptoticField.Growth

/-!
# Activation of strokes

Interface combining passive theory, winding geometry, and the pressure bounds.
A stroke is a single piece in moving coordinates. It compiles to a reliable block.
Besides crude control of passive gain (needed for continuation), we bound
perturbations of the drift in labels; notably this includes sharp control during
heating even on *rough inputs*, by assuming a weaker initial heating excursion.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.IncompressibleFlow.VolumePreserving OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set Metric
open scoped ContDiff

namespace VorticityPreparation.LocalizedVorticity
open scoped FastVector

section
open Analysis.AsymptoticField Filter

variable [Scale] [Passive.Theory] {p : RepresentativeSequence Cell}

theorem StrokeScale.passive_of (h : StrokeScale p) {G : RepresentativeSequence ℝ} (hg : Grows G)
    {a : ℝ} (ha : a < 0) (m : ℕ) :
    Ev i, Passive.Law (G i ^ a) ((p i).V ^ m) := by
  refine Passive.Theory.eventual _ _ ?_ (hg.shrinks ha) ?_
  · exact (hg.tendsto.eventually (eventually_gt_atTop 0)).mono fun i hi =>
      Real.rpow_pos_of_pos hi _
  · obtain ⟨_, hv⟩ := h.poly
    exact (hv.pow_scalePower m).polyGrowth

theorem StrokeScale.passive (h : StrokeScale p) {a : ℝ} (ha : a < 0) (m : ℕ) :
    Ev i, Passive.Law ((p i).E ^ a) ((p i).V ^ m) :=
  h.passive_of h.large ha m

end

structure Stroke where
  a : ℝ
  b : ℝ
  F : Motion

namespace Stroke
open LocalizedVorticity.Passive
open Lens (Frame Kind)

variable (S : Stroke)

def score : MotionSchedule := ⟨S.a, S.b, S.F.velocity⟩

/-- Geometry through an interval. Useful also for the dark variant,
where neither endpoint of a piece need have identity labels. -/
structure Framed (p : Cell) (k : Kind) (P : ℝ) (A : Set R3) : Prop where
  length : S.b - S.a ∈ Icc 0 1
  per : S.F.Per p.L
  cost : P ∈ Icc 1 (p.E ^ strokeTiny)
  frame : ∀ t ∈ Icc S.a S.b, Frame p k P A S.F t

structure OKCore (p : Cell) (k : Kind) (P : ℝ) (A : Set R3) (R : ℝ) : Prop
    extends S.F.IsMove S.a S.b where
  duration : S.b - S.a ∈ Icc (p.V ^ (-5 : ℝ)) 1
  cost : P ∈ Icc 1 (p.E ^ strokeTiny)
  frame : ∀ t, Frame p k P A S.F t
  guard : ∀ t ∈ Icc S.a S.b, ∀ x ∈ A, ‖S.F t x‖ ≤ R
  /-- Either weak compression or substantial covariance already acquired in
  *all* directions. -/
  preheat : k = .heat → ∀ t ∈ Icc S.a S.b,
    Frame p .weak P A S.F t ∨
      p.V ^ (-5 : ℝ) ≤ t - S.a ∧
      ∀ x ∈ A, ∀ y : R3, (p.h * p.E ^ (-5.5 : ℝ)) ^ 2 * ‖y‖ ^ 2 ≤
        inner ℝ y (covariance p.V S.F S.a t x y)

lemma OKCore.per {S : Stroke} {p k P A R} (h : S.OKCore p k P A R) : S.F.Per p.L :=
  fun t => (h.frame t).domain

/-- An endpoint displacement hypothesis for a particular seat. -/
def Holds (p : Cell) (z : R3) : Prop :=
  ∀ x ∈ closedBall z p.tailRad, dist (S.F S.b x) x ≤ p.h * p.E ^ (0.000001 : ℝ)

structure OK (p : Cell) (k : Kind) (P : ℝ) (A : Set R3) (R : ℝ) : Prop
    extends S.OKCore p k P A R where
  disp : ∀ x ∈ A, dist (S.F S.b x) x ≤ p.h * p.E ^ (0.000001 : ℝ)

def q0 (p : Cell) : ℝ := p.E ^ (-0.001 : ℝ)

/-- Bounds used to reach passive conclusions.
The global speed on the noise scale has a coarse bound (cf. `Setup.drift`).
We strengthen it further in a heat stroke; for shear and quadratic strokes we
record local estimates. -/
structure Sharp (p : Cell) (k : Kind) (A : Set R3) (v : ℝ → VF) (c : ℝ → ℂ) : Prop where
  viscosity : ∀ t, ‖c t - 1‖ ≤ p.δ
  setup : Setup p.L p.V S.F v c S.a S.b (q0 p) (p.V ^ 20)
  heat : k = .heat →
    DriftBound p.V S.F v S.a S.b (p.E ^ (-3.4 : ℝ))
  shear : k = .shear → ∀ t ∈ Ioo S.a S.b, ∀ x ∈ A,
    jetNorm 1 1 p.h (drift S.F v t) x ≤ p.h * p.E ^ (-3.03 : ℝ) * transient (t - S.a)
  quad : k = .quad → ∀ t ∈ Ioo S.a S.b, ∀ x ∈ A,
    jetNorm 1 1 p.h (drift S.F v t) x ≤ p.h * p.E ^ (-2.5 : ℝ) * transient (t - S.a)

def block (p : Cell) (k : Kind) (A : Set R3) : Block where
  score := S.score
  Reach f g := WellField p.L g ∧ ∃ v c w,
    S.Sharp p k A v c ∧
    Evolves p.L p.V S.F v c S.a S.b w ∧
    w S.a = f ∧ w S.b = pullVec (S.F S.b) g

/-- Noise estimates directly from geometry. -/
structure Noise (p : Cell) (k : Kind) (A : Set R3) : Prop where
  coarse : ∀ t ∈ Icc S.a S.b, ∀ x,
    ‖noise p.V S.F t x‖ ≤ p.V ^ (-0.3 : ℝ)
  active : ∀ t ∈ Icc S.a S.b, ∀ x ∈ A,
    ‖noise p.V S.F t x‖ ≤ p.h * p.E ^ (0.0000001 : ℝ)
  shear : k = .shear → ∀ t ∈ Icc S.a S.b, ∀ x ∈ A,
    jetNorm 2 1 p.h (noise p.V S.F t) x ≤ p.h * p.E ^ (-1.49999 : ℝ)
  heat_flat : k = .heat → ∀ t ∈ Icc S.a S.b, ∀ x,
    ‖fderiv ℝ (noise p.V S.F t) x‖ ≤ p.E ^ (-20 : ℝ)
  frozen : k = .heat → ∀ x r, closedBall x r ⊆ A → 0 ≤ r →
    r ≤ p.h * p.E ^ (30 : ℝ) →
    Frozen p.V S.F (Icc S.a S.b) x r (p.E ^ (-20 : ℝ))

section
variable {ι : Type} [Fintype ι]

/-- Predicted drift from chosen label fields, at a given time. -/
def prediction (p : Cell) (w : Wire ι) (t : ℝ) (g : ι → VF) : VF :=
  pullVec (S.F t) (biotSavart p.L (pullVec (S.F.symm t) (∑ i, w.c i • g i)))

/-- Extra guarantees for the actual velocity in a quadratic stroke; unlike
a reachability relation this tells us that predicting the drift from packet
templates is accurate for the velocity used in *all* of the probes. -/
structure Actual (p : Cell) (A : Set R3) (e : Env) (z : ι → R3) (w : Wire ι) : Prop where
  sharp : S.Sharp p .quad A
    (wind p.toRoom S.score e w.total) (viscosityRatio p.V e.ν)
  residual (t) (ht : t ∈ Ioo S.a S.b) (g : ι → VF)
    (hw : ∀ i, WellField p.L (g i)) (hs : ∀ i, p.Supported (z i) (g i))
    (hd : ∀ i x, ‖fderiv ℝ (g i) x‖ ≤ p.V ^ (1000 : ℝ))
    (close : ∀ i x, (‖w.c i‖ / p.unit) *
      ‖pullVec (S.F t) (tested p.toRoom S.score e w i t) x - g i x‖ ≤ p.E ^ (-1.8 : ℝ)) :
    ∀ x ∈ A, jetNorm 1 1 p.h
      (drift S.F (wind p.toRoom S.score e w.total) t - S.prediction p w t g) x ≤
        p.h * p.E ^ (-4.01 : ℝ) * transient (t - S.a)

end

/-- An instantaneous estimate for use in evaluating the quadratic interaction.
`B` is the physical impulse. -/
def LerayEstimate (p : Cell) : Prop :=
  ∀ {A P} {F : Motion} {t : ℝ} (q : Lens.Depth),
    P ∈ Icc 1 (p.E ^ strokeTiny) →
    q.View p .quad P A F t (Lens.sidePer p.L) →
    ∀ {B : VF}, ContDiff ℝ ∞ B →
      (∀ x, B (F t x) ≠ 0 → ∃ k, x + perShift p.L k ∈ A) →
      ∀ {M : ℝ},
        JetBoundOn 2 1 (p.h * p.E ^ (-0.3 : ℝ)) (B ∘ F t) univ M →
        ∀ x ∈ A,
          jetNorm 1 1 p.h (pullVec (F t) (biotSavart p.L (curl B))) x ≤
            p.E ^ (0.5 : ℝ) * M / q.d

/-! ## Interface -/

structure Law (p : Cell) : Prop where
  reliable {S : Stroke} {k P A R} (h : S.OK p k P A R) :
    ∀ {Q}, 1 ≤ Q → (∀ x, ‖fderiv ℝ (S.F S.b) x‖ ≤ Q) →
    Block.Reliable p A R (2 * Q) (S.block p k A)
  noise {S : Stroke} {k P A R} : S.OK p k P A R → S.Noise p k A
  actual {S : Stroke} {P A R} (h : S.OK p .quad P A R)
      {ι : Type} [Fintype ι] {e z} {w : Wire ι} :
    Env.Allowed p S.score.I e → p.Ready A z w →
    Block.Success p R (S.block p .quad A) e w →
    S.Actual p A e z w
  leray : LerayEstimate p

open Analysis.AsymptoticField

class Theory : Prop where
  eventual [Scale] (p : RepresentativeSequence Cell) : StrokeScale p → Ev i, Stroke.Law (p i)

end Stroke

/-!
## Activation at very small strength

For moving and donating **dark** material there is a much cheaper
activation criterion: only passive gain, robust to very small changes
in velocity. And for pieces in a moving frame we have access to the
passive estimates at all times, without any identity-endpoint or seat
displacement condition. This can in particular be used separately on
the two halves of a slide whose labels change at the junction.
-/

namespace Dark
open LocalizedVorticity.Passive (viscosityRatio)

variable {ι : Type} [Fintype ι]

structure StillAir (p : Cell) (S : MotionSchedule) (e : Env) (v : ℝ → VF) (I : Set ℝ) : Prop where
  reg : CxRPer ∞ p.L v I
  sol : ∀ t ∈ I, coordDivergence (v t) = 0
  value : ∀ t ∈ I, SupLe (v t - S.drift e t) (p.V ^ (-100 : ℝ))
  deriv : ∀ s ∈ I, ∀ t ∈ I, s < t → ∀ x,
    ‖fderiv ℝ (v t - S.drift e t) x‖ ≤ p.V ^ (-100 : ℝ) * Passive.transient (t - s)

def Robust (p : Cell) (S : MotionSchedule) (e : Env) : Prop :=
  ∀ t ∈ S.I, ∀ v, StillAir p S e v (Icc S.a t) →
    Gain p.L e.ν v S.a t (p.V ^ (100 : ℝ))

/-- Only the assembled input has to be very small. -/
structure Ready (p : Cell) (w : Wire ι) : Prop where
  well (i) : WellField p.L (w.f i)
  bound (i) : SupLe (w.f i) (p.V ^ (10 : ℝ))
  total : SupLe w.total (p.V ^ (-500 : ℝ))

structure Success (p : Cell) (S : MotionSchedule) (e : Env) (w : Wire ι) : Prop where
  session : ArrayRun p.toRoom S e w (p.V ^ (1000 : ℝ))
  still : StillAir p S e (wind p.toRoom S e w.total) S.I
  gain : Gain p.L e.ν (wind p.toRoom S e w.total) S.a S.b (p.V ^ (1000 : ℝ))
  small : ∀ t ∈ S.I, SupLe (run p.toRoom S e w.total t) (p.V ^ (-300 : ℝ))
  thru : ∀ t ∈ S.I, p.Thru (run p.toRoom S e w.total t)

/-- Some shears don't have a full active-region frame; instead we use an
explicit small-noise geometry hypothesis. -/
def Patch (S : Stroke) (p : Cell) (A : Set R3) : Prop :=
  ∀ t ∈ S.score.I, ∀ x ∈ A, jetNorm 2 1 p.h (S.F.B t) x ≤
    p.h ^ (-0.5 : ℝ) * p.E ^ (0.0000001 : ℝ)

structure Law (p : Cell) : Prop where
  activate {ι : Type} [Fintype ι] {S : MotionSchedule} {e : Env} {w : Wire ι} :
    Block.Steady p S → S.b - S.a ∈ Icc (p.V ^ (-5 : ℝ)) 1 →
    e.Allowed p S.I → Robust p S e → Ready p w → Success p S e w
  steady {S : Stroke} {k P A} : S.Framed p k P A →
    S.F.velocity S.a = 0 → S.F.velocity S.b = 0 → Block.Steady p S.score
  noise {S : Stroke} {k P A} : S.Framed p k P A → S.Noise p k A
  sharp {S : Stroke} {k P A e v} :
    S.Framed p k P A → Env.Allowed p S.score.I e → StillAir p S.score e v S.score.I →
    S.Sharp p k A v (viscosityRatio p.V e.ν)
  patch_noise {S : Stroke} {P A U} :
    S.Framed p .shear P U → Patch S p A → S.Noise p .shear A
  patch_sharp {S : Stroke} {P A U e v} :
    S.Framed p .shear P U → Patch S p A →
    Env.Allowed p S.score.I e → StillAir p S.score e v S.score.I →
    S.Sharp p .shear A v (viscosityRatio p.V e.ν)
  gain {S : Stroke} {k P A e v} :
    S.Framed p k P A → Env.Allowed p S.score.I e → StillAir p S.score e v S.score.I →
    Gain p.L e.ν v S.a S.b (p.V ^ 3)

open Analysis.AsymptoticField

class Theory : Prop where
  eventual [Scale] (p : RepresentativeSequence Cell) : StrokeScale p → Ev i, Law (p i)

end Dark
end VorticityPreparation.LocalizedVorticity

end

end OAI.MathematicalPhysics.NavierStokes
