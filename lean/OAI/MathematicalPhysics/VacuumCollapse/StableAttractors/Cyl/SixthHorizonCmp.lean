module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonDynamics
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet

/-!
# Weak comparison with a frozen cylinder (V B3.6)

We express corrected ray comparison on every bounded window centered at
`t` by testing sequences along the fixed ultrafilter (`Ev`, `Cv`).
Rather than taking a globally controlled inverse direction correction, we
test first variations directly: if the *corrected* starting variations
converge, so must the corrected ending variations. When using `WeakCmp` with sufficient regularity,
the correction
is close to the identity in both value and vertical differential, hence its
fiber map on direction spheres is a diffeomorphism on each such window.

The test set `D` allows this derivative comparison to be imposed only near
horizon directions. It suffices for `D` to contain the exact frozen lifted
generators: we test whenever the **limit** segment is in `D`, so still
get comparison for actual segments close enough to the lift.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl

set_option autoImplicit false

open Ray

/-- Raw direction correction; momentum output is normalized to get the
new direction. Evaluated at unit inputs only. -/
abbrev Corr := (ℝ × Phase 3) → X 3

def Corr.id : Corr := fun p => p.2.2

def Corr.act (c : Corr) (p : ℝ × Phase 3) : Phase 3 :=
  (p.2.1, ang (c (p.1, dir p.2)))

/-- Regularity needed for corrections. No high-order uniform bounds. -/
def Corr.Regular (k : ℕ∞) (c : Corr) : Prop :=
  ∀ t : ℝ, ∀ z : Phase 3, freq z = 1 → z.1 ∈ ball 1 →
    CAt k c (t, z) ∧ c (t, z) ≠ 0

def Corr.Periodic (c : Corr) (L : ℝ) : Prop :=
  ∀ (t : ℝ) (z : Phase 3), c (t+L, z) = c (t, z)

/-- Convergence of metrics and of rays with frequency ratios. -/
structure RayCmp (g : ℋ GField) (center : ℋ ℝ) (g₀ : GField) : Prop where
  val {t : ℋ ℝ} {t₀ : ℝ} {x : ℋ (X 3)} {x₀ : X 3} :
    Cv (t-center) t₀ → Cv x x₀ → Ev (x ∈ ball 1) →
    Cv (g (X.cons t x)) (g₀ (X.cons t₀ x₀))
  ray {t u : ℋ ℝ} {t₀ u₀ : ℝ} {z : ℋ (Phase 3)} {z₀ : Phase 3} :
    Cv (t-center) t₀ → Cv (u-center) u₀ → Cv z z₀ →
    Ev (freq z = 1) → Ev (Segment g t u z (tube 1)) →
    Segment g₀ t₀ u₀ z₀ (tube 1) ∧
    Cv (dflow g t u z) (dflow g₀ t₀ u₀ z₀) ∧
    Cv (factor g t u z) (factor g₀ t₀ u₀ z₀)

/-- First variation of direction flow. -/
def dflowVar (g : GField) (t u : ℝ) (z : Phase 3)
    (δt δu : ℝ) (δz : Phase 3) : Phase 3 :=
  fderiv ℝ (fun p : ℝ × ℝ × Phase 3 => dflow g p.1 p.2.1 p.2.2)
    (t, u, z) (δt, δu, δz)

/-- Corrected comparison at a time center, with `D` specifying the limiting
segments near which we require first derivative comparison. -/
structure WeakCmp (g : ℋ GField) (c : ℋ Corr) (center : ℋ ℝ)
    (g₀ : GField) (D : Set (ℝ × Phase 3)) : Prop extends RayCmp g center g₀ where
  corr {t : ℋ ℝ} {t₀ : ℝ} {z : ℋ (Phase 3)} {z₀ : Phase 3} :
    Cv (t-center) t₀ → Cv z z₀ → Ev (freq z = 1) → Ev (z.1 ∈ ball 1) →
    Cv (Corr.act c (t, z)) z₀ ∧
    ∀ {v : ℋ (X 3)} {v₀}, Cv v v₀ →
      Cv (fderiv ℝ (Corr.act c) (t, z) (0, 0, v)) (fderiv ℝ dir z₀ (0, v₀))
  linear {t u : ℋ ℝ} {t₀ u₀ : ℝ} {z : ℋ (Phase 3)} {z₀ : Phase 3} :
    Cv (t-center) t₀ → Cv (u-center) u₀ → Cv z z₀ →
    Ev (freq z = 1) → Ev (Segment g t u z (tube 1)) →
    (∀ v ∈ Set.uIcc t₀ u₀, (v, dflow g₀ t₀ v z₀) ∈ D) →
    ∀ {δt δu : ℋ ℝ} {δt₀ δu₀ : ℝ} {δz : ℋ (Phase 3)} {δz₀ : Phase 3},
      Cv δt δt₀ → Cv δu δu₀ →
      Cv (fderiv ℝ (Corr.act c) (t, z) (δt, δz)) δz₀ →
      Cv (fderiv ℝ (Corr.act c) (u, dflow g t u z) (δu, dflowVar g t u z δt δu δz))
        (dflowVar g₀ t₀ u₀ z₀ δt₀ δu₀ δz₀)

/-- Freeze around every time. Actual higher regularity/persistence
hypotheses are separate. We allow choosing a nearby center rather than
requiring that the given time itself be used as center. -/
structure Freezes (k : ℕ) (s : Side) (g : ℋ GField) (c : ℋ Corr) : Prop where
  good : Ev (GoodSide 10 s g)
  regular : Ev (Corr.Regular 2 c)
  freeze (t : ℋ ℝ) : ∃ center : ℋ ℝ, (∃ t₀, Cv (t-center) t₀) ∧
    ∃ g₀ h₀, IsAttractor k s g₀ h₀ ∧ WeakCmp g c center g₀ (horSet s h₀)

/-- Strong comparison by convergence of jets. -/
def MetCmp (k : ℕ∞) (g : ℋ GField) (center : ℋ ℝ) (g₀ : GField) : Prop :=
  ∀ {t : ℋ ℝ} {t₀ : ℝ} {x : ℋ (X 3)} {x₀ : X 3},
    Cv (t-center) t₀ → Cv x x₀ → Ev (x ∈ ball 1) →
    CvJet k g (X.cons t x) g₀ (X.cons t₀ x₀)

/-- Convergence of horizon positions. -/
def HorCmp (k : ℕ∞) (h : ℋ Horizon) (center : ℋ ℝ) (h₀ : Horizon) : Prop :=
  ∀ {t : ℋ ℝ} {t₀ : ℝ} {θ : ℋ (X 3)} {θ₀ : X 3},
    Cv (t-center) t₀ → Cv θ θ₀ → θ₀ ≠ 0 →
    CvJet k h (X.cons t θ) h₀ (X.cons t₀ θ₀)

/-- Convergence of the horizon in corrected coordinates and its dynamics. -/
structure HorTrace (s : Side) (g : ℋ GField) (h : ℋ Horizon)
    (c : ℋ Corr) (center : ℋ ℝ) (g₀ : GField) (h₀ : Horizon) : Prop where
  pos : HorCmp 1 h center h₀
  lift {t : ℋ ℝ} {t₀ : ℝ} {θ : ℋ (X 3)} {θ₀ : X 3} :
    Cv (t-center) t₀ → Cv θ θ₀ → θ₀ ≠ 0 →
    CvJet 1
      (fun p => Corr.act c (p.1, horLift s h p.1 p.2)) (t, θ)
      (fun p => horLift s h₀ p.1 p.2) (t₀, θ₀)
  flow {t u : ℋ ℝ} {t₀ u₀ : ℝ} {θ : ℋ (X 3)} {θ₀ : X 3} :
    Cv (t-center) t₀ → Cv (u-center) u₀ → Cv θ θ₀ → θ₀ ≠ 0 →
    CvJet 1
      (fun p => horFlow s g h p.1 p.2.1 p.2.2) (t, u, θ)
      (fun p => horFlow s g₀ h₀ p.1 p.2.1 p.2.2) (t₀, u₀, θ₀)

/-- Unique attracting horizon, when available. -/
def theHorizon (s : Side) (g : GField) : Horizon :=
  Classical.epsilon (fun h => IsHorizon 10 s g Set.univ h ∧ Attracts s g h)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl
