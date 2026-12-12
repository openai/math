module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.PeriodCalibration.PuncturedLines

/-!
Elementary step theorem requirement for transport.
Universally bounded cost c covers Pool.tax, leg depth and pole rate.
-/

@[expose] public noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Transport.LocalStep

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds Grid VolumeComparison
open Adapter PeriodCalibration
open Filter Real Equiv
open scoped _root_.Topology Matrix.Norms.L2Operator Alphabet UpperHalfPlane

abbrev Tape (L : TensorBand) := ∀ l i d, Matrix (L.strip l i d) (L.strip l i d) PuiseuxField

def read {L : TensorBand} (σ : qbar →+* ℂ) (x : Place) (r : Tape L) : MatrixFamily L :=
  fun l i d => Puiseux.evalM σ x (r l i d)

variable {E : IntermediateField ℚ ℂ} {P : Plane E} {G : Type} [Group G] {F : MarkedSystems.Torsor P.A G}
  {L : TensorBand}

abbrev Frame (F : MarkedSystems.Torsor P.A G) := F →+* ℂ

def Anchor (P : Plane E) : Prop := ∀ σ : E →+* ℂ, ∀ s, P.value σ s 1 ≠ 0

def Quick (u v : MatrixFamily L) : Prop :=
  ∃ A : ℝ, ∀ l i d, ‖u l i d - v l i d‖ ≤ A * exp (-(d:ℝ))

def Clears (m : ℕ) (a : ℂ) (f : ℂ → MatrixFamily L) (l : ℕ → ℕ) (i d : ℕ) : Prop :=
  Tendsto (fun z => dist z a ^ m * ‖f z l i d‖) (𝓝[≠] a) (𝓝 0)

/-- Line over s, uniformized, with torsor marking. -/
structure Marked (σ : E →+* ℂ) (s : ℂ)
    {U : TopologicalSpace.Opens ℂ} {p : ℍ → U}
    (δ : SurfaceMetric.deck p →* G) (β : ℍ → Frame F) : Prop where
  source (z) : z ∈ U ↔ P.value σ s z ≠ 0
  fin : (U : Set ℂ)ᶜ.Finite
  fleet : SurfaceMetric.Fleet .hyp p
  lit (z) : Plane.Lit σ s (p z) (β z)
  cont (t : F) : Continuous (fun z => β z t)
  turn (γ z) : β (γ.val z) = F.push (δ γ) (β z)

/-- Aligned on a disk of radius 8. -/
def Dash {U : TopologicalSpace.Opens ℂ} (p : ℍ → U) (x y : ℍ) : Prop :=
  dist (p x).val (p y).val ≤ 1 ∧
    ∃ f : ℂ → ℍ, ContinuousOn f (Metric.ball (p y).val 8) ∧
      (∀ z ∈ Metric.ball (p y).val 8, (p (f z)).val = z) ∧
      f (p x) = x ∧ f (p y) = y

structure Reliable (c : ℕ) (ρ : G →* Token L) (step : Frame F → Frame F → MatrixFamily L) : Prop where
  deck {σ s z z' x y} :
    Plane.Lit σ s z x → Plane.Lit σ s z' y →
    ∀ g h, step (F.push g x) (F.push h y) = token L (ρ h) * step x y * token L (ρ g⁻¹)
  refl (x) : step x x = 1
  hol {x y : ℂ → Frame F} {a} :
    (∀ t, AnalyticAt ℂ (fun z => x z t) a) →
    (∀ t, AnalyticAt ℂ (fun z => y z t) a) →
    ∀ l i d, AnalyticAt ℂ (fun z => step (x z) (y z) l i d) a
  pole {σ s x} :
    Plane.Lit σ s 1 x → ∀ (r a : ℂ), r ≠ 0 → ∃ B : ℕ,
    ∀ (y : ℂ → Frame F), (∀ᶠ z in 𝓝[≠] a, Plane.Lit σ s (r/z) (y z)) →
      ∀ l i d,
      Clears (B+c*d) a (fun z => step x (y z)) l i d ∧
      Clears (B+c*d) a (fun z => step (y z) x) l i d
  arch {σ s} {U : TopologicalSpace.Opens ℂ} {p : ℍ → U} {δ : SurfaceMetric.deck p →* G} {β} :
    Marked σ s δ β → ∀ x y : ℍ,
      (∀ {k : ℝ} (a : ThermalData k) (η D : ℝ), c ≤ D →
        ShearCalibration.Leg a.c.fuel η p (ρ.comp δ) x y D (cue a η (step (β x) (β y)))) ∧
      (Dash p x y → Quick (step (β x) (β y)) 1)
  arithmetic {ι : E →+* qbar} {v : Pool} (tax : v.tax = c)
    {p q : Port P} {f g : F →+* PuiseuxField}
    (wf : p.TaylorLift ι v.e f) (wg : q.TaylorLift ι v.e g)
    (mf : Port.LocalHeightBound v.w v.e f) (mg : Port.LocalHeightBound v.w v.e g) :
    ∃ (o : Extras) (t : Tape L), (∀ l i d, Fresh v o d (t l i d)) ∧
      ∀ σ x (w : v.Wet σ x),
        read σ x t = step (mf.voiced w).hear (mg.voiced w).hear

def Steps (c : ℕ) : Prop :=
  ∀ {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {P : Plane E}, Anchor P →
  ∀ {G : Type} [Group G] [Finite G] (F : MarkedSystems.Torsor P.A G)
      {L : TensorBand} (ρ : G →* Token L),
    ∃ step : Frame F → Frame F → MatrixFamily L, Reliable c ρ step

/-- Elementary step theorem to prove as `LocalStep.walk`. -/
def Walk : Prop := ∃ c : ℕ, 0 < c ∧ Steps c

end OAI.AlgebraicGeometry.ZilberPink.Transport.LocalStep
