module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeSpinPlay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.SiteSum
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI

/-!
# Summing slow quantities; angular cancellation

Part of the reflecting proof, lattice mechanics (`ADS`, `imech`).
We sum profiles that play to the slow clock **after rotation**:
advancing n sites while rotating back the cumulative angle `turnStep * n`.
For such a profile, if there is also some angular regularity, the site sum
sees only the angular mean, up to edges (we impose a collar where profiles
are angle-independent). In this framework this cancellation is exact.

This is stated directly as invariance under rotation of the starting
angle. No Fourier transform is needed to state or prove it.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false

public section
noncomputable section

open ZoomCalc

/-! ## Rotation invariance -/

local macro "∀target " E:ident R:ident ", " t:term : term =>
  `(∀ {$E $R : Type} [AddCommGroup $E] [Module K $E] [Prices $E] [Arcs $E] [Cart $E]
     [Reps $E $R] [AddCommGroup $R] [Module ℝ $R] [RepsCart $E $R], $t)

/-- Angular cancellation theorems. -/
class SpinFar [Request] [Design] [Block] [Loom] : Prop where
  /-- A function of the angle alone, playing under step rotation,
  doesn't depend on the angle at all. -/
  one : ∀target E R, ∀ {f : K → E},
    Lifts f →
    (∀ θ n, IntK n → f (θ + 4 * K.pi * n) = f θ) →
    (∀ θ, Arc (fun z => f (θ + mon (0.004 * Jj) * z))) →
    (∀ θ, Plays (0.01 * Jj) (fun n => f (θ - turnStep * n))) →
    ∀ θ, f θ = f 0
  /-- Sum invariance. At moving sites assume a safety margin and
  slow play; elsewhere assume independence of the angle. -/
  sum : ∀target E R, ∀ {f : Site → K → E} {q : ℝ} (moving : Site → Prop),
    Lifts (Function.uncurry f) →
    Price q f →
    (∀ i θ n, IntK n → f i (θ + 4 * K.pi * n) = f i θ) →
    (∀ i θ, Arc (fun z => f i (θ + mon (0.004 * Jj) * z))) →
    (∀ i, ¬ moving i → ∀ θ, f i θ = f i 0) →
    (∀ i, moving i →
      mon (-(0.01 * Jj)) ≤ (i : K) ∧ (i : K) + mon (-(0.01 * Jj)) ≤ Loom.N) →
    (∀ i, moving i → ∀ θ, Plays (0.01 * Jj) (fun n => f (i.offset n) (θ - turnStep * n))) →
    ∀ θ, ∫ᶻ i, f i θ ∂siteZ = ∫ᶻ i, f i 0 ∂siteZ

/-! ## Summing things that play -/

variable [PlayLaw] [IntegrationTheory]

/-- Integrating a playing quantity. Liftability is needed only
slice by slice on the samples. -/
theorem Plays.integralZ [Zoom]
    {E R : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Cart E]
    [Reps E R] [AddCommGroup R] [Module ℝ R] [RepsCart E R]
    {α S : Type} [Reps α S] {μ : MeasureZ α} [μ.Finite]
    {f : K → α → E} {p q : ℝ} (hp : 0 < p)
    (h : ∀ x ∈ μ.set, Plays p (fun n => f n x))
    (hq : ∀ n, IntK n → High (-p) n → ∀ x ∈ μ.set, Price q (f n x))
    (hl : ∀ n, IntK n → High (-p) n → LiftsOn (f n) μ.set) :
    Plays p (fun n => ∫ᶻ x, f n x ∂μ) := by
  refine ⟨fun t => ∫ᶻ x, playArc p (fun n => f n x) t ∂μ,
    arc_integralZ_finite (fun x hx => (h x hx).arc) ?_, fun n hn hh => ?_⟩
  · exact fun _ ht => PlayLaw.lift hp h (fun x hx n hn hh => hq n hn hh x hx) hl ht
  · exact integralZ_congr (fun x hx => (h x hx).samples n hn hh)

theorem Plays.siteZ [Request] [Design] [Block] [Loom] [SiteTheory]
    {E R : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Cart E]
    [Reps E R] [AddCommGroup R] [Module ℝ R] [RepsCart E R]
    {f : K → Site → E} {p q : ℝ} (hp : 0 < p)
    (h : ∀ i, Plays p (fun n => f n i))
    (hq : ∀ n, IntK n → High (-p) n → Price q (f n))
    (hl : ∀ n, IntK n → High (-p) n → Lifts (f n)) :
    Plays p (fun n => ∫ᶻ i, f n i ∂siteZ) :=
  .integralZ hp (fun i _ => h i) (fun n hn hh i _ => hq n hn hh i) hl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
