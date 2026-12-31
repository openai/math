module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.ExtendedTest
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Game.PricingBasic

/-!
# Games with extended tests

Further pricing interface: `Game.Run`, `RunPricing`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace Game

variable [VerticalSystem]
variable {p : ℕ} [Fact p.Prime] {X D N : Type} [Finite X] [Finite D] [Nontrivial N]
variable (G : Game p X D) (c : LocalScene p N) (ap : Apt N)

/-- Like `Play`, also permitting tests with extended depth targets.
Here F is actual target; f is a real representative: its positive part equals F a.e.-/
inductive Run : State c.D.data X → (Plane → ℝ) → (Plane → ℝ) → (Plane → ℝ) → Prop
 | center (t : ℝ) :
    Run (c.D.record (0,t) id) (fun q => t*q.im) (fun q => t*q.im) (fun q => t*q.im)
 | record {s g j d} (h : Run s g j d) (v : Plane) :
    Run (s ⊔ c.D.record (ap.site v) id)
      (g ⊔ fun q => ⟪v,q⟫) (j ⊔ fun q => ⟪v,q⟫) (d ⊔ fun q => ⟪v,q⟫)
 | spectator {s g j d} (h : Run s g j d) (v : Plane) :
    Run (s ⊔ c.D.record (ap.site v) G.side) g j (d ⊔ fun q => ⟪v,q⟫)
 | test {s g j d} (h : Run s g j d) (t : ℝ)
    (hc : c.D.record (0,t) id ≤ s) (ht : ∀ q : Plane, t*q.im ≤ g q)
    {F : Plane → ℝ≥0∞} (hf : LowerSemicontinuous F)
    {f : Plane → ℝ} (he : ∀ᵐ q ∂Λ Plane, F q = ENNReal.ofReal (f q))
    (hi : Integrable (fun q => (f q)⁺) G.μ)
    (hoff : ∀ᵐ q ∂Λ Plane, q ∉ G.shell → f q + t*q.im ≤ g q) :
    Run (s ⊔ c.etest ap t G.r F) g (j ⊔ fun q => f q + t*q.im) d
 | sup {s g j d} (h : Run s g j d) {s' g' j' d'} (h' : Run s' g' j' d') :
    Run (s ⊔ s') (g ⊔ g') (j ⊔ j') (d ⊔ d')

variable {G c ap}

theorem Play.run [TestAPI] [Nonempty X] {s g j d} (h : G.Play c ap s g j d)
    (hv : G.Valid) : G.Run c ap s g j d := by
  induction h with
  | center t => exact .center t
  | record _ v ih => exact ih.record v
  | spectator _ v ih => exact ih.spectator v
  | test _ t hc ht hf hi hoff ih =>
    rw [← c.etest_ofReal _ _ hv.valid hf]
    exact ih.test t hc ht (ExtendedTest.ofReal_lsc.mpr hf) (ae_of_all _ fun _ => rfl) hi hoff
  | sup _ _ ih ih' => exact ih.sup ih'

end Game

namespace Game.Run

variable [VerticalSystem]
variable {p : ℕ} [Fact p.Prime] {X D N : Type} [Finite X]
variable [Finite D] [Nontrivial N]
variable {G : Game p X D} {c : LocalScene p N} {ap : Apt N}

class Laws : Prop where
  integrable [Nonempty X] {s g j d} (h : G.Run c ap s g j d) (hv : G.Valid) :
    Integrable g G.μ ∧ Integrable j G.μ ∧ Integrable d G.μ
  /-- Standalone price on the full alphabet. -/
  price [Nonempty X] {s g j d} (h : G.Run c ap s g j d) (hv : G.Valid) :
    s.val.price = G.bill g j d
  /-- Increment upper bound for adding a second pattern to the first.
  Probe inequality, hence robust under relabeling, multiplication etc.
  (For monotonicity, use state order.) -/
  increment [Nonempty X] {s g j d} (h : G.Run c ap s g j d) {s' g' j' d'}
      (h' : G.Run c ap s' g' j' d') (hv : G.Valid) :
    s'.val ≤ s.val.shift ((G.bill (g ⊔ g') (j ⊔ j') (d ⊔ d') - G.bill g j d : ℝ) : EReal)
  /-- W:between: supports here lie between supports of a previous
  pattern and reference supports, which need only be integrable. -/
  between [Nonempty X] {s g j d} (h : G.Run c ap s g j d) {s' g' j' d'}
      (h' : G.Run c ap s' g' j' d') (hv : G.Valid)
      {g₀ j₀ d₀ : Plane → ℝ} (hi : Integrable g₀ G.μ ∧ Integrable j₀ G.μ ∧ Integrable d₀ G.μ)
      (hg : ∀ᵐ q ∂G.μ, g q ∈ Set.uIcc (g' q) (g₀ q))
      (hj : ∀ᵐ q ∂G.μ, j q ∈ Set.uIcc (j' q) (j₀ q))
      (hd : ∀ᵐ q ∂G.μ, d q ∈ Set.uIcc (d' q) (d₀ q)) :
    s'.val ≤ s.val.shift ((G.bill (g' ⊔ g₀) (j' ⊔ j₀) (d' ⊔ d₀) -
      G.bill (g ⊔ g₀) (j ⊔ j₀) (d ⊔ d₀) : ℝ) : EReal)

export Laws (integrable price increment between)

end Game.Run

class RunPricing [VerticalSystem] : Prop where
  laws : ∀ {p : ℕ} [Fact p.Prime] {X D N : Type} [Finite X] [Finite D]
    [Nontrivial N] (G : Game p X D) (c : LocalScene p N) (ap : Apt N),
    Game.Run.Laws (G := G) (c := c) (ap := ap)

attribute [instance] RunPricing.laws

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
