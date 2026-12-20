module

public import OAI.NumberTheory.BSD.RADCOM.C05.Law.Deck
public import OAI.NumberTheory.BSD.RADCOM.C05.Gauss.Defs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05
open Filter MeasureTheory Gauss Topology

/-- A scalar observation on a sequence of decks. -/
abbrev View (D : ℕ → Deck) := (i : ℕ) → (D i).α → ℝ

/-- A point in the cloud is equipped with an ultrafilter on draws.
All laws are stated for `Good` observations, forming a solid subspace
containing every L¹-infinitesimal. In particular these infinitesimals
converge to zero at **every** point. -/
structure Cloud (l : Ultrafilter ℕ) (D : ℕ → Deck) where
  Ω : Type
  [meas : MeasurableSpace Ω]
  μ : Measure Ω
  [prob : IsProbabilityMeasure μ]
  /-- Choose draw number k, from stage `index k`. -/
  index : ℕ → ℕ
  draw : (k : ℕ) → (D (index k)).α
  u : Ω → Ultrafilter ℕ
  index_tendsto (x) : Tendsto index (u x) (l : Filter ℕ)
  Good : View D → Prop
  lim : View D → Ω → ℝ
  good_const (c : ℝ) : Good (fun _ _ ↦ c)
  good_add {f g} : Good f → Good g → Good (fun i a ↦ f i a + g i a)
  good_mono {f g} :
    Good g → (∀ᶠ i in (l : Filter ℕ), ∀ a, |f i a| ≤ |g i a|) → Good f

  tends {f} : Good f → ∀ x,
    Tendsto (fun k ↦ f (index k) (draw k)) (u x) (𝓝 (lim f x))
  measurable {f} : Good f → Measurable (lim f)
  integrable {f} : Good f → Integrable (lim f) μ
  tends_avg {f} : Good f →
    Tendsto (fun i ↦ (D i).avg (f i)) l (𝓝 (avg μ (lim f)))
  infinitesimal (f : View D) :
    Tendsto (fun i ↦ (D i).avg (fun a ↦ |f i a|)) l (𝓝 0) →
    Good f ∧ ∀ x, lim f x = 0

attribute [instance] Cloud.meas Cloud.prob

end OAI.NumberTheory.BSD.RADCOM.C05
