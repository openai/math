module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Symmetry
public import OAI.NumberTheory.Langlands.BlochKato.Read
public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Trail
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Model.Prefix
public import OAI.Probability.Langlands.PointLift

/-!
# The daylight API

Pointwise lift of ray height has valid readings. For fixed tracks
and regular prefixes, shade gives the negative second coefficient
of free-prefix loss against a track.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse

open Probability.Langlands

open Section Fam Model _root_.MeasureTheory Filter Topology
open scoped ENNReal

local notation "e+" => ENNReal.ofReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}


structure Day (R : Radar F) (p : Nat.Primes) (s : ℝ) (L : PointLift (legMeasure G p)) : Prop where
  good : p ∈ B.good
  pos : 0 < s
  valid (z) : (R.ray p s z).Valid
  meas {A} (ha : F.Track p s A) : AEMeasurable (fun z => R.rayHt p s z A) (legMeasure G p)
  invariant {A} (ha : F.Track p s A) {σ} (hσ : R.symm σ) (z) :
    R.rayHt p s z (σ ∘ A) = R.rayHt p s z A
  pure_height {A} (ha : F.Track p s A) (z) :
    Tendsto (fun w => R.rayHt p s w A) (L z) (𝓝 (R.rayHt p s z A))

  dark_bot : R.dark p s ⊥ = 0
  dark_top : R.dark p s ⊤ = 0
  dark_nonneg (x z) : 0 ≤ R.dark p s x z
  dark_integrable {x} (hx : F.Regular x) : Integrable (R.dark p s x) (legMeasure G p)
  dark_invariant {σ} (hσ : R.symm σ) (x) : R.dark p s (σ.generic x) = R.dark p s x

  height_trail {A} (ha : F.Track p s A) :
    ∀ᵐ z ∂legMeasure G p,
      Trail s (fun t => R.j p z F.free.val (A t)) 1 (-R.rayHt p s z A)
  rail_trail {x} (hx : F.Regular x) (a) :
    ∀ᵐ z ∂legMeasure G p,
      Trail s (fun t => R.j p z (F.free.tip x) (F.rail p s a t))
        (rk x) (-R.dark p s x z - rk x * a)

def Days (R : Radar F) : Prop :=
  ∀ p ∈ B.good, ∃ L, ∀ s, 0 < s → Day R p s L

end OAI.NumberTheory.Langlands.BlochKato.Transverse
