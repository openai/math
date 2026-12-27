module
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.RSCore
public import Mathlib.MeasureTheory.Measure.Real

/-! # Local Charges, core definition

A `Charge` assigns a measure to each map from a surface into the target. On a
finite-mass piece `s`, its cost is `(c.mass f).real s`.
-/
@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
open Set Filter Topology Metric
open MeasureTheory

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [Surface X] [Surface Y] [MeasurableSpace X] [MeasurableSpace Y]
  [BorelSpace X] [BorelSpace Y]
  [SecondCountableTopology X] [SecondCountableTopology Y]

structure Charge (M : Type*) [PseudoMetricSpace M] where
  mass {X : Type} [TopologicalSpace X] [Surface X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] (f : X → M) : Measure X
  off : ∀ {X : Type} [TopologicalSpace X] [Surface X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] (f : X → M),
    mass f {x | NiceAt f x}ᶜ = 0
  compat : ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [Surface X] [Surface Y] [MeasurableSpace X] [MeasurableSpace Y]
    [BorelSpace X] [BorelSpace Y]
    [SecondCountableTopology X] [SecondCountableTopology Y]
    (p : Patch X Y) {f : X → M} {g : Y → M} {s : Set X}, MeasurableSet s →
    s ⊆ p.source → (∀ x ∈ s, f =ᶠ[𝓝 x] (g ∘ p)) →
    mass g (p '' s) = mass f s

namespace Charge

variable {M : Type*} [PseudoMetricSpace M] (c : Charge M) {f g : X → M} {s : Set X}

lemma congr (hs : MeasurableSet s) (he : ∀ x ∈ s, f =ᶠ[𝓝 x] g) :
    c.mass f s = c.mass g s := by
  simpa using (c.compat (Patch.refl X) (g:=g) (f:=f) hs (subset_univ _) he).symm

lemma patch (p : Patch X Y) (f : Y → M) (hs : MeasurableSet s) (hp : s ⊆ p.source) :
    c.mass f (p '' s) = c.mass (f ∘ p) s :=
  c.compat p hs hp fun _ _ ↦ .rfl

instance : Zero (Charge M) := ⟨⟨fun _ ↦ 0, by intros; rfl, by intros; rfl⟩⟩
instance : Inhabited (Charge M) := ⟨0⟩

end Charge
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
