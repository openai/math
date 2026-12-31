module

public import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Density helpers -/

public section

namespace OAI.MeasureTheory.Langlands

open _root_.MeasureTheory

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

@[elab_as_elim]
theorem by_dense {s : Set X} (h : Dense s)
    {P : X → Prop} (hc : IsClosed {x | P x}) (hs : ∀ x ∈ s, P x) (x) : P x :=
  closure_minimal (fun x => hs x) hc (h x)

@[elab_as_elim]
theorem by_dense₂ {s : Set X} {t : Set Y} (h : Dense s) (k : Dense t)
    {P : X → Y → Prop} (hc : IsClosed {p : X × Y | P p.1 p.2}) (hs : ∀ x ∈ s, ∀ y ∈ t, P x y) (x y) :
    P x y :=
  closure_minimal (s := s ×ˢ t) (fun _ hp => hs _ hp.1 _ hp.2) hc (h.prod k (x,y))

@[elab_as_elim]
theorem by_ae [MeasurableSpace X] (μ : Measure X) [μ.IsOpenPosMeasure]
    {P : X → Prop} (hc : IsClosed {x | P x}) (hp : ∀ᵐ x ∂μ, P x) (x) : P x :=
  closure_minimal (fun _ => id) hc (Measure.dense_of_ae hp x)

end OAI.MeasureTheory.Langlands
