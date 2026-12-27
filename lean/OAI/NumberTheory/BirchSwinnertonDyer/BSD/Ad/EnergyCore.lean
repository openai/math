module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.CCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.DirCore


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
open MeasureTheory
open Set _root_.Filter Filter Metric RS CAT
open scoped Topology Real NNReal ENNReal ComplexConjugate

open W

variable {Y : Type*} [MetricSpace Y] [CAT0 Y] [CompleteSpace Y] [WSpace Y]
variable {Z : Type*} [MetricSpace Z] [CAT0 Z] [CompleteSpace Z] [WSpace Z]

/-- Local energy primitive. Defined on all surface domains like any charge.
The two properties are normalization by Dirichlet (reflection sum)
and agreement on closed surfaces. -/
structure Primitive (X : Type*) [MetricSpace X] [CAT0 X] [CompleteSpace X] [WSpace X]
    extends Charge X where
  mirror (f : ℂ → X) {s : Set ℂ} (hs : MeasurableSet s) :
    mass f s + mass (f ∘ conj) (conj '' s) = 2 * (dir X).mass f s
  total {S : Type} [MetricSpace S] [Surface S] [GoodMetric S] [CompactSpace S] [ConnectedSpace S]
      [MeasurableSpace S] [BorelSpace S]
      {f : S → X} (hf : ∀ z, NiceAt f z) :
    (mass f).real univ = energy f

variable {X : Type*} [MetricSpace X] [CAT0 X] [CompleteSpace X] [WSpace X]

namespace W

variable {R : Type} [MetricSpace R] [Surface R]

/-- Gauge transformation on a patch, for compact surface energy locality.
Each slice preserves the W system, and so does the pointwise moving action.
Here Y can contain X as a proper submodel. -/
structure GaugeOn (g : R → X → Y) (u : Set R) : Prop where
  isometry : ∀ z ∈ u, Isometry (g z)
  preserves : ∀ z ∈ u, Preserves (g z)
  lip : ∃ L, ∀ x, LipschitzOnWith L (fun z => g z x) u
  sends : ∀ z ∈ u, ∀ f : R → X, At f z → At (fun w => g w (f w)) z

/-- Data for a sample on a compact surface. -/
structure Sample (S : Type) [MetricSpace S] [Surface S] where
  ι : Type
  [finite : Finite ι]
  [nonempty : Nonempty ι]
  H : Config S ι

attribute [instance] Sample.finite Sample.nonempty

def Sample.center {S : Type} [MetricSpace S] [Surface S] (s : Sample S) (i : s.ι) : S :=
  (s.H.hole i).center

/-- A contraction for the metric and hole cost. -/
structure Contracts (p : X → Y) : Prop where
  lip : LipschitzWith 1 p
  cost {S : Type} [MetricSpace S] [Surface S] [GoodMetric S] [CompactSpace S] [ConnectedSpace S]
      {ι : Type} [Finite ι] [Nonempty ι]
      (H : Config S ι) (x : ι → X) :
    j H (p ∘ x) ≤ j H x

lemma Contracts.id : Contracts (id : X → X) :=
  ⟨LipschitzWith.id, fun _ _ => le_rfl⟩

lemma Contracts.comp {p : X → Y} {q : Y → Z} (hq : Contracts q) (hp : Contracts p) :
    Contracts (q ∘ p) :=
  ⟨by simpa using hq.lip.comp hp.lip, fun H x =>
    (hq.cost H (p ∘ x)).trans (hp.cost _ _)⟩

end W


namespace Primitive

/-- Pointwise convergence on Dirichlet-finite pieces. -/
structure Converges {ι : Type*} (q : ι → Primitive X) (l : Filter ι) (e : Primitive X) : Prop where
  test : ∀ {R : Type} [TopologicalSpace R] [Surface R]
      [MeasurableSpace R] [BorelSpace R] [SecondCountableTopology R]
      (f : R → X) {s}, MeasurableSet s → (dir X).mass f s < ∞ →
    Tendsto (fun i => (q i).mass f s) l (𝓝 (e.mass f s))

lemma Converges.const {ι : Type*} (e : Primitive X) (l : Filter ι) :
    Converges (fun _ => e) l e :=
  ⟨fun _ _ _ _ => tendsto_const_nhds⟩

end Primitive

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
