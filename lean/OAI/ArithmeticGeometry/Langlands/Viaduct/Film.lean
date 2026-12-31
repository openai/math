module

public import OAI.NumberTheory.Langlands.Base.Prime
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeSample
public import OAI.ArithmeticGeometry.Langlands.Viaduct.Camera

/-!
# Draws of the comparison experiment; `Traces`

`Film` is an arbitrary (small-indexed) family of additional
compact metrizable readings that may be retained.
`Traces` specifies joint law via a relation on test pairs closed under
continuous maps and pairing.
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct

open NumberTheory.Langlands

open Filter _root_.MeasureTheory
open scoped Topology
open ArithmeticIntersections

/-- Unnormalized law on evaluations in a band. -/
def Band.weight (I : Band) (n : ℕ) (B : Base) : Measure (PPoint B.P) :=
  ∑ p ∈ I.win n, ENNReal.ofReal (deltaPrime p) •
    Measure.map (Sigma.mk p) (pLaw B.P p)

/-- Divide by mass. This gives zero law if sampling no primes. -/
def Band.draw (I : Band) (n : ℕ) (B : Base) : Measure (PPoint B.P) :=
  ENNReal.ofReal ((I.mass n)⁻¹) • I.weight n B

def Camera.draw (c : Camera) (B : Base) (i : FrameNo) : Measure (PPoint B.P) :=
  (c.band i.2.1).draw i.2.2 B

structure Film (B : Base) (c : Camera) where
  Index : Type
  Target : Index → Type
  [top (j : Index) : TopologicalSpace (Target j)]
  [compact (j : Index) : CompactSpace (Target j)]
  [t2 (j : Index) : T2Space (Target j)]
  /-- Only need compact Hausdorff and a.e. strong measurability. -/
  draw (j : Index) (i : FrameNo) : PPoint B.P → Target j
  meas (j : Index) (i : FrameNo) : AEStronglyMeasurable (draw j i) (c.draw B i)

attribute [instance] Film.top Film.compact Film.t2

def Film.empty (B : Base) (c : Camera) : Film B c where
  Index := Empty
  Target := fun j => j.elim
  top := fun j => j.elim
  compact := fun j => j.elim
  t2 := fun j => j.elim
  draw := fun j => j.elim
  meas := fun j => j.elim

/-- A class of paired observables: each pair is a function on the limiting
space and a corresponding family of functions on draws. They agree in joint
law in the limit; i.e., we can take any finite tuple, post-compose by a
continuous real-valued test on that product and the integrals converge. -/
structure Traces (B : Base) (c : Camera) {Ω : Type} [TopologicalSpace Ω] [MeasurableSpace Ω]
    (law : Measure Ω) where
  reads {E : Type} [TopologicalSpace E] : (Ω → E) → (FrameNo → PPoint B.P → E) → Prop
  continuous {E} [TopologicalSpace E] {f : Ω → E} {a} : reads f a → Continuous f
  const {E} [TopologicalSpace E] (e : E) : reads (fun _ => e) (fun _ _ => e)
  comp {E F} [TopologicalSpace E] [TopologicalSpace F] {f a} (p : E → F) :
    Continuous p → reads f a → reads (p ∘ f) (fun i => p ∘ a i)
  prod {E F} [TopologicalSpace E] [TopologicalSpace F] {f : Ω → E} {g : Ω → F} {a b} :
    reads f a → reads g b → reads (fun w => (f w, g w)) (fun i x => (a i x, b i x))
  measurable {E} [TopologicalSpace E] {f : Ω → E} {a} :
    reads f a → ∀ i, AEStronglyMeasurable (a i) (c.draw B i)
  compact {E} [TopologicalSpace E] {f : Ω → E} {a} :
    reads f a → ∃ K : Set E, IsCompact K ∧ ∀ i x, a i x ∈ K
  tendsto {f : Ω → ℝ} {a} :
    reads f a → Tendsto (fun i => ∫ x, a i x ∂(c.draw B i)) c.frame.f (𝓝 (∫ w, f w ∂law))

end OAI.ArithmeticGeometry.Langlands.Viaduct
