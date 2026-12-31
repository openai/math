module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Gazette

/-!
# Demand predicate

Source for Archive: amplified issue families whose intake
recovers a reading on a payload module `U`. The issues need
only be available on an extension; to descend from that,
a faintness requirement.

For taking arbitrary vertex data to tests, even without
requiring every edge. Supports the provenance criterion
`Authentic.inlaid`.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology ENNReal Classical
open TP Studio Scale

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc

namespace Gazette

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {E : Point} {p : ℕ}
  (g : Gazette K E p) (T : Zoom E)
  {I : Type} [Fintype I]

def Mist (J : Finset ℕ) (z : ℕ) (t : g.Medium MonoT)
    (σ : g.Issue T I) : Prop :=
  ∀ x ∈ J, ∀ i, g.Faint T t x z ∅ (σ x i)

/-- Validity witness for one edge. -/
abbrev Matched (z : ℕ) (v : g.Medium I) (t : g.Medium MonoT)
    (σ : g.Issue T I) (x y : ℕ) (a : Seam K) : Prop :=
  ∃ w : I → Wire T (g.bag x y a), ∀ i,
    g.Faint T t x z {seam x y a} (send T (g.edge x _) (σ x i) -
      ∑ j, send T (g.root v x y a i j) (w j)) ∧
    g.Faint T t y z {seam x y a} (send T (g.edge y _) (σ y i) -
      send T (g.leaf x y a) (w i))

variable {U : Type} [AddCommGroup U] [Module T.target.R U]
    {ι : Type} {X : ι → Type} [∀ d, AddCommGroup (X d)] [∀ d, Module T.target.R (X d)]

/-- The payload extends to Issue data; here edges and
mist are tested locally. `U` can cover arbitrary vertex tuples.
`coin` indicates an edge incidence; `mute` vertex data zero;
`peek` a symmetric-price reading zero. -/
def OpenSource (J : Finset ℕ) (pick : ι → ℕ) (z : ℕ) (v : g.Medium I)
    (t : g.Medium MonoT) (Δ : Type) (read : ∀ d, U →ₗ[T.target.R] X d)
    (peek : ℕ → ℝ → U → Prop)
    (mute : ℕ → U → Prop) (coin : ℕ → ℕ → Seam K → U → Prop) : Prop :=
  ∃ (Y : Type) (_ : AddCommGroup Y) (_ : Module T.target.R Y)
    (q : Y →ₗ[T.target.R] U) (σ : Δ → Bool → Y →ₗ[T.target.R] g.Issue T I),
    Function.Surjective q ∧
    (∀ i j b, ∀ x ∈ J, ∀ y ∈ J, x ≠ y → ∀ a, Postcard a → coin x y a (q b) →
      g.Matched T z v t (σ i j b) x y a) ∧
    (∀ i j b, ∀ x ∈ J, (q b = 0 ∨ mute x (q b)) →
      ∀ k, g.Faint T t x z ∅ (σ i j b x k)) ∧
    (∀ x ∈ J, ∀ᶠ d in atTop, ∀ D : ℝ, d < D →
      ∀ y, (∀ i j, g.intake T x D D (σ i j y) = 0) → peek x d (q y)) ∧
    ∀ (δ : ι) (e : ℝ), 0 < e → ∀ᶠ d in atTop,
      ∀ y, (∀ i j, g.intake T (pick δ) d e (σ i j y) = 0) → read δ (q y) = 0

end Gazette

end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc
