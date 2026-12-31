module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGluePiece

/-!
# Gluing along closed seams

We identify two closed faces of spacetime pieces to obtain a new spacetime
(can also have boundary). The spacetime structure along the identification
seam is prescribed by specifying local isometric models compatible as germs.

Think of `u` as the seam in some parametrization; `a`, `b` embed it
as the closed faces. A local model at a seam point consists of the
two pieces embedding locally there into a regular spacetime, covering
a neighborhood and with exactly the prescribed overlap.
`SeamModels` asks for such models all along the seam, compatible as
germs. The predicate argument `Model` selects which models to use;
these should persist near their basepoints.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

open Set Filter
open scoped Topology

set_option autoImplicit false

variable {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q]

/-- Topological embedding on relative spaces. -/
structure RelEmbedding (s : Set P) (t : Set Q) (f : P → Q) : Prop where
  maps : MapsTo f s t
  inj : InjOn f s
  cont : ContinuousOn f s
  tendsto_inv : ∀ p ∈ s, ∀ l : Filter P, s ∈ l →
    Tendsto f l (𝓝 (f p)) → l ≤ 𝓝 p

/-- Topological embedding on relative spaces with relatively closed image. -/
structure RelClosedEmbedding (s : Set P) (t : Set Q) (f : P → Q) : Prop
    extends RelEmbedding s t f where
  closed : RelClosed t (f '' s)

namespace ST

variable {Z : Type} [TopologicalSpace Z]

/-- At one seam point, a local isometric gluing model.
The overlap of the two isometries into C is precisely along the seam. -/
structure SeamModel (S T : ST) (k : ℕ∞) (u : Set Z) (a : Z → S) (b : Z → T)
    (z : Z) (C : ST) (f : S → C) (g : T → C) : Prop where
  regular : C.Regular k
  left : S.PieceAt C k f (a z)
  right : T.PieceAt C k g (b z)
  agree : ∀ᶠ w in 𝓝[u] z, f (a w) = g (b w)
  overlap : ∀ᶠ xy in 𝓝[S.pts ×ˢ T.pts] (a z, b z),
    f xy.1 = g xy.2 → ∃ w ∈ u, a w = xy.1 ∧ b w = xy.2
  cover : 𝓝[C.pts] (f (a z)) ≤
    map f (𝓝[S.pts] (a z)) ⊔ map g (𝓝[T.pts] (b z))

/-- Input for gluing along a closed seam. -/
structure SeamModels (S T : ST) (k : ℕ∞) (u : Set Z) (a : Z → S) (b : Z → T)
    (Model : Z → (C : ST) → (S → C) → (T → C) → Prop) : Prop where
  emb_left : RelClosedEmbedding u S.pts a
  emb_right : RelClosedEmbedding u T.pts b
  exists_model : ∀ z ∈ u, ∃ C f g, Model z C f g
  good : ∀ ⦃z⦄, z ∈ u → ∀ ⦃C f g⦄, Model z C f g → SeamModel S T k u a b z C f g
  persists : ∀ ⦃z⦄, z ∈ u → ∀ ⦃C f g⦄, Model z C f g → ∀ᶠ w in 𝓝[u] z, Model w C f g
  compat : ∀ ⦃z⦄, z ∈ u → ∀ ⦃C f g C' f' g'⦄, Model z C f g → Model z C' f' g' →
    ∃ h, C.PieceAt C' k h (f (a z)) ∧
      h ∘ f =ᶠ[𝓝[S.pts] (a z)] f' ∧
      h ∘ g =ᶠ[𝓝[T.pts] (b z)] g'

/-- Output: isometric embeddings identifying along the seam; glue locally
isometric at seam points to any of the witnessing models. -/
structure Seamed (S T : ST) (k : ℕ∞) (u : Set Z) (a : Z → S) (b : Z → T)
    (Model : Z → (C : ST) → (S → C) → (T → C) → Prop)
    (G : ST) (i : S → G) (j : T → G) : Prop where
  regular : G.Regular k
  left : S.ClosedPiece G k i
  right : T.ClosedPiece G k j
  cover : i '' S.pts ∪ j '' T.pts = G.pts
  overlap : ∀ x ∈ S.pts, ∀ y ∈ T.pts, i x = j y ↔ ∃ z ∈ u, a z = x ∧ b z = y
  realize : ∀ ⦃z⦄, z ∈ u → ∀ ⦃C f g⦄, Model z C f g →
    ∃ h, G.OpenPieceAt C k h (i (a z)) ∧
      h ∘ i =ᶠ[𝓝[S.pts] (a z)] f ∧
      h ∘ j =ᶠ[𝓝[T.pts] (b z)] g
  locallyCompact : LocallyCompactSpace G.pts
  sc : S.SC → T.SC → G.SC

end ST

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
