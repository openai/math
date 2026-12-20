module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.Cart
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# Néron models (statements)

We use the Néron mapping property for **all** smooth test schemes (small universe,
as for the main theorem). `AGp B` includes separatedness and finite type.
`AGp.Cart` encodes identification of the generic fiber by a group scheme
isomorphism.

The component number uses rational points of the étale `π₀`, i.e.,
Galois-fixed geometric connected components. In particular it does *not*
count connected components merely over the residue field.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

variable {B S : Scheme.{0}}

/-- Néron mapping property: unique extension of maps on generic fibers.
Here `i` will be inclusion of the generic point. -/
def NeronMapping (i : S ⟶ B) {X : Scheme.{0}} (p : X ⟶ B) : Prop :=
  ∀ ⦃T : Scheme.{0}⦄ (t : T ⟶ B) [Smooth t]
    (g : pullback t i ⟶ X), g ≫ p = pullback.fst t i ≫ t →
      ∃! (f : T ⟶ X), f ≫ p = t ∧ pullback.fst t i ≫ f = g

/-- A Néron model, with `i` inclusion of the generic point. -/
structure NeronModel (i : S ⟶ B) (A : AGp S) where
  G : AGp B
  cart : AGp.Cart i A G
  smooth : Smooth G.alg.π
  mapping : NeronMapping i G.alg.π

attribute [instance] NeronModel.smooth

namespace Components

variable {X : Scheme.{0}} {k : Type} [Field k] (p : X ⟶ B) (b : Sp k ⟶ B)

abbrev geomPt := Sp.map (algebraMap k (AlgebraicClosure k)) ≫ b

abbrev geom := pullback p (geomPt b)

def aut (σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) : geom p b ⟶ geom p b :=
  pullback.map _ _ _ _ (𝟙 X) (Sp.map σ.toRingEquiv.toRingHom) (𝟙 B)
    (by simp) (by
      rw [Category.comp_id, geomPt, ← Category.assoc, ← Sp.map_comp]
      rw [show σ.toRingEquiv.toRingHom.comp (algebraMap k _) = algebraMap k _ from
        RingHom.ext σ.commutes])

/-- Rational points of `π₀` of the fiber at `b`, for perfect `k`. -/
def Rat : Type :=
  {c : ConnectedComponents (geom p b) //
    ∀ σ (x : geom p b), ConnectedComponents.mk x = c →
      ConnectedComponents.mk (aut p b σ x) = c}

end Components

/-- Number `c_v` in the BSD formula for a closed point. -/
def componentNumber (G : AGp B) (v : B) : ℕ :=
  Nat.card (Components.Rat (k := B.residueField v) G.alg.π (B.fromSpecResidueField v))

end OAI.AlgebraicGeometry.FunctionFieldBSD
