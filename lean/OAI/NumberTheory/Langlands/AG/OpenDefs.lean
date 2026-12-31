module

public import OAI.NumberTheory.Langlands.AG.SpacePoint
public import OAI.NumberTheory.Langlands.AG.Subsp.Subspace

/-!
# Open subspaces: definitions
-/

@[expose] public section

open CategoryTheory
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [CommRing k]
variable {X Y Z : Space k}

open Space

/-- The subspace on a subset of points, defined by set-theoretic membership.
For an open subset this is the usual open subspace; the inclusion is an
`OpenImm`. For a closed subset this need *not* be a closed immersion:
this permits infinitesimal points around that subset as well. -/
@[simps]
def Space.onSet (X : Space k) (S : Set X.Pt) : Subsp X where
  mem x := ∀ p, point x p ∈ S
  map φ _ h p := by rw [point_map]; exact h _

lemma Space.onSet_preimage (f : X ⟶ Y) (S : Set Y.Pt) :
    X.onSet (ptMap f ⁻¹' S) = (Y.onSet S).preimage f :=
  rfl

/-- An open immersion is an isomorphism onto an open subspace.

In other words it is mono with open image on underlying points, representing
the condition on affine points to land inside that open. -/
structure OpenImm (f : X ⟶ Y) : Prop where
  mono : Mono f
  isOpen : IsOpen (Set.range (ptMap f))
  exists_lift_point {A} (y : Y A) : (∀ p, point y p ∈ Set.range (ptMap f)) →
    ∃ x, f.app x = y

lemma OpenImm.range {f : X ⟶ Y} (h : OpenImm f) :
    Subsp.range f = Y.onSet (Set.range (ptMap f)) := by
  ext A y
  exact ⟨by rintro ⟨x,rfl⟩ p; exact ⟨point x p, rfl⟩, h.exists_lift_point y⟩

end OAI.NumberTheory.Langlands.AG
