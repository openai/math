module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.MumfordTate

/-!
# Testing rational subgroups on the smallest rational subgroup
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Hodge
variable {G : QGrp}

lemma paint (h : Hodge G) (S : Subgroup G) (c : ZClosed (S : Set G))
    (r : ∀ σ g, g ∈ S → G.gal σ g ∈ S) (m : ∀ t, h t ∈ S) :
    h.mumfordTate.inside ≤ S := by
  let B : G.QSub :=
    ⟨S.map G.sub.subtype,G.closed.image_val c,
      by rintro σ _ _ ⟨g,hg,rfl⟩; exact ⟨_,r σ g hg,rfl⟩,
      by rintro _ ⟨g,_,rfl⟩; exact g.property⟩
  have k : h.mumfordTate.inside ≤ B.inside :=
    (h.pigment_le B).mpr fun t => ⟨_,m t,rfl⟩
  intro g hg
  obtain ⟨b,hb,e⟩ := k hg
  exact (show b = g from Subtype.ext e) ▸ hb
