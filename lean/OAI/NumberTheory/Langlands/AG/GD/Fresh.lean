module

public import OAI.NumberTheory.Langlands.AG.GD.Airy
public import Mathlib.Topology.Irreducible

/-! # Component stability -/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG
open Space

variable {k : Type} [Field k] {X Y Z : Space k} {G : GD X}

namespace GD

/-- Source open with irreducible fibers universally. -/
structure Fresh (G : GD X) : Prop extends G.Airy where
  fiber {P Y : Space k} {a : P ⟶ G.arr} {b : P ⟶ Y} {f : Y ⟶ X} :
    IsPullback a b G.src f → Charted Y → ∀ y : Y.Pt, IsPreirreducible (ptMap b ⁻¹' {y})

namespace Fresh
variable (h : G.Fresh)
include h

lemma action {f : Y ⟶ X} (A : G.Action f) : A.gd.Fresh where
  toAiry := h.toAiry.action A
  fiber t := h.fiber (t.paste_horiz (pb.isPullback _ _))

variable (hx : Charted X) {S : Set X.Pt}
include hx

lemma irred_src (hs : IsIrreducible S) : IsIrreducible (ptMap G.src ⁻¹' S) := by
  refine hs.preimage_of_isPreirreducible_fiber _ (h.toAiry.arr hx).2 (h.fiber (.id_horiz _) hx) ?_
  obtain ⟨x,xs⟩ := hs.nonempty
  refine ⟨x,xs,ptMap G.id x,?_⟩
  cases x with
  | point A x p => simp

lemma irred_saturate (hs : IsIrreducible S) :
    IsIrreducible (ptMap G.tgt '' (ptMap G.src ⁻¹' S)) :=
  (h.irred_src hx hs).image _ (continuous_ptMap _).continuousOn

lemma stable_maximal {T : Set X.Pt}
    (ht : ∀ u, ptMap G.src u ∈ T → ptMap G.tgt u ∈ T)
    (hs : Maximal (fun S => S ⊆ T ∧ IsIrreducible S) S)
    (u) (hu : ptMap G.src u ∈ S) : ptMap G.tgt u ∈ S := by
  refine hs.2 ⟨?_,h.irred_saturate hx hs.1.2⟩ ?_ (show ptMap G.tgt u ∈ _ from ⟨u,hu,rfl⟩)
  · rintro _ ⟨a,ha,rfl⟩
    exact ht _ (hs.1.1 ha)
  · intro x hx
    refine ⟨ptMap G.id x, ?_,?_⟩
    · cases x; simpa
    · cases x; simp

lemma stable_component (hs : S ∈ irreducibleComponents X.Pt)
    (u) : ptMap G.src u ∈ S → ptMap G.tgt u ∈ S :=
  h.stable_maximal hx (T := Set.univ) (fun _ _ => trivial)
    ⟨⟨Set.subset_univ _,hs.1⟩,fun _ ht => hs.2 ht.2⟩ u

end Fresh
end GD
end OAI.NumberTheory.Langlands.AG
