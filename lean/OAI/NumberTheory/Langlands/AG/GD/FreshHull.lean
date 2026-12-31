module

public import OAI.NumberTheory.Langlands.AG.GD.TileRestriction
public import OAI.NumberTheory.Langlands.AG.GD.Fresh
import OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.PointPullback

/-!
# Stable hulls and irreducibility with open actions
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG.GD

open Langlands

open Set Function Filter _root_.CategoryTheory Space

variable {k : Type} [Field k] {X Y : Space k} {G : GD X} {H : GD Y}

variable {S : Set X.Pt}

def orbitSat (G : GD X) (S : Set X.Pt) : Set X.Pt :=
  ptMap G.tgt '' (ptMap G.src ⁻¹' S)

lemma stable_of_forward (h : ∀ p, ptMap G.src p ∈ S → ptMap G.tgt p ∈ S) :
    G.Stable S := by
  intro p
  refine ⟨h _, ?_⟩
  have := h (ptMap G.inv p)
  cases p; simpa

lemma subset_orbitSat (G : GD X) : S ⊆ G.orbitSat S := by
  intro p hp
  refine ⟨ptMap G.id p, ?_, ?_⟩
  · cases p; simpa
  · cases p; simp

lemma stable_orbitSat (G : GD X) (S : Set X.Pt) : G.Stable (G.orbitSat S) := by
  apply stable_of_forward
  rintro p ⟨q, hq, e⟩
  obtain ⟨r, rfl, rfl⟩ := (pb.isPullback _ _).exists_pt q p e
  cases r with
  | point A x P =>
    refine ⟨point (G.comp x.val.1 x.val.2 x.property) P, ?_, ?_⟩
    · rw [mem_preimage, ptMap_point, G.src_comp]
      exact hq
    · rw [ptMap_point, G.tgt_comp]
      rfl

lemma orbitSat_subset_hull (G : GD X) : G.orbitSat S ⊆ G.hull S := by
  rintro _ ⟨p, hp, rfl⟩
  exact (G.stable_hull S p).mp (G.subset_hull hp)

lemma Stable.closure (h : G.Stable S) (ho : IsOpenMap (ptMap G.src)) :
    G.Stable (closure S) := by
  apply stable_of_forward
  intro p hp
  have hm : MapsTo (ptMap G.tgt) (ptMap G.src ⁻¹' S) S := fun a => (h a).mp
  apply hm.closure (continuous_ptMap _)
  exact ho.preimage_closure_subset_closure_preimage hp

lemma hull_eq (ho : IsOpenMap (ptMap G.src)) : G.hull S = closure (G.orbitSat S) :=
  le_antisymm
    (hull_min (G.subset_orbitSat.trans subset_closure) isClosed_closure
      ((G.stable_orbitSat _).closure ho))
    (closure_minimal (G.orbitSat_subset_hull) (G.isClosed_hull S))

lemma Fresh.irred_hull (h : G.Fresh) (hx : Charted X) (hs : IsIrreducible S) :
    IsIrreducible (G.hull S) := by
  rw [hull_eq (h.toAiry.arr hx).2]
  exact (h.irred_saturate hx hs).closure

lemma Stable.hull_eq (h : G.Stable S) (ho : IsOpenMap (ptMap G.src)) :
    G.hull S = _root_.closure S :=
  le_antisymm (hull_min subset_closure isClosed_closure (h.closure ho))
    (closure_minimal (G.subset_hull) (G.isClosed_hull S))

lemma Fresh.irreducibleSpace (h : G.Fresh) (hx : Charted X) {x}
    (hp : G.PrincipalPoint x) : IrreducibleSpace X.Pt := by
  rw [irreducibleSpace_def, Set.top_eq_univ, ← (principalPoint_iff _).mp hp]
  exact h.irred_hull hx isIrreducible_singleton

lemma Airy.tileBase [ChartedAPI k] (h : G.Airy) (hx : Charted X) : G.TileBase :=
  GD.tileBase hx (h.arr hx).1

variable {f : Y ⟶ X}

lemma Airy.cart (h : G.Airy) (F : Map H G f) (hc : F.Cart) : H.Airy where
  base sq := h.base (sq.paste_horiz hc.sq)

lemma Fresh.cart (h : G.Fresh) (F : Map H G f) (hc : F.Cart) : H.Fresh where
  toAiry := h.toAiry.cart F hc
  fiber sq := h.fiber (sq.paste_horiz hc.sq)

lemma Fresh.red [ChartedAPI k] (h : G.Fresh) (hx : Charted X)
    (hs : G.Stable S) (hl : IsLocallyClosed S) : (G.red S).Fresh :=
  h.cart _ ((h.toAiry.tileBase hx).cart_red hs hl)

end OAI.NumberTheory.Langlands.AG.GD
