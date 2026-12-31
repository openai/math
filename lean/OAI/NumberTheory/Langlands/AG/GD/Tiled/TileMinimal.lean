module

public import OAI.NumberTheory.Langlands.AG.GD.TileAPI

/-!
# Tiles on minimal closed orbits
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG.GD

open LinearAlgebra.Langlands

open Set Function Filter _root_.CategoryTheory Space

variable {k : Type} [Field k] {X : Space k} {G : GD X}

lemma Tiled.zero_of_principal (h : G.Tiled) (hp : ∀ x, G.PrincipalPoint x) : G.Tile 0 where
  rational := EPicR.Shade.zero.rational
  test {Y H f} F hc hy hf y py := by
    obtain ⟨_, ht⟩ := h
    obtain ⟨U, hu, hU⟩ := ht.test F hc hy hf y py
    have all (z : Y.Pt) : H.PrincipalPoint z :=
      hc.principal_closed hf (by rw [(principalPoint_iff _).mp (hp _)]; exact subset_univ _)
    have : U = univ :=
      eq_univ_of_forall fun z => (all z).mem_of_isOpen hU.stable hU.isOpen ⟨_,hu⟩
    subst U
    exact ⟨univ, hu, by rw [map_zero]; exact ⟨.zero, hU.quasi, hU.rich⟩⟩

lemma Tiled.weak_of_principal [TileAPI k] (h : G.Tiled) (hb : G.TileBase)
    (hp : ∀ x, G.PrincipalPoint x) (r : EPicR G) : r ∈ G.weak := by
  obtain ⟨_, _, hr⟩ := PointedCone.mem_algInterior.mp ((h.zero_of_principal hp).positive hb) r
  rwa [smul_zero, zero_add] at hr

lemma Tiled.weakAt_minimal [ChartedAPI k] [TileAPI k] (h : G.Tiled) (hb : G.TileBase)
    {x : X.Pt} (hm : ∀ y ∈ G.hull {x}, x ∈ G.hull {y})
    (r : EPicR G) : r ∈ G.weakAt x := by
  have hs := G.stable_hull {x}
  have hc := G.isClosed_hull {x}
  obtain ⟨u, eu, _⟩ := hb.hull_point x
  rw [← eu, ← weakAt_red_iff hs hc]
  refine mem_weak_iff.mp ((h.red hb hs hc).weak_of_principal
    (hb.red hs hc.isLocallyClosed) ?_ _) u
  intro z
  apply (hb.cart_red hs hc.isLocallyClosed).principal_closed (hb.obj.red_closed hc)
  rw [range_red]
  exact hull_min (singleton_subset_iff.mpr (hm _ (by
    simpa only [range_red] using mem_range_self (f := ptMap (X.red _).ι) z)))
    (G.isClosed_hull _) (G.stable_hull _)

end OAI.NumberTheory.Langlands.AG.GD
