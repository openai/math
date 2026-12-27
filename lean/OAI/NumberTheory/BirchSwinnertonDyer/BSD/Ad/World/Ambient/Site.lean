module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Station
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Ambient.ApiAmbient

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

/-!
# Stability of the Pad locus
-/

open CAT Set

namespace World.Ambient

variable {S : World} {I : Span} {α β : Type} [Finite α] [Finite β]

lemma site_stable_Impl : W.Stable (site S I α) := by
  apply W.Stable.closure_of_solve
  · constructor
    rintro t ht x y ⟨hx,K,c,w⟩ ⟨hy,L,d,u⟩
    have h := ((indoor_cool_stable (max K L) 0).inter (warm_stable (max K L) 0)).mix.mix_mem
      (x := x) (y := y) ht
      ⟨⟨hx,c.mono (le_max_left ..) le_rfl⟩, w.mono (le_max_left ..) le_rfl⟩
      ⟨⟨hy,d.mono (le_max_right ..) le_rfl⟩, u.mono (le_max_right ..) le_rfl⟩
    exact ⟨h.1.1,_,h.1.2,h.2⟩
  · intro _ _ _ _ _ _ _ _ _ H x hx z
    choose k c w using fun i => (hx i).2
    obtain ⟨K,g⟩ := Finite.exists_le k
    have h := ((indoor_cool_stable K 0).inter (warm_stable K 0)).solve_mem H (x:=x)
      (fun i => ⟨⟨(hx i).1,(c i).mono (g _) le_rfl⟩, (w i).mono (g _) le_rfl⟩) z
    exact mem_site h.1.1 h.1.2 h.2

lemma empty_mem_site_Impl : ∀ [IsEmpty α] (x : S.Ambient I α), x ∈ site S I α :=
  fun x => mem_site (indoor_empty x) (cool_empty x 0 0) (warm_empty x 0 0)

lemma perm_site_Impl : ∀ (e : α ≃ β) {x}, x ∈ site S I α →
    x.perm e ∈ site S I β := by
  intro e
  apply MapsTo.closure _ (isometry_perm e).continuous
  rintro x ⟨hx,K,c,w⟩
  exact ⟨hx.perm e,K,c.perm e,w.perm e⟩

lemma ten_site_Impl : ∀ {x y}, x ∈ site S I α → y ∈ site S I β →
    x.ten y ∈ site S I (α ⊕ β) := by
  suffices MapsTo (fun p => p.1.ten p.2) (site S I α ×ˢ site S I β) (site S I (α ⊕ β)) from
    fun {x y} hx hy => this (x := (x,y)) ⟨hx,hy⟩
  unfold site
  rw [← closure_prod_eq]
  apply MapsTo.closure _ isTensor.continuous
  rintro ⟨x,y⟩ ⟨⟨hx,K,c,w⟩,⟨hy,L,d,u⟩⟩
  exact ⟨hx.ten hy,max K L,
    (c.mono (le_max_left ..) le_rfl).ten (d.mono (le_max_right ..) le_rfl),
    (w.mono (le_max_left ..) le_rfl).ten (u.mono (le_max_right ..) le_rfl)⟩

lemma head_site_Impl : ∀ {x}, x ∈ site S I (α ⊕ β) → x.head ∈ site S I α := by
  apply MapsTo.closure _ lipschitz_head.continuous
  rintro x ⟨hx,K,c,w⟩
  obtain ⟨L,h⟩ := grade_rate α β K
  exact ⟨hx.head,L,((h hx).1 c).1,((h hx).2 w).1⟩

lemma tail_site_Impl : ∀ {x}, x ∈ site S I (α ⊕ β) → x.tail ∈ site S I β := by
  apply MapsTo.closure _ lipschitz_tail.continuous
  rintro x ⟨hx,K,c,w⟩
  obtain ⟨L,h⟩ := grade_rate α β K
  exact ⟨hx.tail,L,((h hx).1 c).2,((h hx).2 w).2⟩

end World.Ambient
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
