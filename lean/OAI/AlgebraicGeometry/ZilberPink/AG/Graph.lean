module

public import OAI.AlgebraicGeometry.ZilberPink.AG.FiberUpper
public import OAI.AlgebraicGeometry.ZilberPink.AG.ZProd

/-!
# Dimension bounds via graphs
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

variable {X Y : Type} [Var X] [Var Y] {s u : Set X} {f : X → Y}

lemma dimZ_graphOn (hf : ZK (u.graphOn f)) (hs : s ⊆ u) :
    dimZ (s.graphOn f) = dimZ s := by
  rw [← morph_fst.dimZ_image_injOn (s := s.graphOn f) hf fst_injOn_graph (image_mono hs), image_fst_graphOn]

lemma dimZ_image_le_of_graph (hf : ZK (u.graphOn f)) (hs : s ⊆ u) :
    dimZ (f '' s) ≤ dimZ s := by
  rw [← dimZ_graphOn hf hs, ← image_snd_graphOn]
  exact dimZ_image_le morph_snd _

lemma dimZ_le_add_of_graph {n : ℕ} (hf : ZK (u.graphOn f)) (hs : s ⊆ u)
    (h : ∀ y ∈ f '' s, dimZ (u ∩ f ⁻¹' {y}) ≤ n) :
    dimZ s ≤ dimZ (f '' s) + n := by
  rw [← dimZ_graphOn hf hs, ← image_snd_graphOn]
  refine morph_snd.dimZ_le_add hf (image_mono hs) ?_
  rw [image_snd_graphOn]
  intro y hy
  refine (dimZ_mono ?_).trans ((dimZ_graphOn hf inter_subset_left).le.trans (h y hy))
  rintro _ ⟨⟨x,k,rfl⟩,e⟩; exact ⟨x,⟨k,e⟩,rfl⟩

lemma dimZ_image_of_graph (hf : ZK (u.graphOn f)) (hi : InjOn f u) (hs : s ⊆ u) :
    dimZ (f '' s) = dimZ s := by
  rw [← dimZ_graphOn hf hs, ← image_snd_graphOn]
  refine morph_snd.dimZ_image_injOn hf ?_ (image_mono hs)
  rintro _ ⟨x,k,rfl⟩ _ ⟨y,l,rfl⟩ e
  rw [hi k l e]

end OAI.AlgebraicGeometry.ZilberPink.AG
