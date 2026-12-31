module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Foundry

/-!
# Overlaying relative modifications
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace Section

lemma Near.of_smul {D : DivSys} {d : D} {M : Type} [Lattice M] [Twists M D]
    {x y : M} {c : ℝ} (hc : 0 ≤ c) (h : Near (c • d) x y) : Near d x y := by
  obtain ⟨⟨a,ha,hxy⟩,⟨b,hb,hyx⟩⟩ := h
  rw [smul_smul] at hxy hyx
  exact ⟨⟨a*c,mul_nonneg ha hc,hxy⟩,⟨b*c,mul_nonneg hb hc,hyx⟩⟩

end Section

namespace SR.Foundry

open Analysis.Langlands

open Section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} {L : Bool → Lottery}
  {S : Foundry F L}
  {f : Age G} {M : F.Model}

lemma Valid.wall_separate (h : S.Valid) (hf : 0 ≤ f) (k) :
    B.rel f ⊓ S.wall k = 0 := by
  apply le_antisymm _ (le_inf (by simpa using hf) (h.wall_nonneg k))
  rw [B.le_iff]
  constructor
  · simp only [map_inf, map_zero, h.wall_age]
    exact inf_le_right
  · intro i
    simp only [map_inf, map_zero, Surface.side_rel]
    exact inf_le_left

lemma Valid.glue_overlay (h : S.Valid) (hf : 0 ≤ f) (hm : Modifies f M) (k) :
    Glue (B.rel f) (S.wall k) M (S.base.model k) ((S.overlay f M).model k) :=
  hm.near.glue_spec (h.near k) (by simpa using hf) (h.wall_nonneg k)

lemma Valid.overlay_of_glue (h : S.Valid) (hf : 0 ≤ f) {T : Slate F L}
    (g : ∀ k, Glue (B.rel f) (S.wall k) M (S.base.model k) (T.model k)) :
    S.overlay f M = T := by
  exact congrArg Slate.mk (funext fun k => (g k).eq (h.wall_separate hf k))

end SR.Foundry
end OAI.NumberTheory.Langlands.BlochKato
