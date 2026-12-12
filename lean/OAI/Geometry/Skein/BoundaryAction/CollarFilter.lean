import OAI.Geometry.Manifold.CollaredManifolds

/-!
The inward filter records germs near the boundary of a collar.
-/

namespace OAI.Geometry.Skein.BoundaryAction

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting
open Function Set Filter _root_.Topology

/-- Localizability of eventual facts to germs. -/
def OpenBasis {X : Type} [TopologicalSpace X] (F : Filter X) : Prop :=
  ∀ ⦃p : X → Prop⦄, (∀ᶠ x in F, p x) → ∀ᶠ x in F, ∀ᶠ y in 𝓝 x, p y

section Crisp
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

lemma openBasis_nhds (x : X) : OpenBasis (𝓝 x) := fun _ => Eventually.eventually_nhds

lemma OpenBasis.prod {F : Filter X} {G : Filter Y} (hF : OpenBasis F) (hG : OpenBasis G) :
    OpenBasis (F ×ˢ G) := by
  intro p h
  obtain ⟨s, hs, t, ht, sub⟩ := mem_prod_iff.mp h
  filter_upwards [tendsto_fst.eventually (hF hs), tendsto_snd.eventually (hG ht)] with z h₁ h₂
  rw [nhds_prod_eq]
  exact mem_prod_iff.mpr ⟨s, h₁, t, h₂, sub⟩

end Crisp

section Frost

/-- Tiny positive depth. -/
abbrev inwardGerm : Filter OpenUnit := atBot

scoped instance : Nonempty OpenUnit := ⟨⟨1/2,by norm_num⟩⟩

lemma inwardGerm_iff {p : OpenUnit → Prop} :
    (∀ᶠ t in inwardGerm, p t) ↔ ∃ d, ∀ t, t < d → p t := by
  constructor
  · intro h
    obtain ⟨d, hd⟩ := eventually_atBot.mp h
    exact ⟨d, fun t h => hd t h.le⟩
  · rintro ⟨d, hd⟩
    exact (eventually_lt_atBot d).mono hd

lemma inwardGerm_down {p : OpenUnit → Prop} (h : ∀ᶠ t in inwardGerm, p t) :
    ∀ᶠ d in inwardGerm, ∀ t ≤ d, p t := by
  obtain ⟨d, hd⟩ := eventually_atBot.mp h
  exact eventually_atBot.mpr ⟨d, fun _ h _ hh => hd _ (hh.trans h)⟩

lemma openBasis_inwardGerm : OpenBasis inwardGerm := by
  intro p h
  obtain ⟨d, hd⟩ := inwardGerm_iff.mp h
  exact (eventually_lt_atBot d).mono fun _ ht => (eventually_lt_nhds ht).mono hd

lemma inwardGerm_Hjoin : Tendsto toHalf inwardGerm (𝓝 0) := by
  rw [tendsto_order]
  refine ⟨fun a h => (not_lt_of_ge a.2.1 h).elim, fun a h => ?_⟩
  exact eventually_lt_atBot (⟨a.val, h, a.2.2⟩ : OpenUnit)

lemma inwardGerm_val : Tendsto (fun t => t.val) inwardGerm (𝓝 (0 : ℝ)) :=
  continuous_subtype_val.continuousAt.tendsto.comp inwardGerm_Hjoin

lemma tendsto_inwardGerm_iff {X : Type} {F : Filter X} {f : X → OpenUnit} :
    Tendsto f F inwardGerm ↔ Tendsto (fun x => (f x).val) F (𝓝 (0 : ℝ)) := by
  refine ⟨fun h => inwardGerm_val.comp h, fun h => tendsto_atBot.mpr ?_⟩
  intro d
  exact h.eventually (eventually_le_nhds d.2.1)

lemma inwardGerm_pos : Tendsto posBand inwardGerm (𝓝 0) :=
  Band.closed_pos.continuous.continuousAt.tendsto.comp inwardGerm_Hjoin

end Frost

variable {X Y : Type} {F : Filter Y} {p : X × Y → Prop}

variable [TopologicalSpace X]

lemma tube {K : Set X} (hK : IsCompact K)
    (h : ∀ x ∈ K, ∀ᶠ z in 𝓝 x ×ˢ F, p z) :
    ∀ᶠ y in F, ∀ x ∈ K, p (x, y) := by
  have e : ∀ x ∈ K, ∃ s ∈ 𝓝 x, ∀ᶠ y in F, ∀ u ∈ s, p (u, y) := by
    intro x hx
    obtain ⟨s, hs, t, ht, h⟩ := mem_prod_iff.mp (h x hx)
    exact ⟨s, hs, Eventually.mono ht fun y hy u hu => h ⟨hu, hy⟩⟩
  choose! s hs he using e
  obtain ⟨t, ht, cover⟩ := hK.elim_nhds_subcover s hs
  have : ∀ᶠ y in F, ∀ x ∈ t, ∀ u ∈ s x, p (u, y) :=
    (eventually_all_finset _).mpr fun x hx => he x (ht x hx)
  refine this.mono fun y hy x hx => ?_
  obtain ⟨u, hu, hx⟩ := mem_iUnion₂.mp (cover hx)
  exact hy u hu x hx

lemma tube_univ [CompactSpace X]
    (h : ∀ x : X, ∀ᶠ z in 𝓝 x ×ˢ F, p z) :
    ∀ᶠ y in F, ∀ x, p (x, y) :=
  (tube isCompact_univ fun x _ => h x).mono fun _ e x => e x trivial

end

end OAI.Geometry.Skein.BoundaryAction
