module

public import OAI.NumberTheory.Langlands.AF.Faithful.AFFullSub
public import OAI.NumberTheory.Langlands.AFBasic
public import OAI.NumberTheory.Langlands.EquivBasic

/-!
# Saturated embeddings

Exact fully faithful with all subobjects borne out.
-/

public section

namespace OAI.NumberTheory.Langlands.AF

open scoped Ac

variable {A B C : Ac} [Abel A] [Abel B] [Abel C]

structure SaturatedEmbedding (F : AF A B) : Prop where
  exact : F.Exact
  faithful : F.Faithful
  sub_surj : ∀ X, Function.Surjective (F.sub (X := X))

namespace SaturatedEmbedding

variable {F : AF A B} {G : AF B C}

theorem full (h : F.SaturatedEmbedding) : F.Full :=
  h.faithful.full_of_sub_surjective h.sub_surj

theorem seq (h : F.SaturatedEmbedding) (k : G.SaturatedEmbedding) :
    (F.seq G).SaturatedEmbedding where
  exact := h.exact.seq k.exact
  faithful := h.faithful.seq k.faithful
  sub_surj X S := by
    obtain ⟨T, hT⟩ := k.sub_surj (F X) S
    obtain ⟨V, rfl⟩ := h.sub_surj X T
    exact ⟨V, (h.exact.seq_sub ..).trans hT⟩


theorem of_seq (h : (F.seq G).SaturatedEmbedding) (k : G.Faithful) :
    F.SaturatedEmbedding where
  exact := h.exact.of_seq k
  faithful := h.faithful.of_seq
  sub_surj X S := by
    obtain ⟨T, hT⟩ := h.sub_surj X (G.sub S)
    exact ⟨T, k.sub_injective (((h.exact.of_seq k).seq_sub ..).symm.trans hT)⟩

theorem of_iso (h : F.SaturatedEmbedding) {F' : AF A B} (e : AI F F') :
    F'.SaturatedEmbedding where
  exact := h.exact.of_iso e
  faithful := h.faithful.of_iso e
  sub_surj X S := by
    obtain ⟨T, hT⟩ := h.sub_surj X ((e.app X).hom.pull S)
    refine ⟨T, ?_⟩
    rw [← e.push_sub, hT, (e.app X).hom_epic.push_pull]

theorem closed_sub (h : F.SaturatedEmbedding) {X : A} {Y : B}
    {i : Mor Y (F X)} (hi : i.Monic) :
    ∃ Z, Nonempty (IsoA (F Z) Y) := by
  obtain ⟨T, hT⟩ := h.sub_surj X i.range
  exact ⟨T.obj, ⟨(h.exact.map_monic T.incl_monic).iso hi hT⟩⟩

theorem closed_quot (h : F.SaturatedEmbedding) {X : A} {Y : B}
    {p : Mor (F X) Y} (hp : p.Epic) :
    ∃ Z, Nonempty (IsoA (F Z) Y) := by
  obtain ⟨T, hT⟩ := h.sub_surj X p.ker
  have s := h.exact T.short
  exact ⟨T.quot, ⟨s.epic.iso hp (s.exact.range.symm.trans hT)⟩⟩


theorem of_closed_sub (he : F.Exact) (hf : F.Full) (hh : F.Faithful)
    (hc : ∀ {X Y} (i : Mor Y (F X)), i.Monic → ∃ Z, Nonempty (IsoA (F Z) Y)) :
    F.SaturatedEmbedding where
  exact := he
  faithful := hh
  sub_surj X S := by
    obtain ⟨Z, ⟨e⟩⟩ := hc _ S.incl_monic
    obtain ⟨g, hg⟩ := hf (e.hom ≫ₐ S.incl)
    refine ⟨g.range, ?_⟩
    rw [he.sub_range, hg, e.hom_epic.range_seq, Sb.range_incl]

omit [Abel A] in
theorem lift {H : AF A C} (k : G.SaturatedEmbedding)
    (h : ∀ X, ∃ Y, Nonempty (IsoA (G Y) (H X))) :
    ∃ F : AF A B, Nonempty (AI (F.seq G) H) := by
  choose s e using h
  exact ⟨_, ⟨k.full.liftIso k.faithful H s (fun X ↦ (e X).some)⟩⟩

end SaturatedEmbedding
end OAI.NumberTheory.Langlands.AF
