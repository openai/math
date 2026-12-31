module

public import OAI.NumberTheory.Langlands.AF.ResolveDefs
public import OAI.NumberTheory.Langlands.AF.ExtendsNaturals.Naturals
import OAI.NumberTheory.Langlands.AF.Resolves.Lift
import OAI.NumberTheory.Langlands.AFExact

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

namespace AF.Resolves

variable {C D E : Ac} [Abel D] [Abel E]
variable {i : AF C D} (hi : i.Resolves) {F G : AF D E}
include hi

theorem ext_AT (hF : F.RightExact) (a b : AT F G)
    (h : ∀ X, a.app (i X) = b.app (i X)) : a = b := by
  ext Y
  obtain ⟨_, p, hp⟩ := hi.cover Y
  apply (hF.map_epic hp).cancel.mp
  rw [a.natural, b.natural, h]

theorem lift_AT (hF : F.RightExact) (a : AT (i.seq F) (i.seq G)) :
    ∃ b : AT F G, ∀ X, b.app (i X) = a.app X := by
  have hn {A B} (f : Mor A B) :
      F.map (i.map f) ≫ₐ a.app B = a.app A ≫ₐ G.map (i.map f) := a.natural f
  have hex (Y) : ∃ t : Mor (F Y) (G Y), ∀ A (q : Mor (i A) Y),
      F.map q ≫ₐ t = a.app A ≫ₐ G.map q := by
    obtain ⟨B, p, hp⟩ := hi.cover Y
    obtain ⟨_, k, hk⟩ := hi.present hp
    obtain ⟨he, he'⟩ := hF hk.exact hp
    refine ⟨he.desc he' (a.app B ≫ₐ G.map p) (by
      rw [← Mor.seq_assoc, hn, Mor.seq_assoc, ← G.map_seq,
        hk.exact.seq_eq_zero, map_zero, Mor.seq_zero]), ?_⟩
    intro A q
    obtain ⟨_, d, g, hd, hg⟩ := hi.refine hp q
    apply (hF.map_epic hd).cancel.mp
    conv_rhs => rw [← Mor.seq_assoc, hn, Mor.seq_assoc, ← G.map_seq]
    rw [← Mor.seq_assoc, ← F.map_seq, ← hg, F.map_seq, Mor.seq_assoc, ExactA.seq_desc,
      ← Mor.seq_assoc, hn, Mor.seq_assoc, ← G.map_seq]
  choose t ht using hex
  refine ⟨⟨t, ?_⟩, fun X => ?_⟩
  · intro Y _ f
    obtain ⟨_, p, hp⟩ := hi.cover Y
    apply (hF.map_epic hp).cancel.mp
    conv_rhs => rw [← Mor.seq_assoc, ht, Mor.seq_assoc]
    rw [← Mor.seq_assoc, ← F.map_seq, ht, G.map_seq]
  · simpa using ht (i X) X (aid (i X))

theorem naturals (E : Ac) [Abel E] : i.ExtendsNaturals (E := E) RightExact where
  ext _ _ hf _ := hi.ext_AT hf
  lift _ _ hf _ := hi.lift_AT hf

end AF.Resolves
end OAI.NumberTheory.Langlands
