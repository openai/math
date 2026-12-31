module

public import OAI.NumberTheory.Langlands.ExReg
import OAI.NumberTheory.Langlands.SbFactor

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

namespace AF.Resolves

variable {C D : Ac} [Abel D] {i : AF C D} (hi : i.Resolves)
variable {A B E : C} {f : Mor A B} {g : Mor B E}
include hi

theorem isMono_iff : f.IsMono ↔ (i.map f).Monic := by
  constructor
  · intro h
    apply (i.map f).exact_ker.monic_iff.mpr
    obtain ⟨Z, p, hp⟩ := hi.cover (i.map f).ker.obj
    obtain ⟨a, ha⟩ := hi.full (p ≫ₐ (i.map f).ker.incl)
    have hz : a = 0 := h (hi.faithful (by rw [map_seq, ha, Mor.seq_assoc, Mor.ker_incl_seq]; simp))
    apply hp.cancel.mp
    simp [← ha, hz]
  · intro h Z a ha
    exact hi.faithful (h.cancel.mp (by simp [← map_seq, ha]))

theorem isKer_iff : IsKer f g ↔ (i.map f).Monic ∧ ExactA (i.map f) (i.map g) := by
  constructor
  · intro h
    refine ⟨hi.isMono_iff.mp h.mono, ?_⟩
    obtain ⟨Z, p, hp⟩ := hi.cover (i.map g).ker.obj
    obtain ⟨a, ha⟩ := hi.full (p ≫ₐ (i.map g).ker.incl)
    obtain ⟨b, rfl⟩ := h.lift a (hi.faithful (by
      rw [map_seq, ha, Mor.seq_assoc, Mor.ker_incl_seq]; simp))
    intro y
    constructor
    · intro hy
      obtain ⟨x, rfl⟩ := ((ExactA.epi_seq hp).mpr (i.map g).exact_ker).exists_of_eq_zero hy
      exact ⟨i.map b x, by rw [← ha, map_seq, Mor.seq_apply]⟩
    · rintro ⟨x, rfl⟩
      rw [← Mor.seq_apply, ← map_seq, h.zero]; simp
  · rintro ⟨hm, he⟩
    refine ⟨hi.isMono_iff.mpr hm, hi.faithful (by rw [map_seq, he.seq_eq_zero, map_zero]), ?_⟩
    intro Z p hp
    obtain ⟨s, hs⟩ := hi.full (he.lift hm (i.map p) (by rw [← map_seq, hp, map_zero]))
    exact ⟨s, hi.faithful (by simp [hs])⟩

end AF.Resolves
end OAI.NumberTheory.Langlands
