module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Mass
public import OAI.NumberTheory.BirchSwinnertonDyer.Unary

/-! Real-width flexibility. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole

instance : Rect.Flexible Pole where
  fresh p hp w hw := by
    let : Infinite (Place ℚ) :=
      Infinite.of_injective (fun q : Nat.Primes => (Place.finite (ratPlace q))) (by
        intro _ _ h; exact Place.finite.inj h)
    obtain ⟨v,hv⟩ := p.finite_baseSupport.exists_notMem
    refine ⟨w • atBase v, smul_nonneg hw (atBase_nonneg v), by simp, ?_⟩
    rw [← apart_iff hp (smul_nonneg hw (atBase_nonneg v))]
    rintro (x|z)
    · by_cases h : x.base = v
      · left; by_contra! ne
        exact hv (h ▸ mem_baseSupport ne)
      · right; simp [atBase_inl,h]
    · simp

instance : Rect.Fine Pole where
  cut p hp w hw le := by
    rcases eq_or_lt_of_le hw with h | h
    · exact ⟨0, le_rfl, by simp [← h], hp⟩
    have h' : 0 < p.width := h.trans_le le
    exact ⟨(w / p.width) • p, smul_nonneg (div_nonneg hw h'.le) hp,
      by rw [mass_eq_width, width_smul, div_mul_cancel₀ _ h'.ne'],
      smul_le_of_le_one_left hp ((div_le_one h').mpr le)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole
