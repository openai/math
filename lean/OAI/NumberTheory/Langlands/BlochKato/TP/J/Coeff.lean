module

public import OAI.NumberTheory.Langlands.ED.Torsion.Period
public import OAI.NumberTheory.Langlands.BlochKato.TP.J

/-!
# The finite alphabet `J M` of elliptic coefficients
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open ED ED.Torsion

namespace J

def pair (M : ℕ) : GaussianInt →+ J M where
  toFun z := (z.re, z.im)
  map_zero' := by ext <;> simp
  map_add' := by intros; ext <;> simp

lemma pair_mk (M : ℕ) (a b : ℤ) : pair M ⟨a, b⟩ = ((a : ZMod M), (b : ZMod M)) := rfl

lemma pair_surjective (M : ℕ) : Function.Surjective (pair M) := by
  rintro ⟨x, y⟩
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
  obtain ⟨b, rfl⟩ := ZMod.intCast_surjective y
  exact ⟨⟨a, b⟩, rfl⟩

lemma pair_eq_zero_iff (M : ℕ) (z : GaussianInt) :
    pair M z = 0 ↔ ∃ w, z = M • w := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z.re M).mp (congrArg Prod.fst h)
    obtain ⟨b, hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z.im M).mp (congrArg Prod.snd h)
    exact ⟨⟨a, b⟩, by ext <;> simp [ha, hb, nsmul_eq_mul]⟩
  · rintro ⟨w, rfl⟩
    rw [map_nsmul, killed]

lemma exists_into (M : ℕ) :
    ∃ f : J M →+ DeckMod, ∀ z, f (pair M z) = red (GaussRat.ofInt z / M) := by
  let g : GaussianInt →+ DeckMod :=
    { toFun := fun z => red (GaussRat.ofInt z / M)
      map_add' := by intros; simp [add_div]
      map_zero' := by simp }
  have hk : (pair M).ker ≤ g.ker := by
    intro z hz
    obtain ⟨w, rfl⟩ := (pair_eq_zero_iff M z).mp hz
    change red (GaussRat.ofInt (M • w) / M) = 0
    by_cases h : M = 0
    · simp [h]
    rw [map_nsmul, nsmul_eq_mul, mul_div_cancel_left₀ _ (by exact_mod_cast h)]
    simp
  obtain ⟨s, hs⟩ := (pair_surjective M).hasRightInverse
  exact ⟨(pair M).liftOfRightInverse s hs ⟨g, hk⟩,
    (pair M).liftOfRightInverse_comp_apply s hs ⟨g, hk⟩⟩

/-- Standard identification of `J M` with M-torsion in `DeckMod` (dummy for M=0). -/
def into (M : ℕ) : J M →+ DeckMod :=
  (exists_into M).choose

@[simp] lemma into_pair (M : ℕ) (z : GaussianInt) :
    into M (pair M z) = red (GaussRat.ofInt z / M) :=
  (exists_into M).choose_spec z

lemma into_injective (M : ℕ) [NeZero M] : Function.Injective (into M) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  obtain ⟨z, rfl⟩ := pair_surjective M x
  rw [into_pair, red_eq_zero] at hx
  obtain ⟨w, hw⟩ := hx
  refine (pair_eq_zero_iff M z).mpr ⟨w, GaussRat.ofInt_injective ?_⟩
  rw [map_nsmul, nsmul_eq_mul, hw, mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne M)]

lemma mem_range_into (M : ℕ) [NeZero M] (x : DeckMod) :
    x ∈ (into M).range ↔ M • x = 0 := by
  constructor
  · rintro ⟨y, rfl⟩
    rw [← map_nsmul, killed, map_zero]
  · intro hx
    obtain ⟨y, rfl⟩ := red_surjective x
    rw [← map_nsmul, red_eq_zero, nsmul_eq_mul] at hx
    obtain ⟨z, hz⟩ := hx
    exact ⟨pair M z, by rw [into_pair, hz, mul_div_cancel_left₀ _ (by
      exact_mod_cast NeZero.ne M)]⟩

lemma mem_range_into_of_killed {M : ℕ} [NeZero M] {x : DeckMod} (hx : M • x = 0) :
    x ∈ (into M).range :=
  (mem_range_into ..).mpr hx

end J
end OAI.NumberTheory.Langlands.BlochKato.TP
