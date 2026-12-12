module

public import OAI.NumberTheory.EffectiveVojta.ContactTest
public import OAI.NumberTheory.Transcendence.Arith.Place.Value
import OAI.NumberTheory.EffectiveVojta.PolynomialEncoding

/-!
# Excluding finite places

A list containing a nonzero element of each excluded prime ideal suffices
to skip all the excluded places. One can use ideal generators or the
underlying rational primes. The test may also skip other places.
-/

public section

open OAI.NumberTheory.Transcendence.Arith IsLocalRing

namespace OAI.NumberTheory.EffectiveVojta.ContactCode

variable {k : Type} [Field k] {F : Type} [Field F] {R : ValuationSubring F}

theorem unit_val {a : R} : Unit (· ∈ R) (a : F) ↔ IsUnit a := by
  constructor
  · rintro ⟨hne, _, hi⟩
    exact isUnit_iff_exists_inv.mpr ⟨⟨_, hi⟩, Subtype.ext (mul_inv_cancel₀ hne)⟩
  · intro h
    refine ⟨(h.map R.subtype).ne_zero, a.property, ?_⟩
    obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp h
    have e : (a : F) * b = 1 := congrArg Subtype.val hb
    rw [inv_eq_of_mul_eq_one_right e]
    exact b.property

theorem maximal_val {a : R} : Maximal (· ∈ R) (a : F) ↔ ¬ IsUnit a := by
  rw [Maximal, unit_val, and_iff_right a.property]

theorem maximal_residue {a : R} : Maximal (· ∈ R) (a : F) ↔ residue R a = 0 := by
  rw [maximal_val, residue_eq_zero_iff]
  rfl

variable {C : ContactCode} {α : k} {f : k →+* F}

/-- If the valuation ring contains the image of k, guards always pass. -/
theorem pass_val (h : ∀ x, f x ∈ R) : C.Pass (f α) (· ∈ R) := by
  intro g _
  rw [← Coeff.map_eval]
  by_cases hg : f (g.eval α) = 0
  · exact .inl hg
  · exact .inr ⟨hg, h _, by rw [← map_inv₀]; exact h _⟩

section std

variable [NumberField F] {w : FinPlace F} {a : F}

theorem unit_std : Unit (fun t => w.abv t ≤ 1) a ↔ w.abv a = 1 := by
  constructor
  · rintro ⟨hne, h, hi⟩
    rw [map_inv₀, inv_le_one₀ (w.abv.pos hne)] at hi
    exact h.antisymm hi
  · intro h
    exact ⟨w.abv.pos_iff.mp (by rw [h]; exact zero_lt_one), h.le, by simp [h]⟩

theorem maximal_std : Maximal (fun t => w.abv t ≤ 1) a ↔ w.abv a < 1 := by
  rw [Maximal, unit_std, lt_iff_le_and_ne]

theorem unit_fin : Unit (fun t => w.abv t ≤ 1) a ↔ w.valuation F a = 1 := by
  rw [unit_std]
  simpa [le_antisymm_iff] using and_congr (w.abv_le_iff a 1) (w.abv_le_iff 1 a)

theorem maximal_fin : Maximal (fun t => w.abv t ≤ 1) a ↔ w.valuation F a < 1 := by
  rw [maximal_std]
  simpa using not_congr (w.abv_le_iff 1 a)

/-- Passing all guards implies non-exclusion of the base place. -/
theorem Pass.std [NumberField k] {S : Finset (FinPlace k)}
    (h : C.Pass (f α) (fun t => w.abv t ≤ 1)) (he : C.Omits α S) :
    w.comap f ∉ S := by
  intro hw
  obtain ⟨g, hg, hne, hbad⟩ := he _ hw
  specialize h g hg
  rw [unit_std, ← Coeff.map_eval] at h
  rw [FinPlace.abv_comap] at hbad
  exact hbad (h.resolve_left ((map_ne_zero f).mpr hne))

end std

open scoped NumberField

variable [NumberField k]

/-- `Omits` for the guard list alone. -/
@[expose] def Covers (α : k) (S : Finset (FinPlace k)) (gs : List Coeff) : Prop :=
  ∀ v ∈ S, ∃ g ∈ gs, g.eval α ≠ 0 ∧ v.abv (g.eval α) ≠ 1

variable {S : Finset (FinPlace k)} {gs : List Coeff}

/-- Include ordinary ideal generators for each excluded prime ideal,
coded as elements of the field (as are all coefficients and model-base
scalars in our inputs). Just flatten the lists. -/
theorem covers_of_generators
    (h : ∀ v ∈ S, ∃ T : Set (𝓞 k), Ideal.span T = v.asIdeal ∧
      ∀ t ∈ T, ∃ g ∈ gs, g.eval α = t) : Covers α S gs := by
  intro v hv
  obtain ⟨T, hT, hg⟩ := h v hv
  obtain ⟨t, ht, hne⟩ : ∃ t ∈ T, t ≠ 0 := by
    by_contra! hh
    apply v.ne_bot
    rw [← hT, ← le_bot_iff, Ideal.span_le]
    exact fun t ht => hh t ht
  obtain ⟨g, hmem, he⟩ := hg t ht
  refine ⟨g, hmem, ?_⟩
  rw [he]
  have : t ∈ v.asIdeal := hT ▸ Ideal.subset_span ht
  exact ⟨by exact_mod_cast hne, ((v.abv_lt_one_iff _).mpr this).ne⟩

/-- Alternatively, include the rational primes themselves. -/
theorem covers_of_primes
    (h : ∀ v ∈ S, ∃ g ∈ gs, g.eval α = v.resPrime.val) : Covers α S gs := by
  intro v hv
  obtain ⟨g, hmem, he⟩ := h v hv
  refine ⟨g, hmem, ?_⟩
  rw [he]
  exact ⟨by exact_mod_cast v.resPrime.property.ne_zero, v.abv_resPrime_lt_one.ne⟩

theorem exists_covers (α : k) (S : Finset (FinPlace k)) :
    ∃ gs, Covers α S gs := by
  refine ⟨S.toList.map fun v => [(v.resPrime.val, 1)], covers_of_primes ?_⟩
  intro v hv
  exact ⟨_, List.mem_map.mpr ⟨v, Finset.mem_toList.mpr hv, rfl⟩, by simp [Coeff.eval]⟩

end OAI.NumberTheory.EffectiveVojta.ContactCode
