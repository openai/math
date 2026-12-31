module

public import OAI.NumberTheory.Langlands.PlaceTower
import Mathlib.NumberTheory.NumberField.ClassNumber

/-! Principalization in a finite extension for a family of integral elements. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Pair

open _root_.NumberField
open scoped nonZeroDivisors

variable {E F : GField}

abbrev includeO (h : E ≤ F) : 𝓞 E →+* 𝓞 F := RingOfIntegers.mapRingHom (GField.incl h)

private lemma root (T : PlaceTower) (a : 𝓞 E) {n : ℕ} (hn : 0 < n) :
    ∃ (F : GField) (h : E ≤ F) (b : 𝓞 F), b ^ n = includeO h a := by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (E.emb a) hn
  obtain ⟨k, hk⟩ := T.cofinal E
  obtain ⟨l, y, hy⟩ := T.cover x
  let F := T.K (max k l)
  have h : E ≤ F := hk.trans (T.mono (le_max_left k l))
  let z : F := GField.incl (T.mono (le_max_right k l)) y
  have e : z ^ n = ((includeO h a : 𝓞 F) : F) := by
    apply F.emb.injective
    change _ = F.emb (GField.incl h a)
    rw [map_pow, GField.emb_incl, GField.emb_incl, hy, hx]
  have hz := IsIntegral.of_pow hn (e.symm ▸ (includeO h a).property : IsIntegral ℤ (z ^ n))
  exact ⟨F, h, ⟨z, hz⟩, RingOfIntegers.ext e⟩

private lemma makePrincipal (T : PlaceTower) (I : (Ideal (𝓞 E))⁰) :
    ∃ (F : GField) (h : E ≤ F) (b : 𝓞 F),
      I.val.map (includeO h) = Ideal.span {b} := by
  let n := classNumber E
  have hn : 0 < n := classNumber_pos E
  have p : ClassGroup.mk0 (I ^ n) = 1 := by rw [map_pow]; exact pow_card_eq_one
  obtain ⟨a, ha⟩ := ((ClassGroup.mk0_eq_one_iff (I ^ n).property).mp p).principal
  change I.val ^ n = Ideal.span {a} at ha
  obtain ⟨F, h, b, hb⟩ := root T a hn
  refine ⟨F, h, b, (pow_left_inj hn.ne').mp ?_⟩
  rw [← Ideal.map_pow, ha, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_pow, hb]

lemma primitive (T : PlaceTower) {α : Type} (f : α → 𝓞 E) (hf : ∃ x, f x ≠ 0) :
    ∃ (F : GField) (h : E ≤ F) (b : 𝓞 F) (y : α → 𝓞 F),
      b ≠ 0 ∧ (∀ x, includeO h (f x) = b * y x) ∧ Ideal.span (Set.range y) = ⊤ := by
  let I : Ideal (𝓞 E) := Ideal.span (Set.range f)
  have m x : f x ∈ I := Ideal.subset_span ⟨x, rfl⟩
  obtain ⟨x, hx⟩ := hf
  have nz : I ≠ 0 := fun hn => hx (show f x ∈ (0 : Ideal (𝓞 E)) from hn ▸ m x)
  obtain ⟨F, h, b, hb⟩ := makePrincipal T ⟨I, mem_nonZeroDivisors_iff_ne_zero.mpr nz⟩
  change I.map _ = _ at hb
  have m' x : b ∣ includeO h (f x) := by
    apply Ideal.mem_span_singleton.mp
    rw [← hb]
    exact Ideal.mem_map_of_mem _ (m x)
  choose y hy using m'
  have b0 : b ≠ 0 := by
    intro hz
    apply hx
    refine RingOfIntegers.ext ((GField.incl h).injective ?_)
    change ((includeO h (f x) : 𝓞 F) : F) = GField.incl h 0
    rw [hy, hz, zero_mul, map_zero]
    rfl
  refine ⟨F, h, b, y, b0, hy, ?_⟩
  have le : I.map (includeO h) ≤ Ideal.span {b} * Ideal.span (Set.range y) := by
    apply Ideal.map_le_iff_le_comap.mpr
    apply Ideal.span_le.mpr
    rintro _ ⟨a, rfl⟩
    exact Ideal.mem_span_singleton_mul.mpr ⟨_, Ideal.subset_span ⟨a, rfl⟩, (hy a).symm⟩
  rw [hb] at le
  obtain ⟨z, hz, e⟩ := Ideal.mem_span_singleton_mul.mp (le (Ideal.subset_span rfl))
  have : z = 1 := mul_left_cancel₀ b0 (by rwa [mul_one])
  exact (Ideal.eq_top_iff_one _).mpr (this ▸ hz)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Pair
