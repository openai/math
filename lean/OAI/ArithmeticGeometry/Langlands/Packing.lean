module

public import OAI.ArithmeticGeometry.Langlands.Codec.Dense
public import OAI.ArithmeticGeometry.Langlands.Word.Card
public import OAI.ArithmeticGeometry.Langlands.House.Geometry

/-!
# Packing and digits

Spacing, packing and representative estimates for one-place and two-place
word codes.
-/

public section

namespace OAI.ArithmeticGeometry.Langlands

open Module NumberField
open scoped nonZeroDivisors

variable {E : Type} [Field E] [NumberField E]

namespace House

variable {R : Type} [CommRing R]

open FractionalIdeal

variable (f : 𝓞 E →+* R) {r : ℝ}

lemma ker_absNorm (hf : Function.Surjective f) :
    Ideal.absNorm (RingHom.ker f) = Nat.card R :=
  Nat.card_congr (RingHom.quotientKerEquivOfSurjective hf).toEquiv

lemma ker_ne_zero [Finite R] (hf : Function.Surjective f) :
    (RingHom.ker f : FractionalIdeal (𝓞 E)⁰ E) ≠ 0 := by
  rw [Ne, ← absNorm_eq_zero_iff, coeIdeal_absNorm, ker_absNorm f hf]
  exact_mod_cast Nat.card_pos (α := R) |>.ne'

lemma ker_radius (hf : Function.Surjective f) (hr : 0 ≤ r)
    (h : (Nat.card R : ℝ) = r ^ finrank ℚ E) :
    radius (RingHom.ker f : FractionalIdeal (𝓞 E)⁰ E) = r := by
  apply (pow_left_inj₀ (radius_nonneg _) hr (show finrank ℚ E ≠ 0 from finrank_pos.ne')).mp
  rw [radius_pow, coeIdeal_absNorm, ker_absNorm f hf]
  exact_mod_cast h

lemma spacing_ker (hf : Function.Surjective f) (hr : 0 ≤ r)
    (h : (Nat.card R : ℝ) = r ^ finrank ℚ E)
    {x : 𝓞 E} (hx : f x = 0) (hx' : x ≠ 0) :
    r ≤ house (x : E) := by
  rw [← ker_radius f hf hr h]
  exact radius_le_house ((mem_coeIdeal _).mpr ⟨x, hx, rfl⟩) (fun e => hx' (Subtype.ext e))

lemma packing_ker [Finite R] (hf : Function.Surjective f) (hr : 0 ≤ r)
    (h : (Nat.card R : ℝ) = r ^ finrank ℚ E)
    {T : ℝ} (hT : 0 ≤ T) {S : Set (𝓞 E)}
    (hS : ∀ x ∈ S, ∀ y ∈ S, f x = f y ∧ house ((x : E) - y) ≤ T * r) :
    S.Finite ∧ (S.ncard : ℝ) ≤ (T + 1) ^ finrank ℚ E := by
  have hj : Function.Injective (fun x : 𝓞 E => (x : E)) := Subtype.val_injective
  rw [← Set.finite_image_iff hj.injOn, ← Set.ncard_image_of_injective S hj]
  refine packing hT (ker_ne_zero f hf) ?_
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  rw [ker_radius f hf hr h]
  obtain ⟨he, hxy⟩ := hS _ hx _ hy
  exact ⟨(mem_coeIdeal _).mpr ⟨x - y,
    RingHom.mem_ker.mpr (by rw [map_sub, he, sub_self]), rfl⟩, hxy⟩

lemma SmallSpan.onto [Finite R] {B : ℝ} (hB : SmallSpan E B)
    (hf : Function.Surjective f) (hr : 0 ≤ r)
    (h : (Nat.card R : ℝ) = r ^ finrank ℚ E)
    (a : R) :
    ∃ x : 𝓞 E, f x = a ∧ house (x : E) ≤ (finrank ℚ E * B) ^ 2 * r ∧ (a = 0 → x = 0) := by
  by_cases ha : a = 0
  · refine ⟨0, by rw [map_zero, ha], ?_, fun _ => rfl⟩
    change house (0 : E) ≤ _
    rw [house_zero]
    positivity
  obtain ⟨z, rfl⟩ := hf a
  obtain ⟨y, hzy, hy⟩ := hB.representative (ker_ne_zero f hf) z
  rw [ker_radius f hf hr h] at hy
  rw [mem_coeIdeal] at hzy
  obtain ⟨w, hw, he⟩ := hzy
  refine ⟨z - w, by rw [map_sub, RingHom.mem_ker.mp hw, sub_zero], ?_, fun h => (ha h).elim⟩
  change (w : E) = _ at he
  change house ((z : E) - w) ≤ _
  rwa [he, sub_sub_cancel]

end House

namespace Codec

open NumberTheory.Langlands

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

private lemma card_of_base (b : ℝ)
    (hb : b ^ finrank ℚ E = ((resChar K).val : ℝ) ^ absDegree K)
    (n : ℕ) :
    (Nat.card (Word K n) : ℝ) = (b ^ n) ^ finrank ℚ E := by
  rw [Nat.card_eq_fintype_card, Word.card, Nat.cast_pow, mul_comm n, pow_mul,
    ← hb, pow_right_comm]

lemma exists_codec (ι : E →+* K) (h : DenseRange ι) :
    ∃ c : Codec E K, c.emb = ι := by
  obtain ⟨B, hpos, hB⟩ := House.exists_smallSpan E
  have hδ : 0 < finrank ℚ E := finrank_pos
  let v := ((resChar K).val : ℝ) ^ absDegree K
  have hv : 1 < v := one_lt_pow₀ (by exact_mod_cast (resChar K).prop.one_lt)
    (absDegree_pos K).ne'
  let b := v ^ (finrank ℚ E : ℝ)⁻¹
  have hb : 1 < b := Real.one_lt_rpow hv (by positivity)
  have hc : b ^ finrank ℚ E = v :=
    Real.rpow_inv_natCast_pow (zero_le_one.trans hv.le) hδ.ne'
  choose τ hτ hshort hzero using fun (n : ℕ) =>
    hB.onto _ (surjective_of_dense ι h n) (pow_nonneg (zero_le_one.trans hb.le) n)
      (card_of_base b hc n)
  exact ⟨{ emb := ι
           τ := τ _
           τ_zero := hzero _ _ rfl
           mk_τ := hτ _
           base := b
           one_lt_base := hb
           base_pow_degree := hc
           C := (finrank ℚ E * B) ^ 2
           C_pos := by positivity
           norm_τ_le x σ := (norm_embedding_le_house ..).trans (hshort _ x) }, rfl⟩

variable (c : Codec E K) {m n : ℕ}

lemma card (n : ℕ) :
    (Nat.card (Word K n) : ℝ) = (c.base ^ n) ^ finrank ℚ E :=
  card_of_base _ c.base_pow_degree n

lemma house_τ (x : Word K n) :
    house (c.τ x : E) ≤ c.C * c.base ^ n := by
  rw [house, canonicalEmbedding.norm_le_iff]
  exact c.norm_τ_le x

lemma spacing {x : 𝓞 E} (h : c.red n x = 0) (hne : x ≠ 0) :
    c.base ^ n ≤ house (x : E) :=
  House.spacing_ker _ (c.red_surjective n) (pow_nonneg c.base_pos.le _) (c.card n) h hne

lemma packing_diam {T : ℝ} (hT : 0 ≤ T) {S : Set (𝓞 E)}
    (h : ∀ x ∈ S, ∀ y ∈ S, c.red n x = c.red n y ∧
      house ((x : E) - y) ≤ T * c.base ^ n) :
    S.Finite ∧ (S.ncard : ℝ) ≤ (T + 1) ^ finrank ℚ E :=
  House.packing_ker _ (c.red_surjective n) (pow_nonneg c.base_pos.le _) (c.card n) hT h

lemma packing {T : ℝ} (hT : 0 ≤ T) (w : Word K n) {S : Set (𝓞 E)}
    (h : ∀ x ∈ S, c.red n x = w ∧ house (x : E) ≤ T * c.base ^ n) :
    S.Finite ∧ (S.ncard : ℝ) ≤ (2 * T + 1) ^ finrank ℚ E := by
  refine c.packing_diam (n := n) (by positivity) ?_
  intro x hx y hy
  rw [two_mul, add_mul]
  exact ⟨(h x hx).1.trans (h y hy).1.symm,
    (House.house_sub_le ..).trans (add_le_add (h x hx).2 (h y hy).2)⟩

lemma red_eq_zero (x : 𝓞 E) :
    c.red n x = 0 ↔ ‖c.emb x‖ ≤ (((resChar K).val : ℝ) ^ n)⁻¹ :=
  Word.mk_eq_zero

private lemma exists_pow_eq (x : 𝓞 E) (hx : x ≠ 0) :
    ∃ m n : ℕ, 0 < m ∧ ‖c.emb x‖ ^ m = (((resChar K).val : ℝ) ^ n)⁻¹ := by
  have hx' : (x : E) ≠ 0 := fun e => hx (Subtype.ext e)
  obtain ⟨m, hm, n, hen⟩ := exists_norm_pow _ ((map_ne_zero c.emb).mpr hx')
  have hp : (1 : ℝ) < (resChar K).val := by exact_mod_cast (resChar K).prop.one_lt
  rw [norm_resChar] at hen
  have hn : 0 ≤ n := by
    apply (zpow_right_strictAnti₀ (inv_pos.mpr (lt_trans zero_lt_one hp))
      (inv_lt_one_of_one_lt₀ hp)).le_iff_ge.mp
    rw [← hen, zpow_zero]
    exact pow_le_one₀ (norm_nonneg _) (norm_emb_le_one ..)
  lift n to ℕ using hn
  exact ⟨m, n, hm, by simpa [inv_pow] using hen⟩

lemma one_le_house_mul_norm {x : 𝓞 E} (hx : x ≠ 0) :
    1 ≤ house (x : E) ^ finrank ℚ E * ‖c.emb x‖ ^ absDegree K := by
  obtain ⟨m, n, hm, h⟩ := c.exists_pow_eq x hx
  have hz : c.red n (x ^ m) = 0 := by
    rw [red_eq_zero]
    simpa using h.le
  have hsp : c.base ^ n ≤ house (x : E) ^ m := by
    simpa [house_pow] using c.spacing hz (pow_ne_zero _ hx)
  have hsp' := pow_le_pow_left₀ (pow_nonneg c.base_pos.le _) hsp (finrank ℚ E)
  rw [pow_right_comm c.base, c.base_pow_degree, pow_right_comm, pow_right_comm (house _)] at hsp'
  have hp := (resChar K).prop.pos
  have hh := house_nonneg (x : E)
  rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) hm.ne',
    one_pow, mul_pow, pow_right_comm ‖_‖, h, inv_pow, ← div_eq_mul_inv,
    one_le_div (by positivity)]
  exact hsp'

variable {L : Type} [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
variable (d : Codec E L)

lemma prod_surjective (h : ∃ x, ‖c.emb x‖ ≠ ‖d.emb x‖) (n m : ℕ) :
    Function.Surjective ((c.red n).prod (d.red m)) := by
  obtain ⟨a, ha, ha'⟩ := separator _ _ h
  have hp := (resChar L).prop.pos
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one
    (show 0 < (((resChar L).val : ℝ) ^ m)⁻¹ by positivity) ha'
  have hu : IsUnit (c.red n (a ^ k)) := by
    rw [map_pow, red_apply]
    exact ((integers.isUnit_iff.mpr ha).map (Word.mk n)).pow _
  have hz : d.red m (a ^ k) = 0 := by
    rw [red_eq_zero]
    simpa using hk.le
  rintro ⟨x, y⟩
  obtain ⟨b, hb⟩ := d.red_surjective m y
  obtain ⟨z, hz'⟩ : c.red n (a ^ k) ∣ x - c.red n b := hu.dvd
  refine ⟨a ^ k * c.τ z + b, Prod.ext ?_ ?_⟩
  · change c.red n _ = x
    rw [map_add, map_mul, red_τ, ← hz', sub_add_cancel]
  · change d.red m _ = y
    rw [map_add, map_mul, hz, zero_mul, zero_add, hb]

lemma card_prod (n m : ℕ) :
    (Nat.card (Word K n × Word L m) : ℝ) =
      (c.base ^ n * d.base ^ m) ^ finrank ℚ E := by
  rw [Nat.card_prod, Nat.cast_mul, c.card, d.card, mul_pow]

lemma spacing_prod (h : ∃ x, ‖c.emb x‖ ≠ ‖d.emb x‖)
    {x : 𝓞 E} (h₁ : c.red n x = 0) (h₂ : d.red m x = 0) (hne : x ≠ 0) :
    c.base ^ n * d.base ^ m ≤ house (x : E) :=
  House.spacing_ker _ (c.prod_surjective d h n m)
    (mul_nonneg (pow_nonneg c.base_pos.le _) (pow_nonneg d.base_pos.le _))
    (c.card_prod d ..) (Prod.ext h₁ h₂) hne

end Codec
end OAI.ArithmeticGeometry.Langlands
