module

public import OAI.ArithmeticGeometry.Langlands.Codec.Digits
import OAI.NumberTheory.Langlands.Uniformizer
import Mathlib.NumberTheory.NumberField.FractionalIdeal

/-!
# Denominators and approximation

Elementary deduction from fractional ideal arithmetic: a dense embedding
into a local field induces a dense embedding on integers (surjective modulo
any word length).
-/

public section

namespace OAI.ArithmeticGeometry.Langlands.Codec

open NumberTheory.Langlands

open NumberField
open scoped nonZeroDivisors

variable {E : Type} [Field E] [NumberField E]
variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

open FractionalIdeal

omit [NumberField E] in
lemma norm_emb_le_one (ι : E →+* K) (x : 𝓞 E) :
    ‖ι x‖ ≤ 1 := mem ι x

lemma denominator (ι : E →+* K) (x : E) (hx : ‖ι x‖ ≤ 1) :
    ∃ a b : 𝓞 E, x * b = (a : E) ∧ ‖ι b‖ = 1 := by
  let X := spanSingleton (𝓞 E)⁰ x
  let J := (1 + X)⁻¹
  have hX : 1 + X ≠ 0 := by
    have : 1 ≤ 1 + X := le_sup_left
    exact ne_of_gt (lt_of_lt_of_le zero_lt_one this)
  have hs : J + X * J = 1 := by
    nth_rw 1 [← one_mul J]
    rw [← add_mul, mul_inv_cancel₀ hX]
  have h1 : (1 : E) ∈ J + X * J := by
    rw [hs, mem_one_iff]
    exact ⟨1, map_one _⟩
  obtain ⟨u, hu, v, hv, huv⟩ := (mem_add ..).mp h1
  obtain ⟨w, hw, rfl⟩ := mem_singleton_mul.mp hv
  have hmax := (IsUltrametricDist.norm_add_le_max (ι u) (ι (x * w)))
  rw [← map_add, huv, map_one, norm_one, map_mul, norm_mul] at hmax
  obtain ⟨y, hy, hy'⟩ : ∃ y ∈ J, 1 ≤ ‖ι y‖ := by
    rcases le_max_iff.mp hmax with hu' | hw'
    · exact ⟨u, hu, hu'⟩
    · exact ⟨w, hw, hw'.trans (mul_le_of_le_one_left (norm_nonneg _) hx)⟩
  have hj : J ≤ 1 := hs ▸ le_sup_left
  have hxj : X * J ≤ 1 := hs ▸ le_sup_right
  obtain ⟨b, rfl⟩ := (mem_one_iff _).mp (hj hy)
  obtain ⟨a, ha⟩ := (mem_one_iff _).mp (hxj (mem_singleton_mul.mpr ⟨_, hy, rfl⟩))
  exact ⟨a, b, ha.symm, le_antisymm (norm_emb_le_one ..) hy'⟩

private lemma range_of_mul {R S : Type} [CommRing R] [CommRing S] [Finite S]
    (f : R →+* S) (a b : R) (hb : IsUnit (f b)) (s : S) (h : s * f b = f a) :
    ∃ x : R, f x = s := by
  let g : f.range → f.range := fun x => x * f.rangeRestrict b
  have hg : Function.Injective g :=
    fun _ _ e => Subtype.ext (hb.mul_right_cancel (congrArg Subtype.val e))
  obtain ⟨y, hy⟩ := Finite.surjective_of_injective hg (f.rangeRestrict a)
  have heq : (y : S) = s :=
    hb.mul_right_cancel ((congrArg Subtype.val hy).trans h.symm)
  exact heq ▸ y.property

lemma approximate (ι : E →+* K) (x : E) (hx : ‖ι x‖ ≤ 1) (n : ℕ) :
    ∃ y : 𝓞 E, Word.mk n (intHom ι y) = Word.mk n ⟨ι x, hx⟩ := by
  obtain ⟨a, b, h, hb⟩ := denominator ι x hx
  refine range_of_mul ((Word.mk n).comp (intHom ι)) a b ?_ _ ?_
  · exact (integers.isUnit_iff.mpr hb).map (Word.mk n)
  · rw [RingHom.comp_apply, ← map_mul]
    apply congrArg (Word.mk n)
    exact Subtype.ext ((map_mul ι x b).symm.trans (congrArg ι h))

lemma surjective_of_dense (ι : E →+* K) (h : DenseRange ι) (n : ℕ) :
    Function.Surjective ((Word.mk n).comp (intHom ι)) := by
  intro w
  obtain ⟨y, rfl⟩ := Word.mk_surjective w
  have hp : (1 : ℝ) < (resChar K).val := by exact_mod_cast (resChar K).prop.one_lt
  let r := (((resChar K).val : ℝ) ^ n)⁻¹
  have hr : r ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hp.le)
  obtain ⟨x, hx⟩ := h.exists_dist_lt (y : K) (show 0 < r from
    inv_pos.mpr (pow_pos (lt_trans zero_lt_one hp) n))
  rw [dist_comm, dist_eq_norm_sub] at hx
  have hxy : ‖ι x‖ ≤ 1 := by
    rw [← sub_add_cancel (ι x) (y : K)]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (hx.le.trans hr) y.prop)
  obtain ⟨z, hz⟩ := approximate ι x hxy n
  exact ⟨z, hz.trans (Word.mk_eq.mpr hx.le)⟩

lemma exists_norm_pow (x : K) (hx : x ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ ∃ n : ℤ, ‖x‖ ^ m = ‖((resChar K).val : K)‖ ^ n := by
  have hp0 := (resChar K).prop.pos
  set p := ((resChar K).val : K)
  have hp : p ≠ 0 := Nat.cast_ne_zero.mpr hp0.ne'
  have ho : 0 < ordInt p := by
    rw [← WithTop.coe_lt_coe, coe_ordInt hp, WithTop.coe_zero, ord_pos, norm_resChar]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (resChar K).prop.one_lt)
  refine ⟨(ordInt p).toNat, Int.pos_iff_toNat_pos.mp ho, ordInt x, ?_⟩
  have hu := isUnif_uniformizer K
  rw [hu.norm_eq_zpow hx, hu.norm_eq_zpow hp, ← zpow_natCast, Int.toNat_of_nonneg ho.le,
    ← zpow_mul, ← zpow_mul, mul_comm]

variable {L : Type} [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]

lemma separator (ι : E →+* K) (κ : E →+* L)
    (h : ∃ x, ‖ι x‖ ≠ ‖κ x‖) :
    ∃ a : 𝓞 E, ‖ι a‖ = 1 ∧ ‖κ a‖ < 1 := by
  by_contra! hne
  have hle (x : E) (hx : ‖ι x‖ ≤ 1) : ‖κ x‖ ≤ 1 := by
    obtain ⟨a, b, hab, hb⟩ := denominator ι x hx
    calc
      _ ≤ ‖κ x‖ * ‖κ b‖ := le_mul_of_one_le_right (norm_nonneg _) (hne b hb)
      _ = ‖κ a‖ := by rw [← norm_mul, ← map_mul, hab]
      _ ≤ 1 := norm_emb_le_one ..
  have heq (x : E) (hx : ‖ι x‖ = 1) : ‖κ x‖ = 1 := by
    apply le_antisymm (hle x hx.le)
    have hx0 : x ≠ 0 := by rintro rfl; simp at hx
    rw [← inv_le_one₀ (norm_pos_iff.mpr ((map_ne_zero κ).mpr hx0)), ← norm_inv, ← map_inv₀]
    exact hle _ (by simp [hx])
  have hp : resChar K = resChar L := by
    by_contra hh
    rw [resChar_eq_iff, not_lt] at hh
    have hu := heq ((resChar L).val : E)
      (by rw [map_natCast]; exact (IsUltrametricDist.norm_natCast_le_one ..).antisymm hh)
    rw [map_natCast] at hu
    exact ((resChar_eq_iff L _).mp rfl).ne hu
  obtain ⟨x, hx⟩ := h
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  have hx' : ‖ι x‖ ≠ 0 := norm_ne_zero_iff.mpr ((map_ne_zero ι).mpr hx0)
  obtain ⟨m, hm, n, hen⟩ := exists_norm_pow (ι x) (norm_ne_zero_iff.mp hx')
  have hu := heq (((resChar K).val : E) ^ n / x ^ m) (by
    rw [map_div₀, map_pow, map_zpow₀, map_natCast, norm_div, norm_pow, norm_zpow,
      ← hen, div_self (pow_ne_zero _ hx')])
  rw [map_div₀, map_pow, map_zpow₀, map_natCast, norm_div, norm_pow, norm_zpow] at hu
  apply hx
  rw [← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hm.ne', hen, norm_resChar, hp,
    ← norm_resChar L]
  rw [hp] at hu
  exact div_eq_one_iff_eq
    (pow_ne_zero _ (norm_ne_zero_iff.mpr ((map_ne_zero κ).mpr hx0))) |>.mp hu

end OAI.ArithmeticGeometry.Langlands.Codec
