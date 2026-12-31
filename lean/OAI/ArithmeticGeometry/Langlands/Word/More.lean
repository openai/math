module

public import OAI.ArithmeticGeometry.Langlands.Word.Defs

/-!
# Further basics on coefficient words

Increasing precision by a linear inclusion, functoriality in the local field,
local ring properties.
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Word

open NumberTheory.Langlands

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable {k m n : ℕ}

local notation "p" => (resChar K : ℕ)

theorem mk_eq_zero_iff_dvd {x : integers K} : mk n x = 0 ↔ (p : integers K) ^ n ∣ x := by
  rw [← map_zero (mk n), mk_eq_iff_dvd, sub_zero]

theorem reduce_eq_zero (h : m ≤ n) {x : Word K n} :
    reduce h x = 0 ↔ (p : Word K n) ^ m ∣ x := by
  obtain ⟨x, rfl⟩ := mk_surjective x
  constructor
  · rw [reduce_mk, mk_eq_zero_iff_dvd]
    intro hx
    simpa only [map_pow, map_natCast] using map_dvd (mk n) hx
  · intro hx
    have := map_dvd (reduce h) hx
    rwa [map_pow, map_natCast, pow_eq_zero, zero_dvd_iff] at this

theorem mk_mul_pow_eq_zero (h : m ≤ n) {x : integers K} :
    mk n ((p : integers K) ^ (n - m) * x) = 0 ↔ mk m x = 0 := by
  rw [mk_eq_zero_iff_dvd, mk_eq_zero_iff_dvd]
  nth_rw 1 [← Nat.sub_add_cancel h]
  have hp : (p : integers K) ≠ 0 := by exact_mod_cast (resChar K).prop.ne_zero
  rw [pow_add, mul_dvd_mul_iff_left (pow_ne_zero _ hp)]

/-- Linear inclusion by multiplication with the missing power of `p`. -/
def incl (h : m ≤ n) : Word K m →ₗ[integers K] Word K n :=
  (ideal K m).liftQ
    ((Algebra.linearMap _ _).comp (LinearMap.mulLeft _ ((p : integers K) ^ (n - m))))
    fun _ hx ↦ (mk_mul_pow_eq_zero h).mpr (Ideal.Quotient.eq_zero_iff_mem.mpr hx)

@[simp]
theorem incl_mk (h : m ≤ n) (x : integers K) :
    incl h (mk m x) = mk n ((p : integers K) ^ (n - m) * x) := rfl

theorem incl_injective (h : m ≤ n) : Function.Injective (incl h (K := K)) := by
  refine (injective_iff_map_eq_zero _).mpr fun x ↦ ?_
  obtain ⟨x, rfl⟩ := mk_surjective x
  rw [incl_mk, mk_mul_pow_eq_zero h]
  exact id

theorem incl_reduce (h : m ≤ n) (x : Word K n) :
    incl h (reduce h x) = (p : Word K n) ^ (n - m) * x := by
  obtain ⟨x, rfl⟩ := mk_surjective x
  rw [reduce_mk, incl_mk, map_mul, map_pow, map_natCast]

theorem reduce_incl (h : m ≤ n) (x : Word K m) :
    reduce h (incl h x) = (p : Word K m) ^ (n - m) * x := by
  obtain ⟨x, rfl⟩ := reduce_surjective h x
  rw [incl_reduce, map_mul, map_pow, map_natCast]

theorem reduce_eq_zero_iff_pow_mul_eq_zero (h : m ≤ n) {x : Word K n} :
    reduce h x = 0 ↔ (p : Word K n) ^ (n - m) * x = 0 := by
  rw [← (incl_injective h).eq_iff, incl_reduce, map_zero]

theorem exact_incl_reduce (h : k ≤ n) (h' : m ≤ n) (hs : k + m = n) :
    Function.Exact (incl h (K := K)) (reduce h') := by
  intro x
  rw [reduce_eq_zero, show m = n - k by omega]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨reduce h y, incl_reduce h y⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨y, rfl⟩ := reduce_surjective h y
    rw [incl_reduce]
    exact dvd_mul_right ..

theorem mul_incl (h : m ≤ n) (x : Word K n) (y : Word K m) :
    x * incl h y = incl h (reduce h x * y) := by
  obtain ⟨y, rfl⟩ := reduce_surjective h y
  rw [← map_mul, incl_reduce, incl_reduce, mul_left_comm]

@[simp]
theorem incl_refl (x : Word K n) : incl le_rfl x = x := by
  obtain ⟨x, rfl⟩ := mk_surjective x
  rw [incl_mk, Nat.sub_self, pow_zero, one_mul]

@[simp]
theorem incl_incl (h₁ : k ≤ m) (h₂ : m ≤ n) (x : Word K k) :
    incl h₂ (incl h₁ x) = incl (h₁.trans h₂) x := by
  obtain ⟨x, rfl⟩ := mk_surjective x
  rw [incl_mk, incl_mk, incl_mk, ← mul_assoc, ← pow_add]
  rw [show n - m + (m - k) = n - k by omega]

instance : Subsingleton (Word K 0) :=
  subsingleton_of_zero_eq_one (by simpa only [pow_zero] using (pow_eq_zero (n := 0) (K := K)).symm)

section Local
variable [NeZero n]

instance : Nontrivial (Word K n) := by
  refine ⟨1, 0, ?_⟩
  rw [← map_one (mk n), Ne, mk_eq_zero]
  simp only [OneMemClass.coe_one, norm_one, not_le]
  exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by exact_mod_cast (resChar K).prop.one_lt) (NeZero.ne n))

instance : IsLocalRing (Word K n) :=
  IsLocalRing.of_surjective' (mk n) mk_surjective

instance : IsLocalHom (mk n (K := K)) :=
  IsLocalHom.of_surjective _ mk_surjective

theorem isUnit_mk (x : integers K) : IsUnit (mk n x) ↔ ‖(x : K)‖ = 1 := by
  rw [isUnit_map_iff, integers.isUnit_iff]

end Local

instance reduce_isLocalHom (h : m ≤ n) [NeZero m] : IsLocalHom (reduce h (K := K)) where
  map_nonunit x := by
    have : NeZero n := ⟨((NeZero.pos m).trans_le h).ne'⟩
    obtain ⟨x, rfl⟩ := mk_surjective x
    rw [reduce_mk, isUnit_mk, isUnit_mk]
    exact id

variable (K)
variable (L : Type) [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
variable [Algebra K L] [NormSMulClass K L]

private theorem same_char : resChar L = resChar K := by
  rw [resChar_eq_iff, ← map_natCast (algebraMap K L), norm_algebraMap'', ← resChar_eq_iff]

/-- Scalar extension along an isometric embedding of local fields.
Not an `Algebra` instance: would overlap `Algebra R R`. -/
def extend (n : ℕ) : Word K n →+* Word L n :=
  Ideal.quotientMap _ (algebraMap (integers K) (integers L)) (by
    change Ideal.span _ ≤ _
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_pow, map_natCast, ← same_char K L]
    exact Ideal.subset_span rfl)

variable {K}

@[simp]
theorem extend_mk (x : integers K) :
    extend K L n (mk n x) = mk n (algebraMap (integers K) (integers L) x) := rfl

theorem extend_injective : Function.Injective (extend K L n) := by
  refine (injective_iff_map_eq_zero _).mpr fun x ↦ ?_
  obtain ⟨x, rfl⟩ := mk_surjective x
  rw [extend_mk, mk_eq_zero, mk_eq_zero, integers.coe_algebraMap, norm_algebraMap'', same_char K L]
  exact id

theorem reduce_extend (h : m ≤ n) (x : Word K n) :
    reduce h (extend K L n x) = extend K L m (reduce h x) := by
  obtain ⟨x, rfl⟩ := mk_surjective x
  rw [extend_mk, reduce_mk, reduce_mk, extend_mk]

theorem incl_extend (h : m ≤ n) (x : Word K m) :
    incl h (extend K L m x) = extend K L n (incl h x) := by
  obtain ⟨x, rfl⟩ := mk_surjective x
  simp only [extend_mk, incl_mk, map_mul, map_pow, map_natCast, same_char K L]

end OAI.ArithmeticGeometry.Langlands.Word
