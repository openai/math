module

public import OAI.ArithmeticGeometry.Langlands.Word.More
public import OAI.ArithmeticGeometry.Langlands.Word.Card
import Mathlib.Algebra.Field.ZMod

/-!
# Simultaneous additive structure of words

We choose generators at length one, by the vector space structure.
They still generate at all lengths, and this gives bases since we
already know the sizes.
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Word

open NumberTheory.Langlands

variable (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
local notation "p" => (resChar K : ℕ)
local notation "ι" => Fin (absDegree K)
variable (n : ℕ)

instance : Algebra (ZMod (p ^ n)) (Word K n) :=
  (ZMod.castHom (m := ringChar (Word K n)) (by
    rw [← ringChar.spec, Nat.cast_pow]
    exact pow_eq_zero) _).toAlgebra

theorem exists_generators :
    ∃ g : ι → integers K, ∀ x : Word K 1, ∃ a : ι → ℤ, mk 1 (∑ i, a i • g i) = x := by
  have : Fact (p ^ 1).Prime := ⟨by rw [pow_one]; exact (resChar K).prop⟩
  have h : Module.finrank (ZMod (p ^ 1)) (Word K 1) = absDegree K := by
    apply (pow_right_strictMono₀ (resChar K).prop.one_lt).injective
    have he := Fintype.card_congr
      (Module.finBasis (ZMod (p ^ 1)) (Word K 1)).equivFun.toEquiv
    rw [card, Fintype.card_fun, ZMod.card, Fintype.card_fin, one_mul] at he
    exact (congrArg (· ^ _) (pow_one p)).symm.trans he.symm
  let b := Module.finBasisOfFinrankEq _ _ h
  refine ⟨fun i ↦ out (b i), fun x ↦ ?_⟩
  choose a ha using fun i ↦ ZMod.intCast_surjective (b.repr x i)
  refine ⟨a, ?_⟩
  simp only [map_sum, map_zsmul, mk_out]
  exact (Finset.sum_congr rfl fun i _ ↦ by rw [← ha i, Int.cast_smul_eq_zsmul]).trans
    (b.sum_repr x)

/-- Representatives of a basis at length one. -/
def generators : ι → integers K := (exists_generators K).choose

theorem exists_coeffs (x : Word K n) :
    ∃ a : ι → ℤ, mk n (∑ i, a i • generators K i) = x := by
  induction n with
  | zero => exact ⟨0, Subsingleton.elim ..⟩
  | succ n ih =>
    have h : 1 ≤ n + 1 := by omega
    obtain ⟨a, ha⟩ := (exists_generators K).choose_spec (reduce h x)
    have hz : reduce h (x - mk (n + 1) (∑ i, a i • generators K i)) = 0 := by
      rw [map_sub, reduce_mk, ← ha]
      exact sub_self _
    obtain ⟨y, hy⟩ := (exact_incl_reduce (show n ≤ n + 1 from n.le_succ) h rfl _).mp hz
    obtain ⟨b, hb⟩ := ih y
    rw [← hb, incl_mk, Nat.add_sub_cancel_left, pow_one] at hy
    refine ⟨fun i ↦ (p : ℤ) * b i + a i, ?_⟩
    simp only [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]
    rw [map_add, zsmul_eq_mul, Int.cast_natCast, hy, sub_add_cancel]

/-- Present words as free additive coordinates, simultaneously at all levels. -/
def coordEquiv : Word K n ≃ₗ[ZMod (p ^ n)] (ι → ZMod (p ^ n)) := by
  let f : (ι → ZMod (p ^ n)) →ₗ[ZMod (p ^ n)] Word K n :=
    { toFun := fun x ↦ ∑ i, x i • mk n (generators K i)
      map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]
      map_smul' _ _ := by simp [mul_smul, Finset.smul_sum] }
  refine (LinearEquiv.ofBijective f ?_).symm
  have : NeZero p := ⟨(resChar K).prop.ne_zero⟩
  rw [Fintype.bijective_iff_surjective_and_card, card, Fintype.card_fun, ZMod.card,
      Fintype.card_fin, pow_mul, and_iff_left rfl]
  intro x
  obtain ⟨a, rfl⟩ := exists_coeffs K n x
  refine ⟨fun i ↦ a i, ?_⟩
  change ∑ i, (a i : ZMod (p ^ n)) • _ = _
  simp only [Int.cast_smul_eq_zsmul, map_sum, map_zsmul]

theorem coordEquiv_mk_sum (a : ι → ℤ) :
    coordEquiv K n (mk n (∑ i, a i • generators K i)) = fun i ↦ (a i : ZMod (p ^ n)) := by
  apply (coordEquiv K n).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  change _ = ∑ i, (a i : ZMod (p ^ n)) • mk n (generators K i)
  simp only [Int.cast_smul_eq_zsmul, map_sum, map_zsmul]

variable {K n} {m : ℕ}

theorem coordEquiv_reduce (h : m ≤ n) (x : Word K n) (i : ι) :
    coordEquiv K m (reduce h x) i =
      ZMod.castHom (pow_dvd_pow _ h) (ZMod (p ^ m)) (coordEquiv K n x i) := by
  obtain ⟨a, rfl⟩ := exists_coeffs K n x
  rw [reduce_mk, coordEquiv_mk_sum, coordEquiv_mk_sum, map_intCast]

theorem coordEquiv_incl (h : m ≤ n) (x : Word K n) :
    coordEquiv K n (incl h (reduce h x)) = p ^ (n - m) • coordEquiv K n x := by
  rw [incl_reduce, ← map_nsmul, nsmul_eq_mul, Nat.cast_pow]

end OAI.ArithmeticGeometry.Langlands.Word
