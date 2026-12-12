module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.PriceImage

/-!
# Strict comparison

Prop 3.1. By compactness and descending a spare-bit comparison,
then reusing the constant catalyst. Compare
OAI/LinearAlgebra/SpectralBooks (comparison in that formalism),
Tensor/Tropical/Separation (including catalyst reuse for
`Compatible`).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor
open Schanuel TensorPrice
open scoped Classical

variable {K S : Type} [Field K] [Finite S] [Nonempty S]

namespace TensorClass

omit [Finite S] [Nonempty S] in
lemma mul_le_mul_token {x y u v : TensorClass K S} (h : x ≤ y) (g : u ≤ v) :
    x*u ≤ y*v := by
  obtain ⟨x,rfl⟩ := tensorClass_onto x
  obtain ⟨y,rfl⟩ := tensorClass_onto y
  obtain ⟨u,rfl⟩ := tensorClass_onto u
  obtain ⟨v,rfl⟩ := tensorClass_onto v
  rw [← tensorClass_mul, ← tensorClass_mul, tensorClass_le]
  exact (tensorClass_le.mp h).mul (tensorClass_le.mp g)

scoped instance : IsOrderedRing (TensorClass K S) where
  zero_le_one := nonneg _
  mul_le_mul_of_nonneg_left _ _ _ _ h := mul_le_mul_token le_rfl h
  mul_le_mul_of_nonneg_right _ _ _ _ h := mul_le_mul_token h le_rfl

end TensorClass

open TensorClass

lemma all_with_catalyst {x y : TensorClass K S} (hx : 1 ≤ x) (hy : 1 ≤ y)
    {c d : ℕ} (hc : 0 < c) (hd : 0 < d) (h : c * x^d ≤ c * y^d) :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, x^n ≤ C * y^n := by
  obtain ⟨m,hm⟩ := exists_nat_bound (x^d)
  refine ⟨(m+1)*c, by positivity, fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases le_total n d with hn | hn
    · refine (pow_le_pow_right₀ hx hn).trans (hm.trans ?_)
      rw [← mul_one (m : TensorClass K S)]
      exact mul_le_mul_token
        (tensorClass_le_card _ _ ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ hc)) le_rfl)
        (one_le_pow₀ hy)
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [pow_add,pow_add]
    refine (mul_le_mul_token le_rfl (ih k (by omega))).trans ?_
    rw [Nat.cast_mul]
    calc
      _ = ↑(m+1 : ℕ) * (c * x^d) * y^k := by ac_rfl
      _ ≤ _ := by
        rw [← mul_assoc _ (y^d), mul_assoc _ (c : TensorClass K S) (y^d)]
        exact mul_le_mul_token (mul_le_mul_token le_rfl h) le_rfl

lemma spare {x y : Obj K S} (hx : x ≠ 0)
    (h : ∀ φ : Point K S, φ x < φ y) :
    ∃ d : ℕ, 0 < d ∧ ∀ φ : Point K S, φ (coin K S * x^d) ≤ φ (y^d) := by
  cases isEmpty_or_nonempty (Point K S)
  · exact ⟨1,Nat.one_pos,isEmptyElim⟩
  have cf : Continuous (fun φ : Point K S => φ y / φ x) :=
    (Point.continuous_eval y).div (Point.continuous_eval x) (fun φ => (φ.pos hx).ne')
  obtain ⟨ψ,_,g⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty cf.continuousOn
  have hp : 1 < ψ y / ψ x := (one_lt_div (ψ.pos hx)).mpr (h _)
  obtain ⟨d,hd,hd'⟩ := ((Filter.eventually_gt_atTop (0 : ℕ)).and
    ((tendsto_pow_atTop_atTop_of_one_lt hp).eventually (Filter.eventually_ge_atTop 2))).exists
  refine ⟨d,hd, fun φ => ?_⟩
  rw [φ.mul,φ.bit,φ.pow,φ.pow,← le_div_iff₀ (pow_pos (φ.pos hx) d),← div_pow]
  exact hd'.trans (pow_le_pow_left₀ (by positivity) (g (Set.mem_univ φ)) d)

lemma strict_comparison {x y : Obj K S} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : ∀ φ : Point K S, φ x < φ y) :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, ((Raw.label K id (Fin C)).obj * y^n).Res (x^n) := by
  obtain ⟨d,hd,g⟩ := spare hx h
  obtain ⟨F,_,σ,nf,_⟩ := exists_big K
  obtain ⟨n,hn,m,hm,t⟩ := ((Filter.eventually_gt_atTop (0 : ℕ)).and
    (PowerComparison.powers σ nf (pow_ne_zero d hy) (Full.exchange
      (base_ne σ (mul_ne_zero coin_ne (pow_ne_zero d hx))) (base_ne σ (pow_ne_zero d hy))
      (fun p hp => g (Point.base σ ⟨_,Full.isPoint p hp⟩))) 1 one_pos)).exists
  rw [Real.rpow_one] at hm
  have less : m ≤ 2^n := by exact_mod_cast hm
  simp only [← tensorClass_le,tensorClass_mul,tensorClass_pow,diag_fin]
  refine all_with_catalyst (TensorClass.one_le hx) (TensorClass.one_le hy)
    (c := 2^n) (by positivity) (Nat.mul_pos hd hn) ?_
  rw [tensorClass_mul,tensorClass_pow,tensorClass_pow,mul_pow,coin,diag_fin,← Nat.cast_pow,
    ← pow_mul,← pow_mul] at t
  exact t.trans (mul_le_mul_token (tensorClass_le_card _ _ less le_rfl) le_rfl)

theorem spectralComparison : Spectral where
  compact _ _ _ _ _ := inferInstance
  strict _ _ := strict_comparison
  extension := Full.extension


end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
