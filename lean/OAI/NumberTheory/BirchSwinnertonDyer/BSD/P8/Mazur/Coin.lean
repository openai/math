module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Base
public import Mathlib.Algebra.Module.CharacterModule

/-! Δ projector and its functoriality. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur

open BSDSpec.Kato BSDSpec.Mazur
open Nat (Primes)
open PowerSeries
open P6
open scoped PowerSeries.WithPiTopology

variable (p : Primes)

def factorTwo : Λ p :=
  C (if p.val = 2 then 1 else 2 * Ring.inverse (Brand.period p : Z p))

theorem factorTwo_spec : (Brand.period p : Λ p) * factorTwo p = 2 := by
  rw [factorTwo, ← map_natCast C, ← map_mul]
  split
  · rename_i h
    rw [Brand.period_two p h,mul_one,Nat.cast_ofNat,map_ofNat]
  · rename_i h
    rw [mul_left_comm, Ring.mul_inverse_cancel _ (Brand.unit_period p h), mul_one,map_ofNat]

variable {p} (k : ℕ)

theorem mint_eq (d : Brand.Δ p) :
    mint k d = factorTwo p * eta p k (Brand.teich p d⁻¹) := by
  rw [mint,map_mul,eta_teich,map_inv]; rfl

variable {M N : Type} [AddCommGroup M] [AddCommGroup N]
  [Module (Λ p) M] [Module (Λ p) N]

theorem coin_natur (s : Winds p M) (t : Winds p N) (f : M →ₗ[Λ p] N)
    (hf : ∀ a x, f (s a x) = t a (f x)) (x : M) :
    f (coin k s x) = coin k t (f x) := by
  simp only [coin, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, hf]

theorem tors_teich (d : Brand.Δ p) : IsOfFinOrder (Brand.teich p d) :=
  isOfFinOrder_iff_pow_eq_one.mpr ⟨_,Brand.period_pos p,Brand.teich_period p _⟩

theorem teich_of_tors {a : ℤ_[p]ˣ} (ha : IsOfFinOrder a) :
    ∃ d, a = Brand.teich p d := by
  obtain ⟨n,hn,e⟩ := isOfFinOrder_iff_pow_eq_one.mp ha
  refine ⟨Brand.reduce p a, Brand.tors_unique p hn.ne' (by simp) ?_⟩
  rw [← map_pow, ← map_pow, e, map_one, map_one]

theorem eta_tors {a : ℤ_[p]ˣ} (ha : IsOfFinOrder a) :
    eta p k a = C (a.val ^ k) := by obtain ⟨d,rfl⟩ := teich_of_tors ha; apply eta_teich

variable (s : Winds p M)

theorem coin_tors {a : ℤ_[p]ˣ} (ha : IsOfFinOrder a) (x : M) :
    s a (coin k s x) = C (a.val ^ k) • coin k s x := by
  rw [← eta_tors _ ha]
  obtain ⟨c,rfl⟩ := teich_of_tors ha
  simp only [coin, mint_eq, LinearMap.sum_apply, map_sum, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft c) _ _ fun d => ?_
  rw [LinearMap.smul_apply, map_smul, ← Module.End.mul_apply, ← map_mul,
    ← map_mul, Equiv.coe_mulLeft, LinearMap.smul_apply, smul_smul,
    mul_left_comm, ← map_mul, ← map_mul, mul_inv, ← mul_assoc, mul_inv_cancel, one_mul]

theorem coin_of_tors (x : M)
    (h : ∀ a : ℤ_[p]ˣ, IsOfFinOrder a → s a x = C (a.val ^ k) • x) :
    coin k s x = (2 : ℕ) • x := by
  have he (d : Brand.Δ p) : (factorTwo p * eta p k (Brand.teich p d⁻¹)) •
      s (Brand.teich p d) x = factorTwo p • x := by
    rw [h _ (tors_teich _), ← eta_teich, smul_smul, mul_assoc,
      ← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one, mul_one]
  simp only [coin, mint_eq, LinearMap.sum_apply, LinearMap.smul_apply, he]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, Brand.card_Δ,
    ← Nat.cast_smul_eq_nsmul (Λ p), smul_smul, factorTwo_spec, two_smul, two_smul]

theorem coin_coin (x : M) : coin k s (coin k s x) = (2 : ℕ) • coin k s x :=
  coin_of_tors k s _ (fun _ h => coin_tors k s h x)

theorem shade_mem (x : M) : x ∈ shade k s ↔
    ∀ a, IsOfFinOrder a → s a x = C (a.val ^ k) • x := by
  simp [shade]

theorem coin_mem (x : M) : coin k s x ∈ shade k s :=
  (shade_mem k s _).mpr (fun _ h => coin_tors k s h x)

theorem coin_of_mem {x : M} (hx : x ∈ shade k s) : coin k s x = (2 : ℕ) • x :=
  coin_of_tors k s x ((shade_mem k s _).mp hx)

theorem coin_scalar (f : Λ p) : coin k (onΛ p k) f = 2 * f := by
  rw [coin_of_tors, two_smul, two_mul]
  intro a h
  rw [onΛ_apply, eta_tors k h, smul_eq_mul]

theorem coin_mark (f : M →ₗ[Λ p] Λ p)
    (hf : ∀ a x, f (s a x) = eta p k a * f x) (x : M) :
    f (coin k s x) = 2 * f x :=
  (coin_natur k s (onΛ p k) f hf x).trans (coin_scalar k _)

theorem coin_scalar_ne {k k' : ℕ} (h : (k' : Brand.Branch p) ≠ k)
    (f : Λ p) : coin k (onΛ p k') f = 0 := by
  by_contra he
  refine h (Brand.turn_injective p <| MonoidHom.ext fun d => Units.ext ?_)
  have t := coin_tors k (onΛ p k') (tors_teich d) f
  rw [onΛ_apply, eta_teich, smul_eq_mul] at t
  simpa using C_injective (mul_right_cancel₀ he t)

theorem coin_label (x : Ω p) : coin k (onΩ p) x = fold k (cut k x) := by
  refine cut_inj fun k' => ?_
  have nat (i : ℕ) : cut i (coin k (onΩ p) x) =
      coin k (onΛ p i) (cut i x) := by
    refine coin_natur _ _ _ (cut i).toLinearMap (fun a y => ?_) x
    change cut i (onΩ p a y) = onΛ p i a (cut i y)
    rw [onΩ_apply, map_mul, cut_lab, onΛ_apply]
  by_cases h : (k' : Brand.Branch p) = k
  · have : cut k' = cut k := AlgHom.ext fun y =>
      congrArg (fun τ => (split p).cut τ y) h
    rw [this, nat, coin_scalar, cut_fold]
  · rw [nat, coin_scalar_ne h, cut_fold_ne _ h]

/-! ### Dual winds -/

open CharacterModule

section Character
variable {U V R : Type*} [AddCommGroup U] [AddCommGroup V] [CommRing R]
  [Module R U] [Module R V]

theorem dual_eval (f : U →ₗ[R] V) (c : CharacterModule V) (u : U) :
    dual f c u = c (f u) := rfl

theorem char_sum {ι : Type*} (s : Finset ι) (c : ι → CharacterModule U) (u : U) :
    (∑ i ∈ s, c i) u = ∑ i ∈ s, c i u :=
  AddMonoidHom.finsetSum_apply ..

theorem char_add (c d : CharacterModule U) (u : U) :
    (c+d) u = c u + d u := rfl

theorem char_zero (u : U) : (0 : CharacterModule U) u = 0 := rfl

theorem char_neg (c : CharacterModule U) (u : U) :
    (-c) u = -c u := rfl

theorem char_sub (c d : CharacterModule U) (u : U) :
    (c-d) u = c u - d u := rfl
end Character

theorem coin_dual : coin k (dualWinds s) = dual (coin k s) := by
  ext c x
  simp only [coin, dualWinds_apply, dual_eval, LinearMap.sum_apply, LinearMap.smul_apply,
    char_sum, CharacterModule.smul_apply, map_sum, map_smul]

/-! ### Restrict to a stable submodule -/

variable (U : Submodule (Λ p) M) (hU : ∀ a x, x ∈ U → s a x ∈ U)

def subWinds (hU : ∀ a x, x ∈ U → s a x ∈ U) : Winds p U where
  toFun a := LinearMap.restrict (s a) (fun x hx => hU a x hx)
  map_one' := by
    ext x
    change s 1 x = _
    rw [map_one]
    rfl
  map_mul' a b := by
    ext x
    change s (a*b) x = _
    rw [map_mul]
    rfl

theorem subWinds_apply (a) (x : U) :
    (subWinds s U hU a x : M) = s a x := rfl

theorem coin_mem_sub (hU : ∀ a x, x ∈ U → s a x ∈ U)
    (x) (hx : x ∈ U) : coin k s x ∈ U := by
  simp only [coin, LinearMap.sum_apply, LinearMap.smul_apply]
  exact U.sum_mem fun _ _ => U.smul_mem _ (hU _ x hx)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur
