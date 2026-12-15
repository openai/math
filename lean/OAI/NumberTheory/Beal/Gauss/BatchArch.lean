module

public import OAI.NumberTheory.Beal.Gauss.TensorTrials
public import OAI.NumberTheory.Beal.Gauss.Sign

set_option autoImplicit false

public section
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss.Trial
open Cone
open scoped BigOperators

variable {A K ν X : Type} [Field A] [Field K] {T : Trial A ν X}
    {i : K →+* A} {n : ℕ} {s : Finset (Fin n → X)}
    [Fintype X] [Nonempty X]

private theorem dim_card (T : Trial A ν X) [∀ j, Fintype (T.idx j)] [DecidableEq T.S] :
    (Fintype.card (s × (Fin n → ∀ j, T.idx j)) : ℝ) ≤ Real.exp (n * T.dim) := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_pi, Fintype.card_fin,
    dim, Real.exp_nat_mul, Real.exp_add, mul_pow, Real.exp_sum]
  simp_rw [Nat.card_eq_fintype_card]
  have h (j) : 0 < (Fintype.card (T.idx j) : ℝ) := by positivity
  rw [Real.exp_log (by positivity)]
  simp_rw [Real.exp_log (h _)]
  have hs : Fintype.card s ≤ Fintype.card X ^ n := by
    simpa using Fintype.card_subtype_le (fun x => x ∈ s)
  exact_mod_cast Nat.mul_le_mul_right _ hs

@[expose] def Typical (s : Finset (Fin n → X)) (ε : ℝ) :=
  ∀ w ∈ s, ∀ f : X → ℝ, (∀ x, 0 ≤ f x) →
    ∑ j, f (w j) ≤ n * (1+ε) * ((∑ x, f x) / Nat.card X)

private theorem batch_bound (R : Rows X) (r : ℝ) [Fintype (T.batchTape R r s).idx]
    (σ : A →+* ℂ) (z : ν → ℂ) {ε : ℝ} (hs : Typical s ε)
    (b : X → ℝ) (hb : ∀ x k,
      ‖MvPolynomial.eval₂Hom σ z (T.gears.coeff x k)‖ ≤ Real.exp (b x)) :
    anorm σ z (T.batchTape R r s).total ≤
      Real.exp (n * T.dim + n * (1+ε) * 𝔼 x, b x) := by
  classical
  let (j : T.S) := Fintype.ofFinite (T.idx j)
  obtain ⟨k,hk⟩ := T.gears_unit
  have hb0 (x) : 0 ≤ b x := by
    have h := hb x k
    rwa [hk, map_one, norm_one, Real.one_le_exp_iff] at h
  let enc (p : s × (Fin n → ∀ j, T.idx j)) : (T.batchTape R r s).idx :=
    fun j => ((T.listen R r).encode (p.1.val j), p.2 j)
  let D := Finset.univ.image enc
  have outside (a) (_ : a ∈ Finset.univ) (ha : a ∉ D) :
      ‖MvPolynomial.eval₂Hom σ z ((T.batchTape R r s).total a)‖ = 0 := by
    suffices (T.batchTape R r s).total a = 0 by rw [this, map_zero, norm_zero]
    by_contra h
    obtain ⟨w,hw,he⟩ := Fam.total_batch_ne (V := T.listen R r) T.gears a h
    exact ha (Finset.mem_image.mpr ⟨(⟨w,hw⟩,fun j => (a j).2),Finset.mem_univ _,
      funext fun j => Prod.ext (he j) rfl⟩)
  rw [anorm, ← Finset.sum_subset (Finset.subset_univ D) outside, Real.exp_add]
  apply le_trans _ (mul_le_mul_of_nonneg_right (show (D.card : ℝ) ≤ Real.exp (n*T.dim) from
    le_trans (by exact_mod_cast Finset.card_image_le) (dim_card (s := s) T))
    (Real.exp_pos _).le)
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun a ha => ?_
  obtain ⟨⟨⟨w,hw⟩,q⟩,_,rfl⟩ := Finset.mem_image.mp ha
  have e : (T.batchTape R r s).total (enc (⟨w,hw⟩,q)) = ∏ j, T.gears.coeff (w j) (q j) :=
    Fam.total_batch_encode T.gears (T.listen_sep R r) w hw q
  rw [e, map_prod, norm_prod]
  apply (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => hb (w j) (q j))).trans
  rw [← Real.exp_sum, Real.exp_le_exp, Finset.expect_eq_sum_div_card,
    Finset.card_univ, ← Nat.card_eq_fintype_card]
  exact hs w hw b hb0

theorem Arch.batch (R : Rows X) (r : ℝ) [Fintype (T.batchTape R r s).idx]
    {J : Type} [Fintype J] {sign : J → ν → Bool} {ρ M}
    (h : T.Arch i ρ M sign) {ε : ℝ} (hε : 0 < ε) (hs : Typical s ε) :
    SignArch i (T.batchTape R r s).total ρ
      (fun σ => n * ((1+ε) * M σ + T.dim)) sign := by
  intro σ z hz
  obtain ⟨b,hb,hm⟩ := h σ z hz
  have hk (j : J) (x) (k) :
      ‖MvPolynomial.eval₂Hom σ (signed (sign j) z) (T.gears.coeff x k)‖ ≤ Real.exp (b j x) := by
    change ‖MvPolynomial.eval₂Hom σ _ (∏ l, T.coeff l (k l) x)‖ ≤ _
    rw [map_prod, norm_prod]
    exact hb j x k
  apply (Finset.prod_le_prod₀ (fun _ _ => anorm_nonneg ..)
    (fun j _ => batch_bound R r _ _ hs (b j) (hk j))).trans
  rw [← Real.exp_sum, Real.exp_le_exp, Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul, ← Finset.mul_sum, ← Finset.card_mul_expect, Finset.card_univ]
  grw [hm]
  exact le_of_eq (by ring)

end OAI.NumberTheory.Beal.Gauss.Trial
