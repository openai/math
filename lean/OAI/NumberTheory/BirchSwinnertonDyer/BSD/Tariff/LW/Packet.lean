module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Tate.Reduction
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.FiniteTypeZ.Samples

/-!
# Fiberwise point estimate from the Tate packet argument
-/

set_option autoImplicit false

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tariff.LW

open AlgebraicGeometry CategoryTheory
open BSDSpec.Moon BSDSpec.Trace BSDSpec.Abelian
open BSD.Moon.Tate BSD.Moon BSD.Moon.Land

variable {k K : Type} [Field k] [Field K]
variable {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ]

lemma input [CharZero k] {Y : Scheme.{0}} [FiniteTypeZ Y]
    (η : Spec (.of k) ⟶ Y) :
    Input η ℓ 0 (.triv _) where
  semi := Rho.artin_triv.semisimple
  weak := (Rho.artin_triv.soft ℓ).char
  unram _ _ _ := rfl
  good := by
    have e (x : CP Y) : fiber η (.triv _) x = {1} := Rho.roots_triv _
    refine ⟨⟨fiber_bound, fun x => by simp [e]⟩,
      ⊥, inferInstance, fun x => ?_⟩
    rw [e]
    exact ⟨by simp, by simp [isIntegral_one], by simp⟩

private lemma projected {φ : Galois k →* Galois K}
    {W : Rho (Galois K)} {p : (Rho.triv (Galois k)) →ₗ[ℂ] W}
    (h : Projects φ (.triv _) W p) (hφ : Function.Surjective φ)
    (σ : Galois K) :
    W.char σ = 1 := by
  have hi : Function.Injective p := by
    rw [← LinearMap.ker_eq_bot]
    refine bot_unique (h.ker.trans (Submodule.span_le.mpr ?_))
    rintro _ ⟨g, -, x, rfl⟩
    exact sub_self x
  have i : (Rho.triv _).Iso (W.pull φ) := ⟨.mk
    (LinearEquiv.ofBijective p ⟨hi, h.surj⟩) (fun g => LinearMap.ext (h.equiv g))⟩
  obtain ⟨τ, rfl⟩ := hφ σ
  exact (congrFun i.char_eq τ).symm.trans (Rho.char_triv τ)

variable [Countable k] [Countable K] [Algebra K k] {d : ℕ}
variable {X B : Land} {η : spec k ⟶ X} {θ : spec K ⟶ B} {g : X ⟶ B}
variable [FiniteTypeZ X.scm] [FiniteTypeZ B.scm] {M : ℕ → Rho (Galois K)}
variable (s : Stage ℓ d η θ g)
variable (h : Packet (res K k) η.scm θ.scm g.scm ℓ 0 d (.triv _) M)

include s h

private lemma top (F : Type) [Field F] [Finite F] (y : Spec (.of F) ⟶ B.scm) :
    tracePt (fiber θ.scm (M (2*d))) y = (Nat.card F : ℂ) ^ d := by
  obtain ⟨σ, hσ⟩ := s.base.model.exists_lift (CP.atPt y)
  obtain ⟨p, hp⟩ := h.project
  rw [tracePt, (h.bounds.unram _).fiber_eq s.base.model hσ, Rho.sum_roots_pow]
  have e := projected hp s.onto (σ ^ CP.degPt y)
  rw [Rho.char_twist, MonoidHom.pow_apply, map_pow,
    hσ.cyclo_eq (s.inv.ne (CP.atPt y).fromCP),
    inv_pow, ← Nat.cast_pow, CP.pow_atPt, inv_pow] at e
  have : 0 < Nat.card F := Nat.card_pos
  exact ((inv_mul_eq_one₀ (show (Nat.card F : ℂ)^d ≠ 0 from
    pow_ne_zero _ (by exact_mod_cast this.ne'))).mp e).symm

omit s in
private lemma lower (i : ℕ) (hi : i < 2*d)
    (F : Type) [Field F] [Finite F] (y : Spec (.of F) ⟶ B.scm) :
    ‖tracePt (fiber θ.scm (M i)) y‖ ≤
      (M i).dim * (Nat.card F : ℝ) ^ ((d:ℝ) - 1/2) := by
  unfold tracePt
  refine (norm_multiset_sum_le _).trans
    ((Multiset.sum_le_card_nsmul _ ((Nat.card F : ℝ) ^ ((d:ℝ) - 1/2)) ?_).trans ?_)
  · simp only [Multiset.map_map, Multiset.mem_map]
    rintro _ ⟨z, hz, rfl⟩
    have b := h.bounds.lower i hi _ _ hz
    push_cast at b
    rw [show (0 + 2*(d:ℝ))/2 = (d:ℝ) by ring] at b
    rw [Function.comp_apply, norm_pow, ← CP.pow_atPt y, Nat.cast_pow,
      ← Real.rpow_natCast_mul (by positivity), mul_comm, Real.rpow_mul_natCast (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) b _
  · rw [Multiset.card_map, Multiset.card_map, fiber, Rho.card_roots, nsmul_eq_mul]

lemma estimate :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Type) [Field F] [Finite F]
      (y : Spec (.of F) ⟶ B.scm),
      |(Nat.card {x : Spec (.of F) ⟶ X.scm // x ≫ g.scm = y} : ℝ) -
        (Nat.card F : ℝ)^d| ≤ C * (Nat.card F : ℝ)^((d:ℝ)-1/2) := by
  refine ⟨∑ i ∈ Finset.range (2*d), ((M i).dim : ℝ), by positivity, ?_⟩
  intro F _ _ y
  have := FiniteTypeZ.finite X.scm F
  have e := h.pushes F y
  have one (x : Spec (.of F) ⟶ X.scm) :
      tracePt (fiber η.scm (.triv _)) x = 1 := by simp [tracePt, fiber, Rho.roots_triv]
  simp_rw [one] at e
  let := Fintype.ofFinite {x : Spec (.of F) ⟶ X.scm // x ≫ g.scm = y}
  rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, nsmul_eq_mul, mul_one, Finset.sum_range_succ, top s h,
    (even_two_mul _).neg_one_pow, one_mul] at e
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  push_cast
  rw [e, add_sub_cancel_right, Finset.sum_mul]
  exact (norm_sum_le _ _).trans <| Finset.sum_le_sum fun i hi => by
    simpa using lower h i (Finset.mem_range.mp hi) F y

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tariff.LW
