module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.Spec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.Spectral
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Derived statements of the finite-field Frobenius polynomial theorem

Dot notation: obtain a `Result G` via `FFPoly.result h` where `h : G.Good`.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Polynomial

variable {k Ω : Type} [Field k] [Field Ω]

lemma exists_ell (k : Type*) [Field k] : ∃ ℓ : ℕ, Fact ℓ.Prime ∧ (ℓ : k) ≠ 0 := by
  by_cases h : (2 : k) = 0
  · refine ⟨3, ⟨by decide⟩, ?_⟩
    rw [show ((3:ℕ):k) = 2+1 by norm_num, h, zero_add]; exact one_ne_zero
  exact ⟨2, ⟨by decide⟩, by simpa⟩

section
variable [Finite k]

lemma fixes_arith (i : k →+* Ω) (σ : Ω →+* Ω) (hσ : ∀ x, σ x = x ^ Nat.card k) :
    (Sp.pt i).map σ = Sp.pt i := by
  let := Fintype.ofFinite k
  rw [Sp.pt_map]
  refine congrArg Sp.pt (RingHom.ext fun x => ?_)
  rw [RingHom.comp_apply, hσ, ← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card]

lemma fixes_geo (i : k →+* Ω) (σ : Ω →+* Ω) (hσ : ∀ x, (σ x)^Nat.card k = x) :
    (Sp.pt i).map σ = Sp.pt i := by
  let := Fintype.ofFinite k
  rw [Sp.pt_map]
  refine congrArg Sp.pt (RingHom.ext fun x => ?_)
  have h := hσ (i x)
  rwa [← map_pow, ← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card] at h

lemma exists_arith (i : k →+* Ω) :
    ∃ σ : Ω →+* Ω, ∀ x, σ x = x ^ Nat.card k := by
  let := Fintype.ofFinite k
  let := i.toAlgebra
  exact ⟨FiniteField.frobeniusAlgHom k Ω, fun x => by rw [Nat.card_eq_fintype_card]; rfl⟩

lemma exists_geo [IsAlgClosed Ω] (i : k →+* Ω) :
    ∃ σ : Ω →+* Ω, ∀ x, (σ x)^Nat.card k = x := by
  obtain ⟨σ,hσ⟩ := exists_arith i
  have h : Function.Surjective σ := fun y => by
    obtain ⟨x,rfl⟩ := IsAlgClosed.exists_pow_nat_eq y (Nat.card_pos (α := k))
    exact ⟨x, hσ _⟩
  let e := RingEquiv.ofBijective σ ⟨σ.injective, h⟩
  exact ⟨e.symm, fun x => (hσ _).symm.trans (e.apply_symm_apply _)⟩

end

namespace Result

variable {G : AGp (Sp k)} (r : Result G)
include r

theorem monic : (poly G).Monic := r.byCounts.monic

theorem tr_eq : (tr G : ℂ) = ((poly G).aroots ℂ).sum := by
  change (algebraMap ℚ ℂ) (-(poly G).nextCoeff) = _
  rw [map_neg, ← nextCoeff_map_eq, (IsAlgClosed.splits _).nextCoeff_eq_neg_sum_roots_of_monic
      (r.monic.map _), neg_neg]

theorem factor :
    (poly G).reverse.map (algebraMap ℚ ℂ) =
      (((poly G).aroots ℂ).map (fun α => 1 - C α * X)).prod := by
  rw [Spectral.map_reverse]
  exact Spectral.reverse_prod_roots (r.monic.map _)

end Result

theorem card_roots (G : AGp (Sp k)) : ((poly G).aroots ℂ).card = (poly G).natDegree := by
  rw [aroots, ← (IsAlgClosed.splits _).natDegree_eq_card_roots, natDegree_map]

namespace Result

variable {G : AGp (Sp k)} (r : Result G)
include r

theorem reverse_eval_zero : (poly G).reverse.eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero, coeff_zero_reverse]
  exact r.monic

section
variable [Finite k]

theorem eval_one {d : ℕ} (hd : ∀ x, G.alg.π.rdim x = d) :
    (poly G).eval 1 = (Nat.card G.ratPt : ℚ) / (Nat.card k : ℚ)^d := by
  apply (algebraMap ℚ ℂ).injective
  rw [← Spectral.eval_one_reverse, ← eval_map_apply, r.factor, map_one,
      map_div₀, map_pow, map_natCast, map_natCast, eval_multiset_prod]
  simpa using r.byCounts.count hd (RingHom.id k) 1 (pow_one _).symm

theorem arithPoly_eval_one (h : G.AbVar) {d : ℕ} (hd : ∀ x, G.alg.π.rdim x = d) :
    (arithPoly G).eval 1 = (Nat.card G.ratPt : ℚ) := by
  have : 0 < Nat.card k := Nat.card_pos
  have ne : (Nat.card k : ℚ)^d ≠ 0 := by positivity
  rw [arithPoly, eval_mul, eval_C, r.eval_zero h hd, inv_inv, Spectral.eval_one_reverse,
      r.eval_one hd, mul_div_cancel₀ _ ne]
end

variable [IsAlgClosed Ω] (i : k →+* Ω) (ℓ : ℕ) [Fact ℓ.Prime]
variable (hℓ : (ℓ : k) ≠ 0)
include hℓ

theorem finiteV : Module.Finite ℚ_[ℓ] (Tate.V (G.pt (Sp.pt i)) ℓ) :=
  Tate.finiteV _ ℓ (r.torsion_finite i ℓ hℓ)

theorem trace (σ : Ω →+* Ω) (hσ : ∀ x, (σ x)^Nat.card k = x)
    (h : (Sp.pt i).map σ = Sp.pt i) :
    (tr G : ℚ_[ℓ]) = LinearMap.trace ℚ_[ℓ] _ (Tate.map ℓ (G.map σ h)) := by
  have := r.finiteV i ℓ hℓ
  rw [Spectral.trace_eq, ← r.geo i ℓ hℓ σ hσ h, nextCoeff_map_eq, ← map_neg]
  rfl

theorem det (σ : Ω →+* Ω) (hσ : ∀ x, (σ x)^Nat.card k = x)
    (h : (Sp.pt i).map σ = Sp.pt i) (t : ℚ_[ℓ]) :
    ((poly G).reverse.map (algebraMap ℚ ℚ_[ℓ])).eval t =
      LinearMap.det (1 - t • Tate.map ℓ (G.map σ h)) := by
  have := r.finiteV i ℓ hℓ
  rw [Spectral.map_reverse, r.geo i ℓ hℓ σ hσ h, Spectral.eval_reverse_charpoly]

theorem arith [Finite k] (σ : Ω →+* Ω) (hσ : ∀ x, σ x = x^Nat.card k)
    (h : (Sp.pt i).map σ = Sp.pt i) :
    letI := r.finiteV i ℓ hℓ
    (arithPoly G).map (algebraMap ℚ ℚ_[ℓ]) = (Tate.map ℓ (G.map σ h)).charpoly := by
  have := r.finiteV i ℓ hℓ
  obtain ⟨τ, hτ⟩ := exists_geo i
  have hfix := fixes_geo i τ hτ
  have hcomp : τ.comp σ = RingHom.id _ := RingHom.ext (fun x => by
    rw [RingHom.comp_apply, hσ, map_pow, hτ]; rfl)
  have hm : (G.map τ hfix).comp (G.map σ h) = AddMonoidHom.id _ := by
    apply AddMonoidHom.ext
    intro x
    rw [AddMonoidHom.comp_apply, AGp.map_map]
    exact (DFunLike.congr_fun (AGp.map_congr hcomp) x).trans (AGp.map_id x)
  rw [arithPoly, Polynomial.map_mul, map_C, map_inv₀, ← eval_map_apply, map_zero,
    Spectral.map_reverse, r.geo i ℓ hℓ τ hτ hfix]
  apply Spectral.charpoly_inverse
  rw [Module.End.mul_eq_comp, ← Tate.map_comp, hm, Tate.map_id]
  rfl

end Result

end OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly
