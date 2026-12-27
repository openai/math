module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Flute.Note
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Models
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Flute.BSDP8FluteGallery
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.ComparatorTwist
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Rank
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Rank and symmetry for coefficient-field splittings
-/

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Flute

open CategoryTheory Abelian BSD BSD.Common
open scoped TensorProduct

variable {k E : Type} [Field k] [NumberField k] [Field E] [CharZero E] [FiniteDimensional ℚ E]

private lemma mult (A : AV k) (e : A.spec.Coeff) :
    multiplicity A.spec e (unit k).ρ =
      Module.finrank ℂ (A.ptAction ℂ (algebraMap k k) (coeffEquiv _ e)).range := by
  let := A.fg (algebraMap k k)
  let := Fintype.ofFinite Gal(k/k)
  have hcard : Nat.card Gal(k/k) = 1 := Nat.card_unique
  let : Invertible (↑(Nat.card Gal(k/k)) : ℂ) := invertibleOfNonzero (by rw [hcard];norm_num)
  rw [multiplicity_eq, AV.twistMultiplicity]
  apply Nat.cast_injective (R := ℂ)
  rw [← Representation.card_inv_mul_sum_char_mul_char_eq_finrank,
    Finset.sum_eq_single_of_mem 1 (Finset.mem_univ _)
      (fun _ _ h => (h (Subsingleton.elim ..)).elim),
    inv_one, Representation.char_one, Representation.char_one]
  have : Module.finrank ℂ (unit k) = 1 := Module.finrank_self _
  rw [this,hcard]; simp

variable {A : Points k} {ρ : E →ₐ[ℚ] ℚ ⊗[ℤ] End A} {e : (E →ₐ[ℚ] ℂ) → A.Coeff}

omit [NumberField k] in
private lemma con (h : Gallery ρ e) (ω : ℂ ≃+* ℂ)
    (σ σ' : E →ₐ[ℚ] ℂ) (h' : ∀ x, σ' x = ω (σ x)) :
    Models.conjugate A ω (e σ) = e σ' := by
  have : σ' = Gallery.perm ω σ := AlgHom.ext h'
  subst σ'
  exact h.conjugate ω σ

private lemma independent (M : Models) (hA : A.IsAV) (h : Gallery ρ e) (σ τ) :
    multiplicity A (e σ) (unit k).ρ = multiplicity A (e τ) (unit k).ρ := by
  obtain ⟨ω,hω⟩ := exists_transport τ σ
  rw [← con h ω τ σ (fun x => (hω x).symm)]
  refine ((M.twists A _ (unit k).ρ hA (h.idem τ)).symmetry ω (unit k).ρ ?_).1
  intro g
  rw [Subsingleton.elim g 1, Representation.char_one, map_natCast]

private lemma rank (M : Models) (A : AV k) {ρ : E →ₐ[ℚ] ℚ ⊗[ℤ] End A.spec}
    {e} (h : Gallery ρ e) (σ) :
    multiplicity A.spec (e σ) (unit k).ρ * Module.finrank ℚ E = A.spec.rank := by
  let f := (A.ptAction ℂ (algebraMap k k)).comp (coeffEquiv _).toAlgHom
  let := A.fg (algebraMap k k)
  let tr := LinearMap.trace ℂ (ℂ ⊗[ℤ] A.pts k)
  let m : ℂ := multiplicity A.spec (e σ) (unit k).ρ
  have t (τ) : tr (f (e τ)) = m := by
    unfold m
    rw [independent M A.spec_isAV h σ τ, mult]
    exact (LinearMap.IsIdempotentElem.isProj_range _
      (IsIdempotentElem.map (h.idem τ) f)).trace
  have hr : tr 1 = A.spec.rank := by
    exact (LinearMap.trace_one ..).trans (congrArg _ (A.finrank_tensor_pts ℂ))
  apply Nat.cast_injective (R := ℂ)
  rw [← hr, ← map_one f, ← h.e_sum, map_sum, map_sum]
  simp only [t]
  simp [m, AlgHom.card, mul_comm]

omit [NumberField k] in
private lemma comm (K : Type) [Field K] [Algebra k K] (ω : ℂ ≃+* ℂ) (x : A.Coeff) :
    over A K (Models.conjugate A ω x) =
      Models.conjugate (A.over K) ω (over A K x) := by
  induction x using _root_.TensorProduct.inductionOn with
  | add _ _ h k => simp only [map_add, h, k]
  | tmul => rfl

public lemma scale (M : Models) (hA : A.IsAV) : Scale A ρ where
  split := Gallery.exists_unique _
  trivial _ := rank M hA.av
  symmetry := by
    intro e h ω σ σ' h' K F _ _ _ _ _ _ _ τ τ' hτ
    rw [← con h ω σ σ' h', comm]
    exact ((M.twists (A.over K) (over A K (e σ)) τ.ρ (hA.bc _)
      (IsIdempotentElem.map (h.idem σ) _)).symmetry ω τ'.ρ hτ).1

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Flute
