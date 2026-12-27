module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Flute.StatementsP8FluteGallery
public import Mathlib.LinearAlgebra.Trace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EmbeddingBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Aut
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Computing with the coefficient-field splitting

Existence and uniqueness, automorphisms, linear evaluations,
dimensions.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Flute

open scoped TensorProduct

variable {R : Type*} [Ring R] {E : Type} [Field E] [CharZero E]

lemma up_tmul (q : ℚ) (x : R) : up (q ⊗ₜ[ℤ] x) = (q : ℂ) ⊗ₜ[ℤ] x := rfl

lemma up_one_tmul (x : R) : up (1 ⊗ₜ[ℤ] x) = 1 ⊗ₜ[ℤ] x := by rw [up_tmul, Rat.cast_one]

variable [FiniteDimensional ℚ E] {ρ : E →ₐ[ℚ] ℚ ⊗[ℤ] R} {e : (E →ₐ[ℚ] ℂ) → ℂ ⊗[ℤ] R}

namespace Gallery

lemma equation (h : Gallery ρ e) (x : E) : ∑ σ, σ x • e σ = up (ρ x) := by
  rw [← h.eq, finsum_eq_sum_of_fintype]

lemma e_sum (h : Gallery ρ e) : ∑ σ, e σ = 1 := by simpa using h.equation 1

lemma up_mul (h : Gallery ρ e) (x : E) (σ) : up (ρ x) * e σ = σ x • e σ := by
  rw [← h.equation, Finset.sum_mul, Finset.sum_eq_single σ]
  · rw [smul_mul_assoc, h.idem]
  · exact fun τ _ hne => by rw [smul_mul_assoc, h.ortho hne, smul_zero]
  · simp

lemma mul_up (h : Gallery ρ e) (σ) (x : E) : e σ * up (ρ x) = σ x • e σ := by
  rw [← h.equation, Finset.mul_sum, Finset.sum_eq_single σ]
  · rw [mul_smul_comm, h.idem]
  · exact fun τ _ hne => by rw [mul_smul_comm, h.ortho hne.symm, smul_zero]
  · simp

lemma left_eigen_ortho (h : Gallery ρ e) (y : ℂ ⊗[ℤ] R) {σ : E →ₐ[ℚ] ℂ}
    (hy : ∀ x, up (ρ x) * y = σ x • y) {τ} (hne : τ ≠ σ) :
    e τ * y = 0 := by
  by_contra hbad
  refine hne (DFunLike.ext _ _ fun x => smul_left_injective ℂ hbad ?_)
  dsimp only
  rw [← smul_mul_assoc, ← h.mul_up, mul_assoc, hy, mul_smul_comm]

lemma unique {d} (h : Gallery ρ e) (k : Gallery ρ d) : e = d := by
  funext σ
  have h0 {σ τ} (hne : σ ≠ τ) := h.left_eigen_ortho (d τ) (k.up_mul · τ) hne
  have h1 : e σ * d σ = e σ := calc
    _ = e σ * ∑ τ, d τ := by
      rw [Finset.mul_sum, Finset.sum_eq_single σ]
      · exact fun τ _ hne => h0 hne.symm
      · simp
    _ = _ := by rw [k.e_sum, mul_one]
  calc
    e σ = (∑ τ, e τ) * d σ := by
      rw [Finset.sum_mul, Finset.sum_eq_single σ, h1]
      · exact fun τ _ hne => h0 hne
      · simp
    _ = _ := by rw [h.e_sum, one_mul]

open BSD.Common in
lemma exists_unique (ρ : E →ₐ[ℚ] ℚ ⊗[ℤ] R) : ∃! e, Gallery ρ e := by
  classical
  let f := AlgHom.liftEquiv ℚ ℂ E (ℂ ⊗[ℤ] R) (up.comp ρ)
  let g := embeddingEquiv ℚ E ℂ
  let h := f.comp g.symm.toAlgHom
  let d (σ τ : E →ₐ[ℚ] ℂ) : ℂ := if σ = τ then 1 else 0
  let e σ := h (d σ)
  suffices b : Gallery ρ e from ⟨e,b,fun _ k => unique k b⟩
  refine ⟨fun σ => ?_, ?_, fun x => ?_⟩
  · unfold e
    rw [← map_mul]; congr 1; ext τ; simp [d]
  · intro σ τ hne
    have : d σ * d τ = 0 := by
      ext μ
      by_cases hm : σ = μ
      · simp [d, ← hm, hne.symm]
      · simp [d, hm]
    unfold e
    rw [← map_mul, this, map_zero]
  · have : ∑ σ, σ x • d σ = g (1 ⊗ₜ[ℚ] x) := by
      funext τ
      simp [d, g]
    unfold e
    simp_rw [finsum_eq_sum_of_fintype, ← map_smul, ← map_sum, this]
    rw [show h _ = f (1 ⊗ₜ[ℚ] x) from congrArg f (g.symm_apply_apply _)]
    simp [f]

variable (ω : ℂ ≃+* ℂ)

def perm : Equiv.Perm (E →ₐ[ℚ] ℂ) :=
  AlgEquiv.arrowCongr .refl { ω with commutes' := fun q => map_ratCast ω q }

def twist : ℂ ⊗[ℤ] R →ₐ[ℚ] ℂ ⊗[ℤ] R :=
  Algebra.TensorProduct.map
    { ω.toRingHom with commutes' := fun q => map_ratCast ω q } (.id _ _)

lemma twist_tmul (z : ℂ) (x : R) : twist ω (z ⊗ₜ[ℤ] x) = ω z ⊗ₜ[ℤ] x := rfl

lemma twist_up (x : ℚ ⊗[ℤ] R) : twist ω (up x) = up x := by
  induction x with
  | tmul => rw [up_tmul, twist_tmul, map_ratCast]
  | add _ _ h k => simp only [map_add, h, k]

lemma twist_smul (z : ℂ) (x : ℂ ⊗[ℤ] R) : twist ω (z • x) = ω z • twist ω x := by
  induction x with
  | tmul => simp [TensorProduct.smul_tmul', twist_tmul]
  | add _ _ h k => simp only [smul_add, map_add, h, k]

lemma conjugate (h : Gallery ρ e) (σ) : twist ω (e σ) = e (perm ω σ) := by
  let p := perm (E := E) ω
  let d τ := twist ω (e (p.symm τ))
  suffices k : Gallery ρ d by simpa [d] using congrFun (k.unique h) (p σ)
  refine ⟨fun τ => ?_, ?_, fun x => ?_⟩
  · unfold d; rw [← map_mul, h.idem]
  · intro σ τ hne; unfold d
    rw [← map_mul, h.ortho (p.symm.injective.ne hne), map_zero]
  · unfold d
    rw [finsum_eq_sum_of_fintype, ← Equiv.sum_comp p]
    simp only [Equiv.symm_apply_apply]
    change ∑ τ : E →ₐ[ℚ] ℂ, ω (τ x) • twist ω (e τ) = _
    simp_rw [← twist_smul, ← map_sum, h.equation, twist_up]

end Gallery

lemma exists_transport (σ τ : E →ₐ[ℚ] ℂ) : ∃ ω : ℂ ≃+* ℂ, ∀ x, ω (σ x) = τ x := by
  have : Countable E := (Module.finBasis ℚ E).equivFun.injective.countable
  exact BSD.Modular.Geo.exists_complex_equiv_ext σ.toRingHom τ.toRingHom σ.injective τ.injective

lemma exists_extend {F : IntermediateField ℚ ℂ} [FiniteDimensional ℚ F]
    (τ : F →ₐ[ℚ] ℂ) : ∃ ω : ℂ ≃+* ℂ, ∀ x : F, ω x = τ x :=
  exists_transport F.val τ

namespace Gallery

lemma steady (h : Gallery ρ e) (l : ℂ ⊗[ℤ] R →ₗ[ℂ] ℂ)
    (hl : ∀ x, ∃ q : ℚ, l (1 ⊗ₜ[ℤ] x) = q)
    (he : ∀ σ, ∃ q : ℚ, l (e σ) = q) (σ) :
    l (e σ) * Module.finrank ℚ E = l 1 := by
  have h0 (ω : ℂ ≃+* ℂ) (x) : l (twist ω x) = ω (l x) := by
    induction x with
    | tmul z r =>
      obtain ⟨q,hq⟩ := hl r
      have : z ⊗ₜ[ℤ] r = z • 1 ⊗ₜ[ℤ] r := by simp [TensorProduct.smul_tmul']
      rw [this, twist_smul, twist_tmul, map_one, map_smul, map_smul, hq]
      simp
    | add _ _ h k => simp only [map_add, h, k]
  have h1 (τ) : l (e τ) = l (e σ) := by
    obtain ⟨ω,hω⟩ := exists_transport σ τ
    have hp : perm ω σ = τ := AlgHom.ext hω
    obtain ⟨q,hq⟩ := he σ
    rw [← hp, ← h.conjugate, h0, hq, map_ratCast]
  calc
    _ = ∑ _τ : E →ₐ[ℚ] ℂ, l (e σ) := by simp [AlgHom.card, mul_comm]
    _ = ∑ τ, l (e τ) := Finset.sum_congr rfl fun _ _ => (h1 _).symm
    _ = _ := by rw [← map_sum, h.e_sum]

lemma balanced (h : Gallery ρ e) {V : Type*} [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] (f : ℂ ⊗[ℤ] R →ₐ[ℂ] Module.End ℂ V)
    (hf : ∀ x, ∃ q : ℚ, LinearMap.trace ℂ V (f (1 ⊗ₜ[ℤ] x)) = q) (σ) :
    Module.finrank ℂ (f (e σ)).range * Module.finrank ℚ E = Module.finrank ℂ V := by
  let l := (LinearMap.trace ℂ V).comp f.toLinearMap
  have ht (τ) : l (e τ) = Module.finrank ℂ (f (e τ)).range :=
    (LinearMap.IsIdempotentElem.isProj_range _ (IsIdempotentElem.map (h.idem τ) f)).trace
  have hr (τ) : ∃ q : ℚ, l (e τ) = q :=
    ⟨Module.finrank ℂ (f (e τ)).range, by rw [Rat.cast_natCast, ht]⟩
  have hi : l 1 = Module.finrank ℂ V := by simp [l, LinearMap.trace_one]
  have := h.steady l hf hr σ
  rw [ht, hi] at this
  exact_mod_cast this

end Gallery
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Flute
