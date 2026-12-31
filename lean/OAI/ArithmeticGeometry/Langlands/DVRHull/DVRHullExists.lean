module

public import OAI.ArithmeticGeometry.Langlands.DVRHull
import Mathlib.RingTheory.AdicCompletion.Completeness

/-!
# Existence of DVR hulls by adic completion
-/

set_option autoImplicit false

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.DVRHull

open AdicCompletion

variable {R A k : Type} [CommRing R] [CommRing A] [Field k]
variable [Algebra R A] [Algebra R k]
variable {θ : A →ₐ[R] k} {t : A}

private theorem pow_nonzero [IsDomain A] (h : PrincipalPoint θ t) (ht : t ≠ 0) (n : ℕ) :
    algebraMap A (AdicCompletion (Ideal.span {t}) A) t ^ n ≠ 0 := by
  intro e
  rw [← map_pow, AdicCompletion.algebraMap_apply, Algebra.algebraMap_self_apply] at e
  have e' := congrArg (evalₐ _ (n + 1)) e
  rw [evalₐ_of, _root_.map_zero, Ideal.Quotient.eq_zero_iff_mem, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton, pow_succ] at e'
  obtain ⟨u, hu⟩ := e'
  apply h.not_isUnit
  refine isUnit_of_mul_isUnit_left (show IsUnit (t * u) from ?_)
  have : t * u = 1 := mul_left_cancel₀ (pow_ne_zero n ht) (by rw [← mul_assoc, ← hu, mul_one])
  rw [this]; exact isUnit_one

private theorem exists_dvr [IsDomain A] (h : PrincipalPoint θ t) (ht : t ≠ 0) :
    ∃ (O : Type) (_ : CommRing O) (_ : Algebra R O)
      (i : A →ₐ[R] O) (res : O →ₐ[R] k), (∀ a, res (i a) = θ a) ∧ CompleteDVR res (i t) := by
  let I := Ideal.span {t}
  let O := AdicCompletion I A
  let i := IsScalarTower.toAlgHom R A O
  have hm : Ideal.map (algebraMap A O) I = Ideal.span {i t} := by
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  have hfg : I.FG := Submodule.fg_span_singleton _
  let q := Ideal.Quotient.liftₐ I θ fun a ha => (h.eq_zero_iff a).mpr (Ideal.mem_span_singleton.mp ha)
  have hq (x) : q x = 0 ↔ x = 0 := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    change θ a = 0 ↔ _
    rw [h.eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  let res := q.comp ((evalOneₐ I).restrictScalars R)
  have hr (a) : res (i a) = θ a := by
    change q (evalOneₐ I (algebraMap A O a)) = _
    rw [AdicCompletion.algebraMap_apply, Algebra.algebraMap_self_apply, evalOneₐ_of]
    rfl
  refine ⟨O, inferInstance, inferInstance, i, res, hr, {
    surjective := fun y => (h.surjective y).imp' i (fun a ha => (hr a).trans ha)
    eq_zero_iff := ?_
    adic := ?_
    pow_ne_zero := pow_nonzero h ht }⟩
  · intro x
    change q ((evalOneₐ I).toRingHom x) = 0 ↔ _
    rw [hq, ← RingHom.mem_ker, ker_evalOneₐ_eq_map _ hfg, hm, Ideal.mem_span_singleton]
  · rw [← hm, IsAdicComplete.map_algebraMap_iff]
    exact AdicCompletion.isAdicComplete hfg

/-- Existence of the hull and fraction field. -/
public theorem nonempty [IsDomain A] (h : PrincipalPoint θ t) (ht : t ≠ 0) :
    Nonempty (DVRHull θ t) := by
  obtain ⟨O, _, _, i, r, hr, hd⟩ := exists_dvr h ht
  have := hd.domain
  exact ⟨{
    O := O
    K := FractionRing O
    ι := i
    res := r
    res_ι := hr
    dvr := hd
    base := h }⟩

end OAI.ArithmeticGeometry.Langlands.DVRHull
