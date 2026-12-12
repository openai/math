module

public import OAI.NumberTheory.ABC.Curve.Hurwitz.Reduction
import OAI.NumberTheory.ABC.Curve.Hurwitz.TracePairing
import OAI.NumberTheory.Transcendence.Groups.Affine.Null

/-!
# Functions vanishing on one fiber

Fix a finite free affine algebra over `k[X]` and one of its fibers
`X=a`. Consider the ideal of functions vanishing at all points of
that fiber, or equivalently (by Nullstellensatz and the trace test),
the ideal of elements pairing into `(X-a)` with everything. Its
image in the reduction of the algebra has dimension the fiber deficit.

Here we use the algebraic Nullstellensatz in `Groups.Affine.Null`
and Mathlib's linear independence of characters.
-/

namespace OAI.NumberTheory.ABC.Curve.Hurwitz.Local

open Polynomial Module

variable {k A : Type*} [Field k] [CommRing A]
  [Algebra k A] [Algebra k[X] A] [IsScalarTower k k[X] A]

lemma map_parameter (a : k) (f : A →ₐ[k] k) :
    f (algebraMap k[X] A (X - C a)) = 0 ↔ f ∈ fiber A a := by
  rw [map_sub, map_sub, show C a = algebraMap k k[X] a from rfl,
    ← IsScalarTower.algebraMap_apply, f.commutes, sub_eq_zero]
  rfl

variable [CharZero k] [IsAlgClosed k]
  [Module.Free k[X] A] [Module.Finite k[X] A]

lemma trace_mem_iff (a : k) (x : A) :
    (∀ y : A, X - C a ∣ Algebra.traceForm k[X] A x y) ↔
    ∀ f : fiber A a, f.val x = 0 := by
  have : Algebra.FiniteType k A :=
    Algebra.FiniteType.trans (S := k[X]) inferInstance inferInstance
  rw [trace_test]
  simp_rw [← Ideal.mem_span_singleton]
  rw [← Ideal.mem_radical_iff, OAI.NumberTheory.Transcendence.Groups.mem_radical_iff_forall_algHom k k]
  simp_rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
    RingHom.mem_ker, map_parameter, Subtype.forall]

public theorem fiber_dimension {ι : Type*} [Fintype ι] (b : Basis ι k[X] A) (a : k) :
    (fiber A a).Finite ∧ ∃ W : Submodule k (ι → k),
      (fiber A a).ncard + finrank k W = finrank k[X] A ∧
      ∀ x, red b a x ∈ W ↔ ∀ y, X - C a ∣ Algebra.traceForm k[X] A x y := by
  classical
  -- Descend each evaluation functional f to the reduction.
  have he (f : fiber A a) : ∃ φ, (red b a).dualMap φ = f.val.toLinearMap := by
    rw [← LinearMap.mem_range, LinearMap.range_dualMap_eq_dualAnnihilator_ker,
      Submodule.mem_dualAnnihilator]
    intro x hx
    rw [LinearMap.mem_ker, red_eq_zero] at hx
    obtain ⟨y, rfl⟩ := hx
    change f.val _ = _
    rw [Algebra.smul_def, map_mul, (map_parameter a f.val).mpr f.property, zero_mul]
  choose φ hφ using he
  have hli : LinearIndependent k φ := by
    apply LinearIndependent.of_comp (red b a).dualMap
    rw [Function.comp_def, funext hφ]
    exact (linearIndependent_algHom_toLinearMap k A k).comp _ Subtype.val_injective
  have hfin := hli.finite
  let := Fintype.ofFinite (fiber A a)
  refine ⟨Set.finite_coe_iff.mp hfin,
    (Submodule.span k (Set.range φ)).dualCoannihilator, ?_, ?_⟩
  · rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
      ← finrank_span_eq_card hli, Subspace.finrank_add_finrank_dualCoannihilator_eq]
    rw [Module.finrank_fintype_fun_eq_card, finrank_eq_card_basis b]
  · intro x
    rw [← SetLike.mem_coe, Submodule.coe_dualCoannihilator_span, Set.mem_ofPred_eq,
      Set.forall_mem_range, trace_mem_iff]
    change (∀ f, ((red b a).dualMap (φ f)) x = 0) ↔ _
    simp_rw [hφ]
    rfl

end OAI.NumberTheory.ABC.Curve.Hurwitz.Local
