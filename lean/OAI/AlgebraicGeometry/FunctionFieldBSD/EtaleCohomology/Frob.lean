module

public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.Topology.LocallyConstant.Basic

import OAI.NumberTheory.Transcendence.Arith.Local.Degree

/-!
# Finite-field Frobenius generates densely
-/

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.FiniteFrob

open OAI.NumberTheory.Transcendence Arith.Local Multiplicative

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    [Finite k] [IsAlgClosed Ω] [Algebra.IsAlgebraic k Ω]

variable (σ : Gal(Ω/k)) (hf : (∀ x, σ x = x ^ Nat.card k) ∨ (∀ x, σ x ^ Nat.card k = x))

include hf

lemma equiv_one : ∃ e : Multiplicative ZHat ≃ₜ* Gal(Ω/k), e (ofAdd 1) = σ := by
  rcases hf with h|h
  · refine ⟨FiniteFrob.equiv k Ω, ?_⟩
    rw [FiniteFrob.equiv_ofAdd_one]
    exact AlgEquiv.ext fun x => (FiniteFrob.arith_apply ..).trans (h x).symm
  let i : Multiplicative ZHat ≃ₜ* Multiplicative ZHat := ⟨MulEquiv.inv _,continuous_inv,continuous_inv⟩
  refine ⟨i.trans (FiniteFrob.equiv k Ω), ?_⟩
  change FiniteFrob.equiv k Ω (ofAdd 1)⁻¹ = σ
  rw [map_inv, FiniteFrob.equiv_ofAdd_one]
  exact AlgEquiv.ext fun x => (FiniteFrob.arith k Ω).injective
    (((FiniteFrob.arith k Ω).apply_symm_apply x).trans
     (((FiniteFrob.arith_apply ..).trans (h x)).symm))

public lemma dense : DenseRange (fun n : ℕ => σ ^ n) := by
  obtain ⟨e,rfl⟩ := equiv_one σ hf
  have h : DenseRange (fun n : ℕ => ofAdd (n : ZHat)) := ZHat.denseRange_natCast
  convert e.surjective.denseRange.comp h e.continuous using 1
  ext1 n
  rw [← map_pow, Function.comp_apply]
  change e (ofAdd (n • (1 : ZHat))) = _
  rw [nsmul_one]

public lemma shift (m : ℕ) [NeZero m] :
    ∃ s : Gal(Ω/k) → ZMod m, IsLocallyConstant s ∧
      (∀ a b, s (a * b) = s a + s b) ∧ s σ = 1 := by
  obtain ⟨e,rfl⟩ := equiv_one σ hf
  refine ⟨fun a => ZHat.mod m (e.symm a).toAdd, ?_, ?_, ?_⟩
  · exact (IsLocallyConstant.iff_continuous _).mpr ((ZHat.continuous_mod _).comp
      (show Continuous (fun a => (e.symm a).toAdd) from e.symm.continuous))
  · intros; simp
  · simp

end OAI.AlgebraicGeometry.FunctionFieldBSD.FiniteFrob
