module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Fr
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Wt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GalQP
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cycl
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Fields
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Fr.FrCycl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.BC.BC
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Propagate

/-!
# Hex weight theorem for the local Galois action on Betti cohomology

All primes. `eventually_weight`: given smooth `X`, `ℓ`,
degree `j`, and `ε > 0`, eventually for arithmetic Frobenius
the eigenvalues in this degree satisfy the expected weight bounds
up to `ε` (simultaneously for every embedding of the ℓ-adics in ℂ).
Also Corollary on non-occurrence of Tate eigenvalues.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight

open Filter Function TensorProduct Module
open BSD.Plate

variable {R : Type} [CommRing R] (X : QP R) (b : R →+* K)
  (ℓ : ℕ) [Fact ℓ.Prime]

/-- Approximate weight bounds simultaneously in all degrees;
sharp upper bound conditional on projectivity need only test
projectivity after BC to the given Qbar point. -/
theorem eventually_weight_all {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ f in Fr.filter, ∀ [Algebra ℚ_[ℓ] ℂ], ∀ (j : ℤ) z,
      End.HasEigenvalue (((X.gact_linear b ℚ_[ℓ] f.g).slice j).baseChange ℂ) z →
      z ≠ 0 ∧ j - ε ≤ wt f.q z ∧ wt f.q z ≤ 2 * j + ε ∧
      ((X.bc b).Proj → wt f.q z ≤ j + ε) := by
  exact Hex.weight_impl X b ℓ he

/-- Approximate weight bounds. -/
theorem eventually_weight (j : ℤ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ f in Fr.filter, ∀ [Algebra ℚ_[ℓ] ℂ], ∀ z,
      End.HasEigenvalue (((X.gact_linear b ℚ_[ℓ] f.g).slice j).baseChange ℂ) z →
      z ≠ 0 ∧ j - ε ≤ wt f.q z ∧ wt f.q z ≤ 2 * j + ε ∧
      (X.Proj → wt f.q z ≤ j + ε) := by
  filter_upwards [eventually_weight_all X b ℓ he] with _ h
  intro _ z hz
  obtain ⟨nz,lo,up,sharp⟩ := h j z hz
  exact ⟨nz,lo,up,fun p => sharp (p.bc _)⟩

section
variable {k : Type} [Field k] [Algebra k ℂ]
variable {V : Type} [AddCommGroup V] [Module k V]

private theorem climb (f : End k V) (a : k) (x : V)
    (h : f x = a • x) (hne : x ≠ 0) :
    End.HasEigenvalue (f.baseChange ℂ) (algebraMap k ℂ a) := by
  rw [End.hasEigenvalue_iff, Submodule.ne_bot_iff]
  refine ⟨(1:ℂ) ⊗ₜ x, End.mem_eigenspace_iff.mpr ?_, ?_⟩
  · rw [LinearMap.baseChange_tmul, h, smul_tmul', ← smul_tmul]
    simp [Algebra.smul_def]
  · exact (map_ne_zero_iff _ (BC.one_tmul_injective k ℂ)).mpr hne

end

theorem eventually_tate_constraint (j : ℤ) :
    ∀ᶠ f in Fr.filter, ∀ (n : ℤ) (x : X.B (arch b) ℚ_[ℓ]),
      (X.B (arch b) ℚ_[ℓ]).Deg j x →
      X.gact b ℚ_[ℓ] f.g x = (cycl ℚ_[ℓ] f.g).val ^ (-n) • x → x ≠ 0 →
      j ≤ 2*n ∧ n ≤ j ∧ (X.Proj → j = 2*n) := by
  obtain ⟨i⟩ := padic_emb ℓ
  let := i.toAlgebra
  filter_upwards [Fr.eventually_ne_p ℓ, eventually_weight X b ℓ j (ε := 1/2) (by norm_num)]
    with f hℓ hf
  intro n x hd hx nx
  specialize hf _ (climb _ _ (⟨x,hd⟩) (Subtype.ext hx)
    (fun t => nx (congrArg Subtype.val t)))
  rw [f.cycl_q hℓ, map_zpow₀] at hf
  rw [map_natCast, wt_self_zpow f.one_lt_q, Int.cast_neg, neg_mul_neg] at hf
  have recoil (n m : ℤ) (h : (n:ℝ) ≤ m + 1/2) : n ≤ m := by
    rw [← Int.lt_add_one_iff]
    exact_mod_cast h.trans_lt (show _ < m + (1:ℝ) by linarith only)
  have h₁ : j ≤ 2*n := recoil _ _ (by simpa using sub_le_iff_le_add.mp hf.2.1)
  have h₂ : 2*n ≤ 2*j := recoil _ _ (by simpa using hf.2.2.1)
  exact ⟨h₁, by omega, fun p => h₁.antisymm (recoil _ _ (by simpa using hf.2.2.2 p))⟩

/-- No Tate eigenvalue mimicking weight `2j` in a nonzero
proper degree `j` (for suitably chosen Galois element). -/
theorem no_tate (h : X.Proj) {j : ℤ} (hj : j ≠ 0) :
    ∃ g, ∀ x, (X.B (arch b) ℚ_[ℓ]).Deg j x →
      X.gact b ℚ_[ℓ] g x = (cycl ℚ_[ℓ] g).val ^ (-j) • x → x = 0 := by
  obtain ⟨f,hf⟩ := (eventually_tate_constraint X b ℓ j).exists
  refine ⟨f.g,fun x hd hx => by_contra fun nx => hj ?_⟩
  have := (hf j x hd hx nx).2.2 h
  omega

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight
