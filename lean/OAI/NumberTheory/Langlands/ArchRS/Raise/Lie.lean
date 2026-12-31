module

public import OAI.NumberTheory.Langlands.Arch.ArchWhittakerBasic
public import OAI.NumberTheory.Langlands.StdCharacter
public import OAI.NumberTheory.Langlands.LocalFieldReal
import OAI.NumberTheory.Langlands.LocalFieldArch
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import OAI.NumberTheory.Langlands.HilbRep.SmoothAction
import OAI.NumberTheory.Langlands.HilbRep.SmoothPlot
import OAI.NumberTheory.Langlands.LieUnits
import OAI.NumberTheory.Langlands.ParabolicLemmas
import OAI.NumberTheory.Langlands.ArchRS.Raise.Component

/-!
# Raising equal-rank integrals via Lie actions

Use the recurrence with actual Lie action, to get multiplication by
any archimedean component of det. In particular we get multiplication
by the determinant volume squared, to any power.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArchRS.Raise

open Matrix Arch MGL LieAlg

attribute [local instance low] archAlgebra

variable {m : ℕ} {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
  {π : HilbRep (MGL m K)}

local notation "Mat" => Matrix (Fin m) (Fin m) K

local instance : FiniteDimensional ℝ K := .of_locallyCompactSpace ℝ

local notation "c₀" => (2 * Real.pi * Complex.I : ℂ)

private lemma hasDerivAt (b : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (Real.fourierChar (t * b) : ℂ)) (c₀ * b) 0 := by
  simpa [Complex.real_smul, mul_comm] using!
    (Real.hasDerivAt_fourierChar _).scomp (0 : ℝ) ((hasDerivAt_id' 0).mul_const b)

section

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Exponentiating on a root subgroup. (Also see Bridge.exp_dir for a bundled direction.) -/
private lemma exp_single {i j : Fin m} (h : i ≠ j) (x : K) :
    exp ((equivUnits Mat).symm (single i j x)) = root h x := by
  have nil : single i j x ^ 2 = 0 := by
    rw [sq, single_mul_single_of_ne _ _ _ _ h.symm]
  apply Units.ext
  rw [exp_units, LieEquiv.apply_symm_apply, NormedSpace.exp_eq_tsum ℝ]
  dsimp only
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ, transvection]
  · intro k hk
    rw [pow_eq_zero_of_le (by rwa [Finset.mem_range, not_lt] at hk) nil, smul_zero]

private lemma cov (g : MGL m K) (v : π.Smooth) (X Y : Mat) (e : X * g.val = g.val * Y) :
    π.dρ ((equivUnits Mat).symm X) (π.sρ g v) = π.sρ g (π.dρ ((equivUnits Mat).symm Y) v) := by
  have h : Ad g⁻¹ ((equivUnits Mat).symm X) = (equivUnits Mat).symm Y := by
    apply (show Function.Injective (equivUnits Mat) from (equivUnits Mat).injective)
    rw [equivUnits_Ad, LieEquiv.apply_symm_apply, LieEquiv.apply_symm_apply, inv_inv,
      mul_assoc, e, ← mul_assoc, Units.inv_mul, one_mul]
  rw [π.dρ_sρ, h]

variable {T : π.Smooth →L[ℂ] ℂ}

private lemma diff (hstd : IsStdCharacter (stdCharacter K)) (hT : T ∈ wh (stdCharacter K) π)
    (i j : Fin m) (h : j < i) (L : π.Smooth →L[ℂ] ℂ) (v w : π.Smooth)
    (he : ∀ g : MGL m K, ∀ x, g.val = 1 + single j i x → L (π.sρ g v) = T (π.sρ g w)) (x : K) :
    L (π.dρ ((equivUnits Mat).symm (single j i x)) v) =
      if j.val + 1 = i.val then c₀ * Algebra.trace ℝ K x * L v else 0 := by
  -- On this root subgroup f = L(ρ(·)v) coincides with a Whittaker function.
  -- Thus f(t x) = exp(2πi t tr x · δ) f(0); now differentiate.
  let b := if j.val + 1 = i.val then Algebra.trace ℝ K x else 0
  have curve (t : ℝ) :
      L (π.sρ (exp (t • (equivUnits Mat).symm (single j i x))) v) =
      Real.fourierChar (t * b) * L v := by
    have h₀ : L v = T w := by simpa using he 1 0 (by simp)
    rw [← map_smul, smul_single, exp_single h.ne, he _ _ rfl, h₀]
    refine (hT ⟨_, root_mem_unip h _⟩ w).trans ?_
    rw [AddCharacter.whit_apply, hstd.arch]
    dsimp only [b]
    rw [simpleSum_root]
    split <;> simp [smul_eq_mul]
  have horb := π.hasDerivAt_orbit_clm L v ((equivUnits Mat).symm (single j i x))
  simp only [curve] at horb
  rw [horb.unique ((hasDerivAt b).mul_const _)]
  unfold b
  split
  · rfl
  · simp

end

variable (hstd : IsStdCharacter (stdCharacter K))
  {T : π.Smooth →L[ℂ] ℂ} (hT : T ∈ wh (stdCharacter K) π)
  (P : Submodule ℂ π.Smooth) (hp : ∀ X, ∀ v ∈ P, π.dρ X v ∈ P)
  (u : Submodule ℂ (MGL m K → ℂ))
  (hz : ∀ (σ : K →ₐ[ℝ] ℂ) (k : Fin m) (f : MGL m K → ℂ), f ∈ u →
    (fun g ↦ σ (lastRow g k) * f g) ∈ u)

include hstd hT hp hz

attribute [local instance 100] LieRing.ofAssociativeRing in
private lemma step (σ : K →ₐ[ℝ] ℂ) (a : MGL m K → ℂ)
    (h : ∀ v ∈ P, (fun g ↦ a g * coeff T v g) ∈ u) :
    ∀ v ∈ P, (fun g ↦ (σ g.val.det * a g) * coeff T v g) ∈ u := by
  cases m with
  | zero => simpa using h
  | succ n =>
    simp only [mul_assoc]
    refine component σ (·.val) P π.sρ T
      (π.dρLinear.comp (equivUnits _).symm.toLinearEquiv.toLinearMap) c₀ ?_
      (fun _ ↦ hp _) cov (diff hstd hT) u a ?_ h
    · exact mul_ne_zero (mul_ne_zero (by norm_num)
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
    · simpa only [lastRow_apply] using hz σ

/-- If a subspace stable by last-row coordinates contains all our Whittaker
functions, then it also contains their nonnegative even shifts. This works with any space
of smooth vectors stable by the Lie algebra; we'll use it for K-finite vectors. -/
public lemma nu_nat (h : ∀ v ∈ P, coeff T v ∈ u) (N : ℕ) :
    ∀ v ∈ P, (fun g ↦ nu (↑(2 * N) : ℂ) g * coeff T v g) ∈ u := by
  let d (g : MGL m K) := (‖g.val.det‖ : ℂ) ^ 2
  have e (g : MGL m K) : nu (↑(2 * N) : ℂ) g = d g ^ (absDegree K * N) := by
    rw [nu_apply, Complex.cpow_natCast, detNorm_eq_modulus, coe_modulus,
      Complex.ofReal_pow, ← pow_mul, mul_left_comm, pow_mul]
  suffices hh : ∀ n : ℕ, ∀ v ∈ P, (fun g ↦ d g ^ n * coeff T v g) ∈ u by
    simp only [e]
    exact hh _
  intro n
  induction n with
  | zero => simpa using h
  | succ n ih =>
    let σ : K →ₐ[ℝ] ℂ := { archEmb K with commutes' := archEmb_realHom K }
    let τ := Complex.conjAe.toAlgHom.comp σ
    have e' (g : MGL m K) : d g = σ g.val.det * τ g.val.det := by
      simpa only [norm_archEmb] using! (Complex.mul_conj' (archEmb K g.val.det)).symm
    simpa only [pow_succ', e', mul_assoc] using
      step hstd hT P hp u hz σ _ (step hstd hT P hp u hz τ _ ih)

end OAI.NumberTheory.Langlands.ArchRS.Raise
