module

public import OAI.NumberTheory.Langlands.UDual.CompactCasimir
public import OAI.NumberTheory.Langlands.UOpsDual
public import OAI.LieTheory.Langlands.SmoothDefs
import OAI.NumberTheory.Langlands.UDual.CasimirBasic
import OAI.NumberTheory.Langlands.LieCompact
import OAI.NumberTheory.Langlands.UDual.Schur
import OAI.NumberTheory.Langlands.URep.UDiffBasic
import OAI.LieTheory.Langlands.Deriv
import OAI.LieTheory.Langlands.Ops
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Laplacian eigenfunctions. Dual Casimir
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open LieTheory.Langlands

open scoped ContDiff

variable {G : Type*} [Group G] [TopologicalSpace G]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ι κ : Type*} [Fintype ι]

section
variable (b : ι → LieAlg G)

/-- Sum of squares of left-invariant derivatives. -/
def leftLap (f : G → E) (g : G) : E :=
  ∑ i, leftDeriv (b i) (leftDeriv (b i) f) g

variable [IsMatrixLie G]

omit [IsMatrixLie G] in
private lemma deriv_sum {s : Finset κ} {f : κ → G → E} (h : ∀ k ∈ s, Smooth (f k))
    (X : LieAlg G) :
    leftDeriv X (fun g ↦ ∑ k ∈ s, f k g) = fun g ↦ ∑ k ∈ s, leftDeriv X (f k) g := by
  funext g
  refine (((IsC.sum h).isCAt g).hasDerivAt (by simp) X).unique ?_
  exact HasDerivAt.fun_sum fun k hk ↦ ((h k hk).isCAt g).hasDerivAt (by simp) X

lemma leftLap_sum {s : Finset κ} {f : κ → G → E} (h : ∀ k ∈ s, Smooth (f k))
    (g : G) :
    leftLap b (fun g ↦ ∑ k ∈ s, f k g) g = ∑ k ∈ s, leftLap b (f k) g := by
  simp only [leftLap, deriv_sum h]
  rw [Finset.sum_comm (s := s)]
  exact Finset.sum_congr rfl fun i _ ↦ congrFun
    (deriv_sum (fun k hk ↦ (h k hk).smooth_leftDeriv (b i)) _) g

omit [IsMatrixLie G] in
private lemma deriv_clm {f : G → E} (h : Smooth f) (L : E →L[ℝ] F) (X : LieAlg G) :
    leftDeriv X (fun g ↦ L (f g)) = fun g ↦ L (leftDeriv X f g) := by
  funext g
  refine (((h.clm L).isCAt g).hasDerivAt (by simp) X).unique ?_
  exact L.hasFDerivAt.comp_hasDerivAt _ ((h.isCAt g).hasDerivAt (by simp) X)

lemma leftLap_clm {f : G → E} (h : Smooth f) (L : E →L[ℝ] F) (g : G) :
    leftLap b (fun g ↦ L (f g)) g = L (leftLap b f g) := by
  simp only [leftLap, deriv_clm h, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ congrFun (deriv_clm (h.smooth_leftDeriv _) L _) g

end

namespace UDual

variable [IsCompactLie G] (ρ : UDual G) (b : OrthonormalBasis ι ℝ (LieAlg G))

lemma smooth_act (v : ρ.Space) : Smooth fun g ↦ ρ.act g v :=
  fun g ↦ (ρ.urep.contDiff_act g v).of_le le_top

lemma leftLap_act (v : ρ.Space) (g : G) :
    leftLap b (fun h ↦ ρ.act h v) g = (-(ρ.casimir : ℂ)) • (ρ.act g v) := by
  have d (w : ρ.Space) (X : LieAlg G) :
      leftDeriv X (fun h ↦ ρ.act h w) = fun h ↦ ρ.act h (ρ.diffAct X w) := by
    funext h
    exact (((ρ.smooth_act w).isCAt h).hasDerivAt (by simp) X).unique
      (ρ.urep.hasDerivAt_act h X w)
  simp only [leftLap, d]
  rw [← map_sum, sum_diffAct_sq, map_smul]

lemma leftLap_coeff (i j : Fin ρ.dim) (g : G) :
    leftLap b (ρ.coeff i j) g = -(ρ.casimir : ℂ) * (ρ.coeff i j g) := by
  let v : ρ.Space := EuclideanSpace.single j 1
  let L : ρ.Space →L[ℂ] ℂ := EuclideanSpace.proj i
  have he : ⇑(ρ.coeff i j) = fun h ↦ L.restrictScalars ℝ (ρ.act h v) :=
    funext fun h ↦ (ρ.urep.act_single _ i j).symm
  rw [he, leftLap_clm _ (ρ.smooth_act v), leftLap_act]
  exact map_smul L _ _

private lemma smooth_coeff' (i j : Fin ρ.dim) : Smooth (ρ.coeff i j) :=
  fun g ↦ (ρ.urep.contDiff_coeff i j g).of_le le_top

lemma leftLap_char (g : G) :
    leftLap b ρ.char g = -(ρ.casimir : ℂ) * ρ.char g := by
  change leftLap b (fun h ↦ ∑ i, ρ.coeff i i h) g = _ * ∑ i, ρ.coeff i i g
  rw [leftLap_sum _ (fun i _ ↦ ρ.smooth_coeff' i i), Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ ρ.leftLap_coeff b i i g

@[simp]
lemma casimir_dual : ρ.dual.casimir = ρ.casimir := by
  let e := stdOrthonormalBasis ℝ (LieAlg G)
  let L := Complex.conjCLE.toContinuousLinearMap
  have he : ρ.dual.char = fun g ↦ L (ρ.char g) :=
    funext fun g ↦ (ρ.char_dual g).trans (ρ.urep.char_inv g)
  have hs : Smooth ρ.char := IsC.sum (s := Finset.univ) (fun i _ ↦ ρ.smooth_coeff' i i)
  have h := ρ.dual.leftLap_char e 1
  rw [he, leftLap_clm _ hs, leftLap_char] at h
  change (starRingEnd ℂ) (_ * _) = _ * (starRingEnd ℂ) _ at h
  have hp : (ρ.dim : ℂ) ≠ 0 := by exact_mod_cast ρ.dim_pos.ne'
  rw [show ρ.char 1 = ρ.dim from ρ.urep.char_one, map_mul, map_neg, Complex.conj_ofReal, map_natCast] at h
  exact Complex.ofReal_injective (neg_injective (mul_right_cancel₀ hp h.symm))

end UDual
end OAI.NumberTheory.Langlands
