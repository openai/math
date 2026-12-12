module

public import OAI.NumberTheory.Transcendence.Groups.Lie.Nil
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import OAI.NumberTheory.Transcendence.Shared.Grid.Matrix
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Unipotent one-parameter groups

An interface to the previous `nilLog`/exp results.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi
open OAI.NumberTheory.Transcendence Groups Matrix Set Filter _root_.Topology
open scoped Matrix.Norms.Operator

variable {n : Type} [Fintype n] [DecidableEq n]

structure Stream (n : Type) [Fintype n] [DecidableEq n] where
  f : ℂ → GL n ℂ
  reg : Regular f
  zero : f 0 = 1
  add (x y) : f (x+y) = f x * f y

namespace Stream

variable (U : Stream n)

def hom : Multiplicative ℂ →* GL n ℂ where
  toFun := U.f ∘ Multiplicative.toAdd
  map_one' := U.zero
  map_mul' _ _ := U.add ..

lemma hom_reg : Regular U.hom := U.reg.comp regular_toAdd

lemma unip (x) : IsUnip (U.f x) :=
  U.hom_reg.isUnip_additive (Multiplicative.ofAdd x)

abbrev N := nilLog (U.f 1)

lemma nil : IsNilpotent U.N := isNilpotent_nilLog (U.unip _)

lemma log (x) : nilLog (U.f x) = x • U.N := by
  have h := nilLog_additive _ U.hom_reg (Multiplicative.ofAdd x)
  rw [additiveDeriv_eq _ U.hom_reg] at h
  exact h

lemma nil_exp (x) : nilExp (x • U.N) = U.f x := by
  rw [← U.log,nilExp_nilLog (U.unip x)]

open NormedSpace

-- As in OAI.NumberTheory.Transcendence.IteratedPeriods.MonLog
lemma as_exp (x) : (U.f x).val = exp (x • U.N) :=
  let h := U.nil.smul x
  (congrArg Units.val (U.nil_exp x)).symm.trans ((nilExp_val_sum h).trans
    (Grid.exp_of_pow_zero ℚ (isNilpotent_iff_pow_card.mp h)).symm)

lemma deriv (x) :
    HasDerivAt (fun y => (U.f y).val) ((U.f x).val * U.N) x := by
  simp_rw [U.as_exp]
  exact hasDerivAt_exp_smul_const ..

lemma deriv' (x) :
    HasDerivAt (fun y => (U.f y).val) (U.N * (U.f x).val) x := by
  simp_rw [U.as_exp]
  exact hasDerivAt_exp_smul_const' ..

lemma deriv_zero : HasDerivAt (fun y => (U.f y).val) U.N 0 := by
  simpa only [U.zero,Units.val_one,one_mul] using U.deriv 0

lemma conj {g : GL n ℂ} {a} (e : g * U.f 1 * g⁻¹ = U.f a) :
    g.val * U.N * g⁻¹.val = a • U.N := by
  rw [← U.log,← e,nilLog_conj]

lemma neg (x) : U.f (-x) = (U.f x)⁻¹ :=
  map_inv U.hom (Multiplicative.ofAdd x)

lemma expanded (x) :
    (U.f x).val = ∑ i ∈ Finset.range (Fintype.card n),
      (x^i / (i.factorial:ℂ)) • U.N^i := by
  rw [U.as_exp,Grid.exp_of_pow_zero ℂ (isNilpotent_iff_pow_card.mp (U.nil.smul x))]

  simp_rw [smul_pow,smul_smul,div_eq_inv_mul]

lemma collapse {m : Type} {L : Matrix m n ℂ} (h : L * U.N = 0)
    (x) : L * (U.f x).val = L := by
  rw [U.expanded,Matrix.mul_sum]
  rcases isEmpty_or_nonempty n with e|e
  · ext i j; exact isEmptyElim j
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr Fintype.card_pos)]
  · simp
  · rintro (_|i) _ hi
    · contradiction
    rw [pow_succ' U.N,Matrix.mul_smul,← Matrix.mul_assoc,h]
    simp

end Stream
end OAI.AlgebraicGeometry.ZilberPink.Jacobi
