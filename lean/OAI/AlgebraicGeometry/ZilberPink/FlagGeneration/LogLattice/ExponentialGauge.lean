module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.Annihilators
public import OAI.NumberTheory.Transcendence.IteratedPeriods.CanonicalExtension.Monodromy
public import OAI.NumberTheory.Transcendence.IteratedPeriods.MonodromyLogarithm

/-!
# Canonical exponential gauge: the exponent polynomial

Uses the canonical extension for iterated periods (explicit phases); semi finite-order lemma
adapted directly here for mere quasi-unipotence.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice
open Polynomial Matrix OAI.NumberTheory.Transcendence

open Filter Topology
open scoped Matrix.Norms.Operator

open OAI.NumberTheory.Transcendence.IteratedPeriods Canonical Monodromy

def tau : ℂ := 2 * Real.pi * Complex.I

lemma tau_ne : tau ≠ 0 := by simp [tau, Real.pi_ne_zero]

variable {n : Type} [Fintype n] [DecidableEq n]

/-- A quasi-unipotence certificate. -/
structure ExponentialGauge (n : Type) [Fintype n] [DecidableEq n] where
  T : Matrix n n ℂ
  d : ℕ
  cov : IsUnipotentCover T d

namespace ExponentialGauge

variable (B : ExponentialGauge n)

lemma pos : 0 < B.d := B.cov.1

lemma semi_order : semi B.T ^ B.d = 1 := by
  have hcom : Commute (unip B.T (-1)) B.T := ((commute_log B.T).smul_left _).exp_left
  have hn : (unip B.T (-1)) ^ B.d = unip B.T (-B.d) := by
    unfold unip
    rw [←Matrix.exp_nsmul, ←Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_neg_one]
  rw [semi, hcom.mul_pow, hn, ←B.cov.exp_logarithm]
  change unip B.T (-B.d) * unip B.T B.d = 1
  rw [←unip_add, neg_add_cancel, unip_zero]

def F (z : ℂ) := frame B.T B.d 0 z
def res := tau⁻¹ • slope B.T B.d 0

def part := proj (semi B.T) B.d 0
def ν := tau⁻¹ • logarithm B.T
def r (i : Fin B.d) : ℚ := (i.val : ℚ) / B.d

lemma nil : IsNilpotent B.ν := (logarithm_nil B.T).smul _

lemma total : ∑ i, B.part i = 1 := sum_proj B.pos _

lemma formula : B.res = B.ν + ∑ i, (B.r i : ℂ) • B.part i := by
  unfold res Canonical.slope ν part r
  rw [smul_add, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [smul_smul, Int.cast_zero, zero_add, ← mul_div_assoc, ← mul_assoc]
  rw [show 2 * (Real.pi : ℂ) * Complex.I = tau from rfl, inv_mul_cancel₀ tau_ne,one_mul]
  congr 1
  push_cast
  rfl

lemma shift (i : Fin B.d) :
    aeval B.res (X - C (B.r i)) * B.part i = B.part i * B.ν := by
  have c : Commute B.ν (B.part i) :=
    (commute_proj _ _ (log_semi B.T)).smul_left _
  rw [map_sub, aeval_X, aeval_C, B.formula, sub_mul, add_mul, c.eq, Matrix.sum_mul]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · have idem : B.part i * B.part i = B.part i := proj_idem B.pos B.semi_order _ _
    rw [Matrix.smul_mul, idem, IsScalarTower.algebraMap_apply ℚ ℂ _, ← Algebra.smul_def]
    simp
  · intro j _ hj
    rw [Matrix.smul_mul]
    rw [show B.part j * B.part i = 0 from proj_zero B.pos B.semi_order _ hj, smul_zero]

lemma zero_vanish (h : IsUnit (B.T - 1)) (i : Fin B.d) (hi : i.val = 0) :
    B.part i = 0 := by
  have semi : semi B.T * B.part i = B.part i := by
    unfold part
    rw [mul_proj B.pos B.semi_order]
    simp [root,phase,hi]
  have cp : Commute (unip B.T 1) (B.part i) := by
    simpa [unip] using! (commute_proj _ _ (log_semi B.T)).exp_left
  have con : SemiconjBy (B.part i) (unip B.T 1 - 1) (B.T - 1) := by
    unfold SemiconjBy
    conv_rhs => lhs; lhs; rw [← unip_semi_one B.T]
    rw [mul_sub, sub_mul, mul_one, one_mul, mul_assoc, semi, cp.eq]
  obtain ⟨k,hk⟩ : IsNilpotent (unip B.T 1 - 1) := exp_unip ((logarithm_nil _).smul _)
  apply (h.pow k).mul_right_inj.mp
  rw [← con.pow_right k, hk, mul_zero, mul_zero]

lemma kill (h : IsUnit (B.T - 1)) :
    ∃ p : ℚ[X], Strict p ∧ aeval B.res p = 0 := by
  obtain ⟨p,hp,u⟩ := Strict.common Finset.univ
    (fun i p => aeval B.res p * B.part i = 0)
    (by
      rintro i p q ⟨u,rfl⟩ e
      rw [mul_comm p u,map_mul,mul_assoc,e,mul_zero])
    (by
      intro i _
      by_cases hi : i.val = 0
      · exact ⟨1,.one,by rw [B.zero_vanish h i hi,mul_zero]⟩
      have d : 0 < (B.d : ℚ) := by exact_mod_cast B.pos
      have r₀ : 0 < B.r i := div_pos (by exact_mod_cast Nat.pos_of_ne_zero hi) d
      have r₁ : B.r i < 1 := (div_lt_one d).mpr (by exact_mod_cast i.isLt)
      obtain ⟨k,hk⟩ := B.nil
      refine ⟨_,(Strict.linear _ r₀ r₁).pow k,?_⟩
      have c : SemiconjBy (B.part i) B.ν (aeval B.res (X - C (B.r i))) :=
        (B.shift i).symm
      rw [map_pow, ← c.pow_right k, hk, mul_zero])
  refine ⟨p,hp,?_⟩
  rw [← mul_one (aeval _ _), ← B.total, Matrix.mul_sum]
  exact Finset.sum_eq_zero u

lemma res_simple (h : ∀ i : Fin B.d, i.val ≠ 0 → B.part i = 0) :
    B.res = B.ν := by
  rw [B.formula, Finset.sum_eq_zero, add_zero]
  intro i _
  by_cases hi : i.val = 0
  · simp [r,hi]
  · rw [h i hi, smul_zero]

lemma F_add (x y : ℂ) : B.F (x+y) = B.F x * B.F y :=
  frame_add _ B.pos B.semi_order _ _ _

lemma F_zero : B.F 0 = 1 := frame_zero _ B.pos _
lemma F_one : B.F 1 = B.T := frame_one _ B.pos B.semi_order _

lemma F_step (z : ℂ) : B.F (z+1) = B.T * B.F z := by
  rw [add_comm,B.F_add,B.F_one]

def guard (z : ℂ) : GL n ℂ where
  val := B.F z
  inv := B.F (-z)
  val_inv := by rw [← B.F_add,add_neg_cancel,B.F_zero]
  inv_val := by rw [← B.F_add,neg_add_cancel,B.F_zero]

lemma F_der (z : ℂ) :
    HasDerivAt B.F (B.F z * (tau • B.res)) z := by
  rw [res, smul_inv_smul₀ tau_ne]
  exact frame_deriv _ B.pos B.semi_order _ _
