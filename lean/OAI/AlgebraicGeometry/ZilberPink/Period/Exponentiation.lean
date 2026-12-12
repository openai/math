module

public import OAI.AlgebraicGeometry.ZilberPink.Period.LieAction
public import OAI.AlgebraicGeometry.ZilberPink.Period.OrbitRank
public import OAI.NumberTheory.Transcendence.Exponential.Flow.GradeComplex
import OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedTensorAlgebra
import OAI.NumberTheory.Transcendence.IteratedPeriods.MicrostateHeatCovariance
import OAI.NumberTheory.Transcendence.IteratedPeriods.BooleanCubeHeating
import OAI.NumberTheory.Transcendence.Shared.Matrix.Exp

/-!
# Exponentiation of lieAction

Connects the combinatorial Lie action to analytic exponentiation
and hence, for a stabilizer, its kernel identifies the Lie algebra.
Uses prior matrix exponential and Lie theory;
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Period

open OAI.NumberTheory.Transcendence
open Groups Matrix

open NormedSpace OAI.NumberTheory.Transcendence.Exponential.Flow.Bridge
open scoped Kronecker Matrix.Norms.Elementwise

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : Type} [DecidableEq n] [Fintype n]

lemma cexp_val (A : Matrix n n ℂ) : (cexp A).val = exp A := rfl

theorem eval_cexp (e : TensorExpr) (A : Matrix n n ℂ) :
    e.eval (cexp A) = cexp (lieAction e A) := by
  induction e with
  | x => rfl
  | one =>
    rw [TensorExpr.eval_one, lieAction_one]
    exact Units.ext (exp_zero ..).symm
  | plus _ _ ih jh =>
    rw [TensorExpr.eval_plus, lieAction_plus, ih, jh]
    exact Units.ext (OAI.NumberTheory.Transcendence.IteratedPeriods.exp_fromBlocks_zero ..).symm
  | tens _ _ ih jh =>
    rw [TensorExpr.eval_tens, lieAction_tens, ih, jh, cross_eq]
    exact Units.ext (OAI.NumberTheory.Transcendence.IteratedPeriods.exp_kroneckerSum ..).symm
  | dual _ ih =>
    rw [TensorExpr.eval_dual, ih, lieAction_dual]
    apply Units.ext
    rw [glDual_val, Matrix.coe_units_inv, cexp_val, cexp_val,
      ← transpose_neg, Matrix.exp_transpose, Matrix.exp_neg]

private theorem cexp_conj (g : GL n ℂ) (A : Matrix n n ℂ) (z : ℂ) :
    cexp (z • (g.val * A * (g⁻¹).val)) = g * cexp (z • A) * g⁻¹ :=
  Units.ext (by
    rw [cexp_val, ← smul_mul_assoc, ← mul_smul_comm]
    exact Matrix.exp_units_conj ..)

theorem lieAction_conj (e : TensorExpr) (g : GL n ℂ) (A : Matrix n n ℂ) :
    lieAction e (g.val * A * (g⁻¹).val) = (e.eval g).val * lieAction e A * ((e.eval g)⁻¹).val := by
  suffices ∀ B C : Matrix (e.idx n) (e.idx n) ℂ,
      (∀ z : ℂ, cexp (z • B) = cexp (z • C)) → B = C by
    apply this
    intro z
    rw [cexp_conj, ← lieAction_smul, ← lieAction_smul, ← eval_cexp, ← eval_cexp, cexp_conj,
      map_mul, map_mul, map_inv]
  intro B C h
  have eq : (fun z : ℂ => exp (z • B)) = fun z => exp (z • C) :=
    funext fun z => congrArg Units.val (h z)
  exact (MExp.deriv_zero ℂ B).unique (eq ▸ MExp.deriv_zero ℂ C)

variable {G : Subgroup (GL n ℂ)} (hG : ZClosed (SetLike.coe G))
include hG

open Filter Topology

theorem mem_tangent_iff (A : Matrix n n ℂ) :
    A ∈ tangent G ↔ ∀ z : ℂ, cexp (z • A) ∈ G := by
  refine ⟨fun h z => cexp_mem hG ((tangent G).smul_mem _ h), fun h => ?_⟩
  have c : Tendsto (fun z : ℂ => z • A) (𝓝[≠] 0) (𝓝 0) := by
    have t : Tendsto id (𝓝[≠] (0 : ℂ)) (𝓝 0) := tendsto_id'.mpr nhdsWithin_le_nhds
    simpa using t.smul_const A
  obtain ⟨z, hz, k⟩ := ((show ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ≠ 0 from self_mem_nhdsWithin).and
     (c.eventually (cexp_local hG))).exists
  exact ((tangent G).smul_mem_iff (show z ≠ 0 from hz)).mp (k (h z))

theorem stabilizer_tangent {e : TensorExpr} {v : e.idx n → ℂ}
    (h : ∀ g, g ∈ G ↔ (e.eval g).val *ᵥ v = v) (A : Matrix n n ℂ) :
    A ∈ tangent G ↔ lieAction e A *ᵥ v = 0 := by
  rw [mem_tangent_iff hG, ← MExp.exp_mulVec_eq_iff ℂ]
  exact forall_congr' fun z => by rw [h, eval_cexp, cexp_val, lieAction_smul]

end OAI.AlgebraicGeometry.ZilberPink.Period
