module

public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.TatePowers
public import OAI.AlgebraicGeometry.ZilberPink.Period.TensorCost
public import OAI.AlgebraicGeometry.ZilberPink.Period.TensorFlag
public import OAI.NumberTheory.Transcendence.GeometricPeriods.HodgeVariation.Equations
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.FlagCalculus

/-! # Width and twisting -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.MumfordTate

open Period Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open scoped Matrix.Norms.Elementwise

open GeometricPeriods FlagInterpolation AffineSystem

variable {n : Type} [DecidableEq n] [Fintype n] {i : FI}

lemma reach_of_fits {M : MHS n} {b} (h : Fits b M.F) : Reach M b := by
  intro _ hi
  obtain ⟨_,_⟩ := M.opposed.piece_fst_mem h.lo h.hi hi
  omega

lemma reach {X : AffineSystem i} (h : X.Good) (s) : Reach (X.V.fiber s) X.bud :=
  reach_of_fits (by rw [h.F]; exact h.grade.fits.push (Units.isUnit _))

lemma tensor_reach {X : AffineSystem i} (h : X.Good) (s) (e) :
    Reach ((X.V.fiber s).eval e) (cost e * X.bud) :=
  reach_of_fits (by
    rw [eval_F_push (h.F s)]
    exact (inScale_wt h.grade e).fits.push (Units.isUnit _))

variable {M : MHS n}

def TateCoordinate (M : MHS n) (k : n) : Prop :=
  ∀ z, ScalarCoordinate (M.action z).val k (hodgeChar (-1,-1) z)

lemma tip_action {k} (h : TateCoordinate M k) {a : ℤ} {d : ℕ} (le : a.natAbs ≤ d) (z) :
    ((tateExpression d).eval (M.action z)).val *ᵥ (Pi.single (tip k d a) 1) =
      hodgeChar (-a,-a) z • Pi.single (tip k d a) 1 := by
  have e : hodgeChar (-1,-1) z = ((z.1 * z.2)⁻¹).val := by
    simp [hodgeChar_apply,mul_comm]
  rw [solo_hit (solo_tip (t:=(z.1*z.2)⁻¹) (e ▸ h z) le)]
  simp [hodgeChar_apply, mul_zpow, mul_comm]

lemma twist {k} (h : TateCoordinate M k) {e : TensorExpr} {v} {a : ℤ} {d : ℕ}
    (le : a.natAbs ≤ d) (p : v ∈ (M.eval e).piece (a,a)) (z) :
    ((e.tens (tateExpression d)).eval (M.action z)).val *ᵥ
      vecTensor v (Pi.single (tip k d a) 1) =
      vecTensor v (Pi.single (tip k d a) 1) := by
  have g := MHS.action_mulVec _ z p
  rw [MHS.eval_action] at g
  rw [TensorExpr.eval_tens, glTens_val, kronecker_mulVec_vecTensor,
      g, tip_action h le, vecTensor_smul_left, map_smul, smul_smul]
  rw [hodgeChar_apply, hodgeChar_apply]
  simp only [← mul_zpow]
  rw [zpow_neg]
  rw [mul_inv_cancel₀, one_smul]
  exact zpow_ne_zero _ (mul_ne_zero z.1.ne_zero z.2.ne_zero)

end OAI.AlgebraicGeometry.ZilberPink.MumfordTate
