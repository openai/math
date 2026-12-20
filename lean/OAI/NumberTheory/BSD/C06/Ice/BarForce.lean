module
public import OAI.NumberTheory.BSD.C06.Ice.Sample
import OAI.NumberTheory.BSD.AG.FMat.Order
import OAI.NumberTheory.BSD.C06.Poly.Calc
import OAI.NumberTheory.BSD.C13.CashRat

/-!
Forcing vertical packet growth along the imaginary ray.
Use diagonal evaluation and one PSD comparison to bound a small increment;
extrapolate to the long interval by Euler affinity.
-/

set_option maxSynthPendingDepth 2

noncomputable section
namespace OAI.NumberTheory.BSD.C06.Ice.Test
open Pair EP FMat
open scoped ComplexOrder BSD.CashRat

variable {ι : Type} (T : Test ι)

private lemma le_bump :
    T.S.y.diag (T.Y 17 14) ≤ T.S.y.diag (T.Y 16 16) +
      (2 * (T.dy : ℝ)) • outer T.v := by
  rw [Y, Y, show 17 * T.dy = 16*T.dy + T.dy by ring,
    show 14 * T.dy = 16*T.dy + -(2*T.dy) by ring, T.f.diag_edit_add]
  gcongr
  push_cast
  rw [neg_smul, ← sub_eq_add_neg, sub_le_iff_le_add,
    ← smul_add, mul_comm, mul_smul]
  exact smul_le_smul_of_nonneg_left (T.f.sq_i_le _ Complex.normSq_I)
    (by exact_mod_cast T.dy_pos.le)

public lemma v_sq : SqRow T.v := .inl ⟨_, T.v_good.1.toRealRow⟩
public lemma w_sq : SqRow T.w := .inl ⟨_, T.w_good.1.toRealRow⟩

public lemma barForce [Fintype ι] (x : T.Trial) (P : Poly)
    (hmono : ∀ W, T.S.y.diag (T.Y 17 14) ≤ W → P (T.S.y.diag (T.Y 17 14)) ≤ P W)
    (hdiag : ∀ u v : ℚ, 1 < u → 1 < v → P (T.S.y.diag (T.Y u v)) = T.yUnit x * u) :
    T.yUnit x * ((N : ℝ) / 8) ≤ P T.V := by
  have h := hmono _ T.le_bump
  have hbase := hdiag 16 16 (by norm_num) (by norm_num)
  rw [P.add_smul_outer T.v_sq, hbase, hdiag 17 14 (by norm_num) (by norm_num)] at h
  rw [T.V_eq, P.add_smul_outer T.v_sq, hbase]
  cash only [h, T.yUnit_pos x]

end OAI.NumberTheory.BSD.C06.Ice.Test
