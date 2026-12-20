module

public import OAI.NumberTheory.BSD.C11.GradeColumn.QFlat
public import OAI.NumberTheory.BSD.C11.Script.QColumn

/-!
# Cell means on poset filtrations

Mirrors the cell means on linear gradings,
but uses the principal cell intervals of a net.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD

open HeckeWeil.AR
open scoped Quaternion Matrix RealInnerProductSpace

variable {J : Type*} [PartialOrder J] {ι : Type} [Fintype ι]
variable {L : Type*} [RankLat L]

namespace Net

variable (N : Net J L) (D : QDegree ι L)

def qMean (i : J) : QHerm ι :=
  (N.wt i)⁻¹ • (D.d (N.hi i) - D.d (N.lo i))

theorem qMean_of_wt_zero {i} (h : N.wt i = 0) :
    N.qMean D i = 0 := by simp [qMean, h]

theorem wt_smul_qMean (i) :
    N.wt i • N.qMean D i = D.d (N.hi i) - D.d (N.lo i) := by
  by_cases h : N.wt i = 0
  · rw [h, zero_smul]
    rw [wt, sub_eq_zero] at h
    rw [eq_of_len_eq (N.lo_le_hi _) h.symm, sub_self]
  · exact smul_inv_smul₀ h _

theorem inner_qMean (i) (A hA) :
    ⟪N.qMean D i,A⟫ = (N.wt i)⁻¹ * N.dw (D.scalar A hA) i := by
  rw [qMean, real_inner_smul_left, inner_sub_left, dw, D.d_scalar, D.d_scalar]

theorem eval_qMean (i) (x) :
    (N.qMean D i).eval x = (N.wt i)⁻¹ * N.dw (D.probe x) i := by
  rw [qMean, QHerm.eval_smul, QHerm.eval_sub, dw, D.d_probe, D.d_probe]

theorem wt_mul_eval_qMean (i) (x) :
    N.wt i * (N.qMean D i).eval x = N.dw (D.probe x) i := by
  rw [← QHerm.eval_smul, wt_smul_qMean, QHerm.eval_sub, dw, D.d_probe, D.d_probe]

theorem QFlat.wt_smul_qMean {N : Net J L} {D : QDegree ι L} (h : N.QFlat D)
    {i s t} (hs : LowerSet.Single i s t) :
    N.wt i • N.qMean D i = D.d (N t) - D.d (N s) := by
  apply QHerm.ext_eval
  intro x
  rw [QHerm.eval_smul, wt_mul_eval_qMean, (h.probe x).dw_eq hs,
      D.d_probe, D.d_probe, QHerm.eval_sub]

theorem QFlat.sum_qMean [Finite J] {N : Net J L} {D : QDegree ι L}
    (h : N.QFlat D) (s : LowerSet J) :
    ∑ i ∈ s.cells, N.wt i • N.qMean D i = D.d (N s) := by
  apply QHerm.ext_eval
  intro x
  rw [← QHerm.inner_rankOne, sum_inner]
  simp only [QHerm.inner_rankOne, QHerm.eval_smul, wt_mul_eval_qMean]
  rw [(h.probe x).sum_dw, D.d_probe]

theorem QFlat.sum_qMean_top [Fintype J] {N : Net J L} {D : QDegree ι L}
    (h : N.QFlat D) :
    ∑ i, N.wt i • N.qMean D i = D.d ⊤ := by
  simpa using h.sum_qMean ⊤

variable {κ : Type} [Fintype κ]

theorem qMean_rebase (M : Matrix ι κ ℍ) (i) :
    N.qMean (D.rebase M) i = (N.qMean D i).cong Mᴴ := by
  simp only [qMean, QDegree.d_rebase, QHerm.cong_smul, QHerm.cong_sub]

theorem QFlat.rebase {N : Net J L} {D : QDegree ι L} (h : N.QFlat D) (M : Matrix ι κ ℍ) :
    N.QFlat (D.rebase M) := by
  intro A hA
  rw [QDegree.scalar_rebase]
  exact h ..

end Net

namespace Rect.Grid

variable {K : Type*} [PartialOrder K] [Finite J] [Finite K]
  {M P : Type*} [RankLat M] [RankLat P]
  {κ η : Type} [Fintype κ] [Fintype η]
  {R : Rect L M P} {D : QDegree ι L} {E : QDegree κ M} {F : QDegree η P}
  {N : Net J L} {T : Net K M}

theorem eval_qMean {x y z} (g : R.Grid (D.probe x) (E.probe y) (F.probe z))
    (hn : N.QFlat D) (ht : T.QFlat E) {p} (hp : (R.net N T).wt p ≠ 0) :
    ((R.net N T).qMean F p).eval z =
      (N.qMean D p.1).eval x + (T.qMean E p.2).eval y := by
  apply mul_left_cancel₀ hp
  rw [Net.wt_mul_eval_qMean, g.net_dw hn.reg ht.reg, net_wt,
      ← Net.wt_mul_eval_qMean, ← Net.wt_mul_eval_qMean]
  ring

end Rect.Grid

end OAI.NumberTheory.BSD
