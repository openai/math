module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.BaseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSwap

/-!
# Real structures on fields and operators

The real involution is conjugation followed by the fixed component swap
`swapOp`. This file includes that factorization as well as mapping,
commutation and norm lemmas.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace ADS.RM
open Micro
open scoped ComplexConjugate

variable {I J K : Type} [Swap I] [Swap J] [Swap K]

/-- Matrix permuting components. -/
def Swap.matrix : Matrix I I ℂ :=
  .of fun i j => unit j (Swap.rev i)

def swapOp : COp I I := MatOp.mmul fun _ => Swap.matrix

section
variable [Fintype I]

theorem Swap.matrix_dot (i : I) (x : I → ℂ) :
    ∑ j, Swap.matrix i j * x j = x (Swap.rev i) := by
  classical
  simp [Swap.matrix, unit_apply]

theorem Swap.dot_matrix (i : I) (x : I → ℂ) :
    ∑ j, x j * Swap.matrix j i = x (Swap.rev i) := by
  classical
  have (j : I) : Swap.rev j = i ↔ j = Swap.rev i :=
    ⟨fun h => by rw [← h, Swap.involutive], fun h => by rw [h, Swap.involutive]⟩
  simp [Swap.matrix, unit_apply, this]

theorem swapOp_ap (x : CField I) (p) :
    swapOp x p = x (p.1, Swap.rev p.2) := by
  rcases p with ⟨k,i⟩
  rw [swapOp, MatOp.mmul_ap]
  exact Swap.matrix_dot i (fun j => x (k,j))

omit [Swap J] in
theorem swapOp_mul_get (T : COp J I) (q p) :
    (swapOp ⊚ T).get q p = T.get (q.1, Swap.rev q.2) p := by
  rw [MatOp.mul_get, swapOp_ap]
  rfl

omit [Swap J] in
theorem mul_swapOp_get (T : COp I J) (q p) :
    (T ⊚ swapOp).get q p = T.get q (p.1, Swap.rev p.2) := by
  rcases p with ⟨k,i⟩
  rw [swapOp, MatOp.mul_mmul_get]
  exact Swap.dot_matrix i (fun j => T.get q (k,j))

theorem cbar_eq (x : CField I) : cbar x = swapOp (barOp x) :=
  funext fun p => by rw [swapOp_ap, cbar_apply]

theorem cbarMat_eq [Fintype J] (T : COp I J) :
    cbarMat T = swapOp ⊚ barMat T ⊚ swapOp := by
  refine MatOp.ext fun q p => ?_
  simp only [RM.cbarMat_get, mul_swapOp_get, swapOp_mul_get]

theorem rowFin_swapOp : (swapOp (I := I)).RowFin := .mmul _
theorem colFin_swapOp : (swapOp (I := I)).ColFin := .mmul _

end

theorem swapOp_eq [BaseAPI] [Period] :
    swapOp (I := I) = matrixOp (fun _ => Swap.matrix) :=
  (matrixOp_const _).symm

/-! ### Norms -/

/-- Weight invariant under physical conjugation (including component swap). -/
def BarEven (w : Wt (CIdx × I)) : Prop := ∀ p, w (cbarSigned.idx p) = w p

variable {x : CField I} {w : Wt (CIdx × I)} {z : Wt (CIdx × J)}

namespace BarEven

theorem one : BarEven (I := I) 1 := fun _ => rfl

theorem inv (h : BarEven w) : BarEven w⁻¹ := fun p => congrArg Inv.inv (h p)

theorem full [Period] (s : ℝ) : BarEven (I := I) (full s) := by
  intro p
  simpa only [full_apply, cbarSigned, barSigned] using barSigned_inv (radial_full s) p

theorem temp [Period] (s : ℝ) : BarEven (I := I) (temp s) := by
  intro p
  simpa only [temp_apply, cbarSigned, barSigned] using barSigned_inv (radial_temp s) p

end BarEven

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.Ball.cbar {r} (hx : Ball w x r) (hw : BarEven w) : Ball w (cbar x) r := by
  rw [RM.cbar]
  exact cbarSigned.bar_ball hw hx

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.Fits.cbar (hx : Fits w x) (hw : BarEven w) : Fits w (cbar x) :=
  hx.imp fun _ h => h.cbar hw

variable [BaseAPI] {S : COp J K} {T : COp I J}

theorem MBd.cbarMat {A} (h : MBd w z T A) (hw : BarEven w) (hz : BarEven z) :
    MBd w z (cbarMat T) A := by
  rw [RM.cbarMat]
  exact Signed.mbd_bars _ _ h hw hz

/-! ### Algebra -/

theorem cbarMat_mul (h : S.CompOK T) : cbarMat (S ⊚ T) = cbarMat S ⊚ cbarMat T := by
  simp only [RM.cbarMat]
  exact Signed.bars_mul _ _ _ h

theorem cbarMat_ap_cbar (h : T.AppOK x) : cbarMat T (cbar x) = cbar (T x) := by
  simp only [RM.cbarMat, cbar]
  exact Signed.bars_ap_bar _ _ h

theorem MatOp.ColFin.cbarMat (h : T.ColFin) : (cbarMat T).ColFin := by
  rw [RM.cbarMat]
  exact Signed.bars_colFin _ _ h

theorem MatOp.RowFin.cbarMat (h : T.RowFin) : (cbarMat T).RowFin := by
  rw [RM.cbarMat]
  exact Signed.bars_rowFin _ _ h

theorem MatOp.AppOK.cbarMat (h : T.AppOK x) : (cbarMat T).AppOK (cbar x) := by
  rw [RM.cbarMat, cbar]
  exact Signed.bar_appOK _ _ h

theorem MatOp.CompOK.cbarMat (h : S.CompOK T) : (cbarMat S).CompOK (cbarMat T) := by
  simp only [RM.cbarMat]
  exact Signed.bars_compOK _ _ _ h

end ADS.RM

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
