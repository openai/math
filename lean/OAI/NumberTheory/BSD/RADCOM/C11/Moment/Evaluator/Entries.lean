module
public import OAI.NumberTheory.BSD.RADCOM.C11.Moment.Evaluator
public import OAI.NumberTheory.BSD.RADCOM.C11.Interp.Gauged
import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Sums
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Mat
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Box
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Matrix.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Matrix.Linear

/-!
# Evaluating stacked probes and coefficients

In sum frames, the stacked probe arrow after applying gauges agrees
with the diagonal sum of individual ones. The incidence coefficient
matrix has scalar entries supported on pairs of equal sites, so even
after applying gauges it evaluates to its literal scalar action.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

open Sheet C11EC AG C11
open Matrix (diagonal blockDiagonal')

namespace C11.Op

variable {k : Type} [Field k] {X : Space k}
variable {C : Sheet} [C.Linear k] {W : C.Ob} (P : Op W X)
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {J K : ι → Type} [∀ i, Fintype (J i)] [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]

theorem arr_block (e : ∀ i, Matrix (J i) (J i) P.aff.Fn)
    {g : ∀ i, Matrix (K i) (K i) P.aff.Fn} (h : ∀ i, IsUnit (g i))
    (f : ∀ i, Matrix (K i) (J i) X.Fn) :
    P.arr (W.colsStack _) (W.colsStack _) (blockDiagonal' e) (blockDiagonal' g)
        (blockDiagonal' f) =
      (W.groupCols J).diag (W.groupCols K)
        (fun i => P.arr (W.colsStack _) (W.colsStack _) (e i) (g i) (f i)) := by
  rw [← W.sigma_groupCols, ← W.sigma_groupCols,
    Stack.diag_eq_mat _ _ (fun _ => ⟨rfl,rfl⟩)]
  refine (Stack.eq_mat_iff _ _ ?_ ⟨rfl,rfl⟩).mpr ?_
  · intro i j
    split
    · subst j; exact ⟨rfl,rfl⟩
    · exact ⟨rfl,rfl⟩
  intro i j
  rw [P.arr_inc_sigma _ (fun _ _ => rfl) (fun _ => rfl)]
  rw [P.pr_arr_sigma _ (fun _ _ => rfl) (fun _ => rfl) h]
  split
  · subst j
    congr 1
    exact Matrix.ext (fun _ _ => Matrix.blockDiagonal'_apply_eq ..)
  · rw [show Mat.srow (Mat.scol (blockDiagonal' f) j) i = 0 from
      Matrix.ext (fun _ _ => Matrix.blockDiagonal'_apply_ne _ _ _ ‹_›)]
    exact P.arr_zero

end C11.Op

variable {C : Sheet} [C.Linear KB] {W : C.Ob}
variable {I : Type} [Fintype I]

namespace C11.GaugeOp

variable (P : GaugeOp W I)
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable (a : ι → I → Γ) (b : κ → I → Γ)

/-- Frame for a list of sites. -/
def siteFrame : Matrix ι ι P.aff.Fn :=
  diagonal (fun i => P.base (a i))

theorem siteFrame_spec :
    P.Frame (.lines (fun i => torLine (a i))) (P.siteFrame a) :=
  P.base_lines _

omit [Fintype ι] in
private theorem siteFrame_sigma {J : ι → Type} [∀ i, DecidableEq (J i)]
    (c : Sigma J → I → Γ) :
    P.siteFrame c = blockDiagonal' (fun i => P.siteFrame (fun j => c ⟨i,j⟩)) := by
  ext ⟨i,x⟩ ⟨j,y⟩ : 1
  by_cases hij : i = j
  · subst j
    rw [Matrix.blockDiagonal'_apply_eq]
    simp [siteFrame, Matrix.diagonal_apply]
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hij]
    simp [siteFrame, hij]

theorem arr_supported (m : Matrix κ ι KB) (h : ∀ i j, b i ≠ a j → m i j = 0) :
    P.arr (W.colsStack _) (W.colsStack _) (P.siteFrame a) (P.siteFrame b)
      (m.map (algebraMap KB _)) = W.mtrx m := by
  suffices he : P.readMat (P.siteFrame a) (P.siteFrame b) (m.map (algebraMap KB _)) =
      m.map (algebraMap KB _) by
    rw [← Ob.opMat_algebraMap, Op.arr, Op.mat, he, Ob.opMat]
    congr 1
    ext i j : 1
    simp
  apply P.readMat_eq_of (P.siteFrame_spec b).unit
  ext i j : 1
  simp only [siteFrame, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.map_apply,
    AlgHom.commutes]
  by_cases e : b i = a j
  · rw [e, mul_comm]
  · rw [h i j e, map_zero, mul_zero, zero_mul]

omit [DecidableEq ι] [DecidableEq κ] in
theorem gaugeCols_supported (m : Matrix κ ι KB) (h : ∀ i j, b i ≠ a j → m i j = 0) :
    W.mtrx m ⊚ P.gaugeCols a = P.gaugeCols b ⊚ W.mtrx m := by
  classical
  have eq {τ : Type} [Fintype τ] [DecidableEq τ] (t : τ → I → Γ) :
      P.gaugeCols t = W.opMat (diagonal (fun i => (P.gauge (t i) : W.End))) :=
    (W.opMat_diagonal _).symm
  rw [← Ob.opMat_algebraMap, eq, eq, ← W.opMat_mul, ← W.opMat_mul]
  congr 1
  ext i j : 1
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.map_apply]
  by_cases e : b i = a j
  · rw [e, Algebra.commutes]
  · rw [h i j e, map_zero, zero_mul, mul_zero]

end C11.GaugeOp

namespace C11EC.Stack

variable {w : I → ℤ} (s : Stack w) (P : GaugeOp W I) (T : Matrix I I ℤ)

/-- Source coords. -/
def srcFrame : Matrix (s.src T) (s.src T) P.aff.Fn :=
  blockDiagonal' (fun i => P.frame (s.Block T i))

theorem srcFrame_spec :
    P.Frame (s.Src T) (s.srcFrame P T) :=
  P.frame_sigma (fun _ => P.frame_spec _)

variable [DecidableEq Γ]

theorem siteFrame_spec :
    P.Frame s.Ambient (P.siteFrame s.site) :=
  P.siteFrame_spec _

def entry : C.Arr :=
  P.arr (W.colsStack _) (W.colsStack _) (s.srcFrame P T) (P.siteFrame s.site) (s.rows T)

/-- Stacked probe arrow. -/
def secArr : C.Arr :=
  P.gaugeCols s.site ⊚ s.entry P T

theorem secArr_on :
    s.secArr P T :ₒ W.cols (s.src T) ⟶ W.cols s.ambient :=
  ⟨rfl,rfl⟩

theorem secArr_eq :
    s.secArr P T =
      (W.groupCols (s.block T)).diag (W.groupCols (fun i => (s.S i : Type)))
        (fun i => P.secArr (s.a i) w (s.twist T i) (s.deg T i) (s.S i)) := by
  have hg : P.gaugeCols s.site =
      (W.groupCols (fun i => (s.S i : Type))).diag (W.groupCols (fun i => (s.S i : Type)))
        (fun i => P.gaugeCols (fun j : s.S i => s.site ⟨i,j⟩)) := by
    rw [GaugeOp.gaugeCols, ← W.sigma_groupCols, Sheet.Stack.sigma_diag]
    rfl
  rw [secArr, hg, entry, P.siteFrame_sigma, srcFrame, rows,
    P.arr_block _ (fun _ => (P.siteFrame_spec _).unit), Sheet.Stack.diag_comp_diag]
  · congr 1
    funext i
    rw [GaugeOp.secArr, P.gaugedArr_eq]
    rfl
  · exact fun _ => ⟨rfl,rfl⟩

theorem im_secArr : (s.secArr P T).im = s.sec P T := by
  rw [s.secArr_eq]
  exact Sheet.Stack.im_diag _ _ (fun _ => ⟨rfl,rfl⟩)

end C11EC.Stack
end OAI.NumberTheory.BSD.RADCOM
