module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Grid
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Matrix.SelDefs

/-! Group sigma-indexed columns. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Ob

variable {C : Sheet} (W : C.Ob) {ι : Type*} [Finite ι]
variable (J : ι → Type*) [∀ i, Finite (J i)]

def groupCols : C.Stack ι :=
  (W.colsStack (Sigma J)).groupSigma (fun i => W.colsStack (J i)) (fun _ _ => rfl)

@[simp, wt] theorem groupCols_part (i) : (W.groupCols J).part i = W.cols (J i) := rfl

@[simp, wt] theorem groupCols_total : (W.groupCols J).total = W.cols (Sigma J) := rfl

theorem sigma_groupCols :
    (W.groupCols J).sigma (fun i => W.colsStack (J i)) (fun _ => rfl) =
      W.colsStack (Sigma J) :=
  Stack.sigma_groupSigma ..

theorem groupCols_inc (i) :
    (W.groupCols J).inc i = W.scatter (@Sigma.mk _ J i) :=
  Stack.groupSigma_inc ..

theorem groupCols_pr (i) :
    (W.groupCols J).pr i = W.sel (@Sigma.mk _ J i) :=
  Stack.groupSigma_pr ..

end OAI.NumberTheory.BSD.RADCOM.Sheet.Ob
