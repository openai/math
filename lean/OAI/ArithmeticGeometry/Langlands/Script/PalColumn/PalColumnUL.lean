module

public import OAI.ArithmeticGeometry.Langlands.Script.PalColumn
public import OAI.NumberTheory.Langlands.ULPlan.ColumnsBasic

/-!
# Taking column formulas to the ultralimit
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Script

open NumberTheory.Langlands

open scoped Ac

open ED
open scoped Scalar

variable {L : Type} {ar : L → Type} [∀ l, Finite (ar l)]

variable {I : Type} {U : UFrame I} {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, Scalar (C i)]
variable (P : ULPlan U C) [Serre.Available.{0}] [Scalar P.Seq] [Scalar P.cat]
variable {S J : Type} [Finite J]

theorem PalColumn.columns (A : PalColumn ar S J)
    (hq : Scalar.Pres P.q) (he : ∀ i, Scalar.Pres (P.eval i)) (X : P.cat)
    (g : ∀ i, Pal ar (X.rep i)) (p : ∀ i, S → Sb (X.rep i)) :
    P.columns X (fun i => A.cut (g i) (p i)) =
      A.cut (fun l => P.columns X (fun i => g i l))
        (fun s => P.sub X (fun i => p i s)) := by
  let x := P.unitConsole X
  let G : Pal ar x.A := fun l => (P.rowConsole (ar l) X).rawTake (fun i => g i l)
  let W (s) := x.rawTake (fun i => p i s)
  simp only [← P.unitConsole_take]
  refine ((P.rowConsole J X).take_eq _ (A.cut G W) ?_).trans
    (A.natural P.q P.q_exact hq x.peak G W)
  intro i
  have d := A.natural _ (P.eval_exact i) (he i) (x.side i) G W
  refine d.trans ?_
  congr 1
  · funext l
    exact (P.rowConsole (ar l) X).eval_rawTake (fun i => g i l) i
  · funext s
    exact x.eval_rawTake (fun i => p i s) i

end OAI.ArithmeticGeometry.Langlands.Script
