module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RichDefs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalSquareAPI.SquareAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExistAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BackNeutral

/-!
# Neutral diagonal return for the based part
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac


variable {R S : Arith}

variable [DiagonalSquareAPI] [LimitsAPI] [DiagonalAPI]

theorem based_diagNRet [R.Full] [R.Trimmed] [R.DiagNRet] : R.based.DiagNRet where
  ret := by
    intro I U _ T L _ _ s l m d
    obtain ⟨S,L',s',l',_,_,_⟩ := LimitsAPI.trim U (fun _ => R)
    obtain ⟨n,⟨d'⟩⟩ := DiagonalAPI.diag l'.pass
    obtain ⟨a,t,⟨c⟩⟩ := DiagonalSquareAPI.square (unbase_strong (R := R)) d d'
    let u : TI (d.strong.neutral.seq t.neutral)
        (unbase_strong.neutral.seq d'.strong.neutral) := {
      app X :=
        let i := c.c.app (R.based.nObj X)
        ⟨i.hom,i.inv,i.hom_inv,i.inv_hom⟩
      natural f := c.c.natural (R.based.nObj.map f)
      mul X Y := c.c.mul (R.based.nObj X) (R.based.nObj Y)
      unit := c.c.unit
    }
    obtain ⟨J,p,h,k,⟨r⟩⟩ := DiagNRet.ret d'
    let r' := backReturn r
    let x := fun X => r'.g.idFrame (t.neutral X)
    exact ⟨J,p,h,k,⟨{
      g := ETFun.stage t.neutral x
      exact := ETFun.stage_exact _ x t.exact_neutral r'.exact
      length X := (r'.length (t.neutral X)).mono fun _ e => e.trans (t.len_neutral X)
      ret := r'.ret.restage x u
    }⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
