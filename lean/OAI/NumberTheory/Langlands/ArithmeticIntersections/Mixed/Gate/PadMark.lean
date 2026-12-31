module

public import OAI.NumberTheory.Langlands.EN.Print
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LocalSections
public import OAI.NumberTheory.Langlands.MarkLimits
import OAI.NumberTheory.Langlands.LMS.Centered
import OAI.NumberTheory.Langlands.LMS.Basic

/-!
# Mark extraction from a padded path
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Gate
open Arith EN Jensen

variable {R : Arith} [LMS.CompletionTheory.{0}] [LMS.RevalueAPI.{0}]
  [LMS.HaveSections.{0,0}] {v : R.Place}
  {L : LabelKit} {G : Geo L} {F : SGFun L.groupoid (Row.core R.B)} {t : PosReal}
  {A B : Lab L}

theorem pad_mark
    {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    [Rack.DeleteAPI.{0,0}]
    (P : Print G v.system F t)
    (e : v.Eval) (σ : Lab.Gate (A.prod B) (B.prod A))
    {U : Set (BLine K)} (dom : IsOpen U)
    {x : K → State G A} {y : K → State G B}
    (regx : ∀ z, BLine.pt z ∈ U → v.sections.Good (P (x z)))
    (regy : ∀ z, BLine.pt z ∈ U → v.sections.Good (P (y z)))
    (pad : ∀ z, BLine.pt z ∈ U → push σ (x z ⊗ₑ 0) = y z ⊗ₑ 0)
    {g} (mark : MarkOn e.system U g (fun z => v.sections.rep (P (x z)) e)) :
    MarkOn e.system U g (fun z => v.sections.rep (P (y z)) e) := by
  have h := (((mark.mul (MarkOn.const 0)).act (F.mulIso A B)).act
    (F.iso σ)).act (F.mulIso B A).symm

  refine MarkOn.delete (y := fun _ => (0 : e.system (F.row A))) (h.congr dom ?_)
    dom (fun _ _ => e.system.centered_zero _)
  intro z hz
  have eq := congrArg P.app (pad z hz)
  rw [P.map_push, P.map_tens, P.map_tens, P.map_zero, P.map_zero] at eq
  have t := congrArg (fun u => v.sections.rep u e) eq
  have ga := v.sections.good_zero (F.row A)
  have gb := v.sections.good_zero (F.row B)
  have gx := regx z hz
  have gy := regy z hz
  rw [((gx.mul gb).act _).rep_act, (gx.mul gb).rep_act, gx.rep_mul gb,
    (gy.mul ga).rep_act, gy.rep_mul ga, v.sections.rep_zero_exact,
    v.sections.rep_zero_exact] at t
  rw [t, LMS.act_symm_act]

end Gate

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
