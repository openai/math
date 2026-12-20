module
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Transport
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.PaddedMap
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Map
import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Cat.Transport
import OAI.NumberTheory.BSD.RADCOM.C05.Post.WorldBasic

/-! Transport world axioms through an embedding. -/

namespace OAI.NumberTheory.BSD.RADCOM.C05
open Sheet

variable {T : Tower} {C L : Sheet} (F : C.Map L)

variable [F.Total]

private theorem transportIso (hi : Function.Injective F.ob) {W V : Grid T C} {D f}
    (h : W.Iso D V f) :
    (W.map F).Iso D (V.map F) (fun G A => F.arr (f G A)) where
  on n a := F.arr_on (h.on n a)
  comm a := by
    rw [Grid.map_arrow, Grid.map_arrow,
      ← F.arr_comp_of_injective hi, ← F.arr_comp_of_injective hi, h.comm a]
  iso n a := F.iso_arrT (h.iso n a)

variable [C.Tensor] [L.Tensor] [F.Sym] [F.StrictMul]

private theorem mapLeft (W : Grid T C) (X : C.Ob) :
    (W.tensorLeft X).map F = (W.map F).tensorLeft (F.ob X) := by
  simp only [Grid.map, Grid.tensorLeft, Grid.make_arrow, F.arr_mulT, F.arr_idT]
  congr 1
  funext G A
  exact F.ob_mulT X (W.X G A)

private theorem mapRight (W : Grid T C) (X : C.Ob) :
    (W.tensorRight X).map F = (W.map F).tensorRight (F.ob X) := by
  simp only [Grid.map, Grid.tensorRight, Grid.make_arrow, F.arr_mulT, F.arr_idT]
  congr 1
  funext G A
  exact F.ob_mulT (W.X G A) X

-- W.On not defeq; pull

omit [F.Total] [C.Tensor] [L.Tensor] [F.Sym] [F.StrictMul] in
private theorem pull {W : World T C} {s G A} (h : (W.transport F).At s G A) : W.At s G A :=
  ⟨h.axes, h.face, h.valid⟩

variable [C.Length] [C.Linear KB]

private theorem actionGood (W : World T C) [W.Good] (hi : Function.Injective F.ob) :
    (W.transport F).Action (W.transport F).all (W.transport F).toPadGrid where
  left x y d := by
    have h := transportIso F hi (W.action.left (pull F x) y d)
    rw [mapLeft] at h
    exact h
  right x y d := by
    have h := transportIso F hi (W.action.right x (pull F y) d)
    rw [mapRight] at h
    exact h
  mul_unit x := (congrArg F.arr (W.action.mul_unit (pull F x))).trans (F.arr_idT _)
  assoc x y z a b c := by
    simpa only [F.arr_comp_of_injective hi, F.arr_mulT, F.arr_idT]
      using! congrArg F.arr (W.action.assoc (pull F x) (pull F y) (pull F z) a b c)

public theorem worldTransport : WorldTransport where
  good W _ F _ _ _ _ _ _ _ hi := {
    infinite := W.infinite
    regular hs := (W.regular hs).map F (W.dom_closed _)
    cuts hs := (W.cuts hs).map F
    rk x := (F.rk_ob (F.dom_all _)).trans (W.rk (pull F x))
    action := actionGood F W hi
    unit := (congrArg F.ob W.unit).trans F.ob_one
    comm x y d := by
      simpa only [F.arr_comp_of_injective hi, F.arr_swapT]
        using! congrArg F.arr (W.comm (pull F x) (pull F y) d)
  }

end OAI.NumberTheory.BSD.RADCOM.C05
