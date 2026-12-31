module

public import OAI.NumberTheory.Langlands.EN.Print
public import OAI.NumberTheory.Langlands.EN.EntropyPull
public import OAI.NumberTheory.Langlands.EN.Geo.Embed

/-! # Pullbacks of prints -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.EN.Print

open Lab

variable {K L : LabelKit} {C : Ac} [Tensor C] [Rows C]
    {G H : Geo K} {S : LMS C} {F : SGFun K.groupoid (Row.core C)} {t : PosReal}

def pull (P : Print G S F t) (R : KitFun L K) :
    Print (G.pull R) S (R.sg.seq F) t where
  app x := P (repeated x)
  dist_sq x y := P.dist_sq (repeated x) (repeated y)
  map_zero A := P.map_zero (R A)
  centered x := P.centered (repeated x)
  map_push e x := P.map_push (R.gate e) (repeated x)
  map_tens x y := by
    rw [repeated_tens, P.map_push, P.map_tens, ← S.act_trans]; rfl

def precomp (P : Print G S F t) (e : H.Embed G) : Print H S F t where
  app x := P (e x)
  dist_sq x y := by rw [P.dist_sq,e.dist_eq]
  map_zero A := by rw [e.map_zero,P.map_zero]
  centered x := P.centered _
  map_push d x := by rw [e.map_push,P.map_push]
  map_tens x y := by rw [e.map_tens,P.map_tens]

end OAI.NumberTheory.Langlands.EN.Print
