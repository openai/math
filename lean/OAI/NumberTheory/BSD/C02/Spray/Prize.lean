module

public import OAI.NumberTheory.BSD.C02.Spray.Basic
public import OAI.NumberTheory.BSD.C02.Mark.Canvas

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C02

universe u

variable {I : Type u} {K : Type} [Field K] {D : Catalog Arena2}
variable {A : Row I}

@[implicit_reducible]
def Stream.pairTile (R : Rack D) (j : ℝ) (x : Stream K 1 A) (y : Stream K R.slot A) :
    Tile I K R where
  fmt i := Spray.field j (x i) (y i)
  data i := Spray.contract j (x i) (y i)

def Row.subtract (U : Ultrafilter I) (j : ℝ) (A : Row I) : Cost U :=
  Cost.mk U (fun i => j * Real.log (Fintype.card (A i)))

def Ink.prize {c : Canvas I K} (p : Ink c D)
    (R : Rack D) (j : ℝ) (x : Stream K 1 A) (y : Stream K R.slot A) :
    WithBot (Cost c.U) :=
  p.val (Stream.pairTile R j x y) + ↑(- p.fee R - Row.subtract c.U j A)

def Canvas.reward (c : Canvas I K) (j : ℝ) (x y : Stream K 1 A) (i : I) :
    WithBot ℝ :=
  c.score i (Spray.field j (x i) (y i)) (Spit.contract j (x i) (y i))
    + ↑(-(j * Real.log (Fintype.card (A i))))

end OAI.NumberTheory.BSD.C02
