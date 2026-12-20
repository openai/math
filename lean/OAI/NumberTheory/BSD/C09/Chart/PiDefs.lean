module

public import OAI.NumberTheory.BSD.C09.Chart.Defs

/-!
# Finite products in a chart
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj

variable {G : Stage} [G.Full] {P : Palette G}

/-- `e` identifies `x` as the product of the `a i` in chart `D`. -/
structure Chart.IsPi (D : Chart P) {ι : Type} [Finite ι]
    (x : P.Expr) (a : ι → P.Expr)
    (e : P.obj x ≅ₒ G.pi fun i => P.obj (a i)) : Prop where
  eval (i : ι) :
      D.Integral x (a i) ((Obj.eval _ i).comp e.hom)
  single [DecidableEq ι] (i : ι) :
      D.Integral (a i) x (e.symm.hom.comp (Obj.single (fun j => P.obj (a j)) i))

end OAI.NumberTheory.BSD
