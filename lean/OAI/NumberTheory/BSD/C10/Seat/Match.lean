module

public import OAI.NumberTheory.BSD.C10.Seat.Reads
public import OAI.NumberTheory.BSD.C10.Seat.Ops
public import OAI.NumberTheory.BSD.C11.B.Atlas
public import OAI.NumberTheory.BSD.C09.Chart.SheetTensor

public section
noncomputable section

namespace OAI.NumberTheory.BSD.C10.Carrier.Seat
open ShaFiniteness ShaFiniteness.Stage

variable {L M : Stage} [L.Tensor] [M.Tensor] [M.Full] [M.TensorFlat]
  {P : Carrier L M} {I : Idx} [Nonempty I] {X : M.Obj}

structure Matches (S : P.Seat I X) (π : P.Profile) (A : C11.Atlas X I) : Prop where
  sheet (w s) :
    ((S.word w).sheet s).Agrees π ((A.col w).d s) (A.W w s)
  word (w) :
    (S.word w).Agrees π (A.col w).base (A.W w (.one _))
  one_sheet (s) :
    (S.sheet s).Agrees π ((A.col (.one ..)).d s) (A.W (.one ..) s)
  one :
    S.Agrees π (A.col (.one ..)).base (A.W (.one ..) (.one _))
  add_sheet (w v s) :
    (((S.word w).tens (S.word v)).sheet s).Agrees π
      ((A.col (w.add v)).d s) (A.W (w.add v) s)
  add (w v) :
    ((S.word w).tens (S.word v)).Agrees π
      (A.col (w.add v)).base (A.W (w.add v) (.one _))
  tens (w v s t) :
    (((S.word w).sheet s).tens ((S.word v).sheet t)).Agrees π
      ((A.col (w.add v)).d (s.tens t (.refl _))) (A.W (w.add v) (s.tens t (.refl _)))
  law (w x) {a b} :
    (A.col w).base.reg a → (A.col w).base.reg b → a ≤ b →
    A.bLaw w x a b = (S.word w).law π x a b
  law_one (x) {a b} :
    (A.col (.one ..)).base.reg a → (A.col (.one ..)).base.reg b → a ≤ b →
    A.bLaw (.one ..) x a b = S.law π x a b
  integral (w f g) :
    (S.word w).sub.Sq (S.word w).sub (P.map _ f) g →
    (A.col w).Integral g
  integral_one (f g) :
    S.sub.Sq S.sub (P.map I f) g →
    (A.col (.one ..)).Integral g

end OAI.NumberTheory.BSD.C10.Carrier.Seat
