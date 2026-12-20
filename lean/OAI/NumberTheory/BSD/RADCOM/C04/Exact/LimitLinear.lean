module
public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.Limit
public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.Generic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Diagram.Linear
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.SquareLinear

/-! # Linearity of the limit RF functor -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Limit
open Sheet

variable {ι : Type*} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
variable {W V : Coh} [W.Here] [V.Here]
variable (L : Limit U (fun _ => W) V)
variable (P : GoodSet) [W.RRegular P] [V.RRegular P] [L.RFRegular P]
variable {K : Type*} [Field K]
variable [W.C.Linear K] [W.G.Linear K] [W.η.Linear K]
variable [V.C.Linear K] [V.G.Linear K] [V.η.Linear K] [L.g.Linear K]

instance : (L.rf P).Linear K := by
  have := V.reflects_gv P (i := .tape 1) (by simp)
  exact (L.rfSquare P (.tape 1)).linear K

end OAI.NumberTheory.BSD.RADCOM.Coh.Limit
