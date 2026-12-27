module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Coords
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.AQSupport
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Joint

/-!
Support of Lie coordinates, via joint control.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
open Log _root_.CategoryTheory CategoryTheory Module Common

variable {C : Context} (P : Pool C)
variable {Y : GS ℚ} [Y.IsSplitSemiAV] {a : Shape} (M : OneMotive Y a)

theorem lie_col_over (v) :
    ((P.lie M).col v).over (C.R.paletteAQ.live P.supp) :=
  ((shows_lie C M).col v).over P

theorem lie_row_over (u) :
    ((P.lie M).row u).over (C.R.paletteAQ.live P.supp) :=
  ((shows_lie C M).row u).over P

variable (Y) {ι : Type} (b : Basis ι ℚ Y.Lie)

theorem c_mem (i j) : P.c Y b i j ∈ C.R.paletteAQ.live P.supp :=
  P.lie_row_over Y.emptyMotive (b.coord i) () j

theorem cInv_mem (j i) : P.cInv Y b j i ∈ C.R.paletteAQ.live P.supp :=
  P.lie_col_over Y.emptyMotive (b i) j ()

variable [Fintype ι] [DecidableEq ι]

theorem cIso_hom_over :
    (P.cIso Y b).hom.over (C.R.paletteAQ.live P.supp) :=
  P.c_mem Y b

theorem cIso_inv_over :
    (P.cIso Y b).inv.over (C.R.paletteAQ.live P.supp) :=
  P.cInv_mem Y b

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
