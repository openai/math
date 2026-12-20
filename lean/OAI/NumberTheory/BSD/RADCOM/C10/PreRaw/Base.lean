module
public import OAI.NumberTheory.BSD.RADCOM.C10.PreRaw.Cell
import OAI.NumberTheory.BSD.RADCOM.C10.PreRaw.Horizontal
import OAI.NumberTheory.BSD.RADCOM.Pressure.Pens

/-!
# Cell base laws and comparison transfer
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Engine
open Sheet Diag OAI.NumberTheory.HeckeWeil.AR C11 Word Cfg
open scoped Quaternion

set_option linter.unusedSectionVars false

variable [UPTheory] [Pack.Theory.{1}] [Coh.ChartTheory]
namespace Letter
variable {E : Engine} (L : Letter E)
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable [Nonempty I] [Nonempty J] [Nonempty K]
variable [DecidableEq I] [DecidableEq J] [DecidableEq K]

variable (A : (L.W I).Col)

theorem base : (L.display.cell A).Base where
  ebase := L.ebase A
  closed := L.closed A
  full := L.cell_full A
  reg x _ h := L.reg (A := A) h (L.hm x)
  agree x _ h := L.deg (A := A) h x
  continuous {_} _ {p} n v t := by
    have h := L.frame A
    simp_rw [L.cell_P_h A p, h.hor]
    exact h.live.continuous_P (L.center I) (n.map Subtype.val) v t
  scale n v x t _ hs := by
    have h := L.frame A
    rw [L.cell_P_h, L.cell_P_h, h.hor, h.hor]
    exact h.live.scale_P (L.center I) (n.map Subtype.val) v x hs (E.atH _ _) t

theorem variant (m) : (L.display.cell A).Variant (L.coord m) (L.realize.horizontalLat A m) where
  full := (L.full_horizontal A m).full_lat
  top :=
    (L.degree (L.full A) m).symm.trans (L.deg (L.full A) _).symm
  pressure n v t := by
    have h := L.frame A
    rw [L.horizontal_P, L.cell_P_h, h.horizontal, h.hor]
    exact h.live.at_P (L.center I) (n.map Subtype.val) v (L.at_configs m) t

theorem compared {e} (h : L.display.Success L.β e) :
    L.realize.Compared L.quat.words Quat.translate L.β.val e.correction L.vis where
  cmp A m :=
    (h.cell A).compare (L.coord m) (L.variant A m) (L.dense A)

end Letter
end OAI.NumberTheory.BSD.RADCOM.C10.Engine
