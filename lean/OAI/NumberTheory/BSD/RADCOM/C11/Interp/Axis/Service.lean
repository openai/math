module
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.Poincare
public import OAI.NumberTheory.BSD.RADCOM.C11.Interp.Unary
public import OAI.NumberTheory.BSD.RADCOM.C11.Interp.Binary
public import OAI.NumberTheory.BSD.RADCOM.C11.Interp.SecService
public import OAI.NumberTheory.BSD.RADCOM.EC.C11.PathFacts
public import OAI.NumberTheory.BSD.RADCOM.EC.C11.CodeFacts
import OAI.NumberTheory.BSD.RADCOM.C11.Interp.Axis.Match
import OAI.NumberTheory.BSD.RADCOM.C11.XY.Anchor

/-!
# Interpolation theorem, unary case
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C11.XY

open AG AG.Space C11EC

theorem unaryService [GaugeOp.SecService] [GrAssign.BinaryService]
    [CodeFacts] [PathFacts] [CubeLaw] [Op.MinimalService] :
    GrAssign.UnaryService := by
  constructor
  intro Ω C D _ _ _ _ _ _ _ _ _ _ X W Λ _ gr ops sel T setup moment detect
  have h : Sharp gr ops sel T := ⟨⟨setup,detect⟩,moment⟩
  obtain ⟨b,hb⟩ := exists_long T setup.symm
  obtain ⟨P,hm,hn,comm,predict⟩ := anchor_gauge (U := h.U) (h.grid hb)
  have compat : ∀ p, sel.Commutes p → gr.Keeps p → P.Comm p :=
    fun p hc hk => comm p (h.transfer_U hb p hc hk)
  have pred : h.Predicts b P :=
    fun i c n h' => predict i c n h' (hb.one_le.trans h')
  exact ⟨P,hm,hn,compat,fun _ =>
    h.matched hb pred (fun s => compat _ (sel.commutes_event s) (setup.keeps s))⟩

end OAI.NumberTheory.BSD.RADCOM.C11.XY
