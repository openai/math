module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.FiRear
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb.Weft

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.FiSleeve

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open P2 SharedCat _root_.CategoryTheory CategoryTheory Log

variable {C : Context}

open scoped ObjLinear
variable {W : WX C}

namespace Ward
variable {L M : W.Limb} {V : Primary}
variable {c : ℝ} {ps : List (Cut W.T)}

section Left
variable {x : L.I} {qs : List (Cut L.wx.T)}

theorem stack_row_left (h : L.wx.Ward qs x c) (k : W.Ward ps (L.e x) c)
    (r : L.wx.Rear) (s : W.Rear)
    {Y : M.wx.Tray} (o : M.wx.Orderly Y.ps)
    (p : Nat.Primes)
    (w : L.QWeft M (.towerPlus _ p)
      (L.wx.shelf qs r.word) Y (W.shelf ps s.word))
    (v : L.QWeft M (.towerPlus _ p)
      (L.wx.shelf qs (r.voice V x c)) Y (W.shelf ps (s.voice V (L.e x) c)))
    (t : ∀ i a b z, v.pair i (r.pair V x c i (a,b),z) = s.pair V (L.e x) c i (a,w.pair i (b,z)))
    (l : Module.Dual ℚ_[p] (V.dR p)) :
    v.stack.NatRel w.stack ((h.jetRear r V p).row l) (𝟙 _) ((k.jetRear s V p).row l) := by
  exact stack_row_left_impl h k r s o p w v t l

end Left


section Right
variable {x : M.I} {qs : List (Cut M.wx.T)}

theorem stack_row_right (h : M.wx.Ward qs x c) (k : W.Ward ps (M.e x) c)
    (r : M.wx.Rear) (s : W.Rear)
    {Y : L.wx.Tray} (o : L.wx.Orderly Y.ps)
    (p : Nat.Primes)
    (w : L.QWeft M (.towerPlus _ p)
      Y (M.wx.shelf qs r.word) (W.shelf ps s.word))
    (v : L.QWeft M (.towerPlus _ p)
      Y (M.wx.shelf qs (r.voice V x c)) (W.shelf ps (s.voice V (M.e x) c)))
    (t : ∀ i a b z, v.pair i (z,r.pair V x c i (a,b)) = s.pair V (M.e x) c i (a,w.pair i (z,b)))
    (l : Module.Dual ℚ_[p] (V.dR p)) :
    v.stack.NatRel w.stack (𝟙 _) ((h.jetRear r V p).row l) ((k.jetRear s V p).row l) := by
  exact stack_row_right_impl h k r s o p w v t l
end Right

end Ward
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
