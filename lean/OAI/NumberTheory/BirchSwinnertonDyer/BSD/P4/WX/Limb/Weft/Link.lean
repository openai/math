module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb.Weft
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TxnG
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.SensorWeft

/-!
# Compatibility of external comparison with growing the windows

Use `s.Link` to specify how limbs grow along window step `s`.
As with associativity, it is enough to check compatibility of the
coordinate pairings. For scalar spectators this is automatic.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb
open P2

variable {C : Context} {V W : WX C} {s : V.Step W}
variable {L M : V.Limb} {L' M' : W.Limb}
variable {x : V.α → Wrd L.I} {y : V.α → Wrd M.I} {z : V.α → Wrd V.I}
variable {x' : W.α → Wrd L'.I} {y' : W.α → Wrd M'.I} {z' : W.α → Wrd W.I}

theorem Weft.pt_step
    (f : s.Link L L') (l : s.Link M M')
    (w : Weft L M x y z) (k : Weft L' M' x' y' z')
    (ex : f.step.word x = x') (ey : l.step.word y = y') (ez : s.word z = z')
    (pair : ∀ i a b a' b', HEq a a' → HEq b b' →
      HEq (w.pair (s.r i) (a,b)) (k.pair i (a',b')))
    (g : Glass C.R) (p : Pt (L.wx.XG g x)) (q : Pt (M.wx.XG g y)) :
    (s.txnToG g w.final ez).pt ((w.stack g).pt p q) =
      (k.stack g).pt ((f.step.txnToG g w.left ex).pt p) ((l.step.txnToG g w.right ey).pt q) := by
  exact Weft.stepImpl f l w k ex ey ez pair g p q

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb
