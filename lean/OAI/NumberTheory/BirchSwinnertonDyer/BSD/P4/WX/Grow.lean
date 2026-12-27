module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.X
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CellGlass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Match
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Txn
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Change
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WindowSteps

/-!
# Step comparison

`txnTo` is the leg sheaf comparison across window steps.
`txnTo_refl_agrees` and `txnTo_trans_agrees` give coherence
for identity and composite steps.
`Cell` for applications to coordinates.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open P2 SharedCat _root_.CategoryTheory CategoryTheory

variable {C : Context} (W : WX C)

/-- Leg PMat in a window. -/
abbrev X (w : W.α → Wrd W.I) : Sh W.I W.T (Obj W.vp) := C.Xleg W.b W.B w

/-- Window ray pair system. -/
abbrev rays := TTb.rays W.b W.I

theorem isPMat {w : W.α → Wrd W.I} (h : W.Valid w) :
    IsPMat W.rays (W.X w) :=
  C.isPMat_Xleg h

namespace Step

variable {W} {V U : WX C} (s : W.Step V) (t : V.Step U)

theorem rays : s.tm.Rays W.rays V.rays :=
  (LegTwist.reindexMap_rays s.r s.linLe).trans (LegTwist.inflateTMap_rays _ _ _)

variable {x : W.α → Wrd W.I} {y : V.α → Wrd V.I} {z : U.α → Wrd U.I}

/-- WX step comparison on leg PMats. -/
noncomputable def txnTo (hx : W.Valid x) (e : s.word x = y) :
    Txn (Obj.change s.pull) s.tm (W.X x) (V.X y) := by
  exact s.rawTxn hx e

/-- WX step comparison on leg PMats. -/
abbrev txn (hx : W.Valid x) := s.txnTo hx rfl

theorem txnTo_refl_agrees (hx : W.Valid x) :
    ((refl W).txnTo hx (refl_word x)).Agrees (.id _)
      (Obj.changeId _).hom (fun _ => by rw [refl_tm]) := by
  exact rawTxn_refl hx

theorem txnTo_trans_agrees (hx : W.Valid x) (hy : V.Valid y)
    (e : s.word x = y) (f : t.word y = z) :
    ((s.trans t).txnTo hx (show (s.trans t).word x = z by rw [trans_word, e, f])).Agrees
      ((s.txnTo hx e).trans (t.txnTo hy f)) (Obj.changeComp s.pull t.pull).hom
      (fun _ => by rw [trans_tm]) := by
  exact s.rawTxn_trans t hx hy e f (by rw [trans_word, e, f])

end Step
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
