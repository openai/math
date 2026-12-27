module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Walk
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.SeenPull
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.House.House
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.TxnPt

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open P2 SharedCat _root_.CategoryTheory CategoryTheory Log
attribute [local instance] Vec.pushId

variable {C : Context} (W : WX C)
variable {β : Type} (r : β → W.α) {b : Budget β} (le : (W.b.comp r).LinLe b)
variable {w : W.α → Wrd W.I} (hw : W.Valid w)
local notation "V" => W.pull r b
local notation "S" => W.pullStep r b le


lemma pullStep_word (w : W.α → Wrd W.I) : (S).word w = fun j => w (r j) :=
  funext fun j => congrFun (Step.refl_word w) (r j)

lemma pullStep_tm : (S).tm = LegTwist.reindexMap r le := by
  apply TMap.ext
  intro d
  exact LegTwist.inflate_refl (V).ref ((LegTwist.reindexMap r le) d)

lemma push_pullStep (t : (V).Probe) :
    (W.scan hw).Push ((V).scan (hw.reindex r le))
      ((S).txnToG (.clear _) hw (W.pullStep_word r le w))
      (t.over W.b W.B r) t (.id _) where
  rays := (S).rays
  rays' := .id _
  pt x := by
    rw [Txn.pt_id]
    rw [((S).push_txn hw (hw.reindex r le) (W.pullStep_word r le w) t).pt]
    exact ((Step.refl W).push_txn hw hw (Step.refl_word w) (t.over W.b W.B r)).pt x |>.symm.trans
      (congrArg _ (Step.pt_refl (.clear _) hw x))


lemma pullStep_fits :
    ∃ X : Txn (Obj.change (House.pull W.B r le.le)) (LegTwist.reindexMap r le)
           (W.station.X w) ((V).station.X (w ∘ r)),
      ∀ (t : (V).Probe) (x : Pt (W.station.X w)),
        (((V).scan (hw.reindex r le)).test t).pt (X.pt x) =
          ((W.scan hw).test (t.over W.b W.B r)).pt x := by
  rw [← pullStep_tm]
  exact ⟨_, fun t x => ((W.push_pullStep r le hw t).pt x).trans (Txn.pt_id _)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
