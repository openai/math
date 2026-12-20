module
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Theory
public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.Action
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Trans

/-!
# Wires to neutral voters

Every vertex evaluation on RF, generically, is naturally isomorphic
to a tape evaluation.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Rot
open Sheet Map

def gaugeWidth : SlotV → ℝ
  | .tape w => w
  | .slot B _ => B.mass

variable (W : Coh) [W.Here] (P : GoodSet) [W.RRegular P]

structure Wires where
  route (i : SlotV) : (W.gv P i).Trans (W.gv P (.tape (gaugeWidth i)))
  iso (i X) : ((route i).app X).Iso
  tape (w X) :
    (route (.tape w)).app X = ((W.gv P (.tape w)).ob X).id

def edgeTrans (e : SlotE) : (W.gv P e.src).Trans (W.gv P e.tgt) :=
  ((W.rack P).edge e).post W.η (by intros; wt)

theorem edgeTrans_app (e : SlotE) (X) :
    (edgeTrans W P e).app X = W.η.arr ((W.rf X).arr e) := rfl

private theorem slot_slot (B) (u v) :
    ∃ t : (W.gv P (.slot B u)).Trans (W.gv P (.slot B v)), t.IsIso := by
  obtain ⟨p, hp⟩ := P.exists_mem
  have iso {a b} (h : a ≤ b) :
      (edgeTrans W P (.slot B ⟨p, a, b⟩)).IsIso :=
    fun X _ => ((W.isRF X).sharp B hp h).generic
  rcases le_total u v with h|h
  · exact ⟨_, iso h⟩
  · exact ⟨_, Trans.isIso_inv (iso h) (by intros; wt)⟩

theorem wires [SlotTheory] : Nonempty (Wires W P) := by
  have path (B : Box) (w) :
      ∃ t : (W.gv P (.slot B w)).Trans (W.gv P (.tape B.mass)), t.IsIso := by
    have iso : (edgeTrans W P (.eval B B.mass)).IsIso :=
      fun X _ =>
        let h := (W.isRF X).maxEval
        ⟨h.eval_mono le_rfl, h.eval_epi le_rfl⟩
    obtain ⟨_, ht⟩ := slot_slot W P B w B.mass
    exact ⟨_, (Trans.isIso_inv iso (by intros; wt)).comp ht⟩
  choose t ht using path
  let route (i : SlotV) : (W.gv P i).Trans (W.gv P (.tape (gaugeWidth i))) :=
    match i with
    | .tape w => .refl _
    | .slot B w => t B w
  exact ⟨route, fun
    | .tape _, X => Ob.iso_id _
    | .slot B w, X => ht B w X (by wt), fun _ _ => rfl⟩

end OAI.NumberTheory.BSD.RADCOM.Rot
