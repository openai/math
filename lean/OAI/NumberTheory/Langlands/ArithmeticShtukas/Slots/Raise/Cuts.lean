module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise.Kit
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise.FlagLift
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise.FlagCross
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise.ShiftPair
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise.ExactFee
import Mathlib.Tactic.Linarith

/-! Tilted cuts and insertions. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise

open scoped Ac

open Filter Topology
variable [Serre.Available.{0}] [Brew]
variable {I : Type} {U : UFrame I} {B : Cloud}
local notation "E" => U.brew (fun _ => B)
local notation "K" => Wires.coeff (Cloud.W E)
variable {D : DiskChart} {G : Pod.Gens B D} {S : Seed U G}

namespace Kit
variable [B.Central] (k : Kit S)
variable {c q a b l s : ℝ} {w w' : Wave D I}

lemma rCut (hw : High w c) (hb : 0 < b) (ha : b ≤ a) :
    Raised (k.A c a) (k.A c b) 0 (S.cut w a b) (k.cut c w a b) :=
  (k.flag hw (hb.trans_le ha)).cut (k.flag hw hb) ha

lemma rIncl (hc : 0 < c) (hb : 0 < b) (ha : b ≤ a) :
    Raised (k.A c b) (k.A c a) 0 (S.incl b a) (k.incl c b a) :=
  (k.flag (.origin hc) (hb.trans_le ha)).incl (k.flag (.origin hc) hb) ha

lemma cut_pure (hw : High w c) (hb : 0 < b) (ha : b ≤ a) :
    (E).R.stored.Supports ⊥ (k.cut c w a b) :=
  (k.rCut hw hb ha).pure (k.h.cut_pure w hb ha)

lemma cut_self (hw : High w c) (ha : 0 < a) : k.cut c w a a = aid _ :=
  (k.rCut hw ha le_rfl).compare (raised_aid _) rfl (k.h.cut_self _ ha)

lemma incl_cut (hw : High w c) (hb : 0 < b) (ha : b ≤ a) :
    k.incl c b a ≫ₐ k.cut c w a b = aid _ :=
  ((k.rIncl hw.pos hb ha).seq (k.rCut hw hb ha)).compare (raised_aid _) (add_zero _)
    (k.h.incl_cut w hb ha)

lemma cut_epic (hw : High w c) (hb : 0 < b) (ha : b ≤ a) (d : ℝ) :
    (K (k.cut c w a b) d).Epic :=
  epic_cut (k.incl_cut hw hb ha) d

lemma cut_cut (hw : High w c) (hl : 0 < l) (hb : l ≤ b) (ha : b ≤ a) :
    k.cut c w a b ≫ₐ k.cut c w b l = k.cut c w a l :=
  ((k.rCut hw (hl.trans_le hb) ha).seq (k.rCut hw hl hb)).compare
    (k.rCut hw hl (hb.trans ha)) (add_zero _) (k.h.cut_cut w hl hb ha)

lemma cut_cross (hw : High w c) (hv : High w' c) (e : w.Close w' q)
    (hl : 0 < l) (hb : l ≤ b) (ha : b ≤ a)
    {d} (cap : d ≤ (q-c)*(b-l)) :
    K (k.cut c w a b ≫ₐ k.cut c w' b l) d = K (k.cut c w' a l) d := by
  apply at_cap hb cap
  intro hq
  have u := (k.rCut hw (hl.trans_le hb) ha).seq (k.rCut hv hl hb)
  rw [add_zero] at u
  exact Flag.delay_cross (k.flag hw (hl.trans_le (hb.trans ha))) (k.flag hv hl)
    hq (fun _ _ _ => k.h.cut_cross e) hb ha (u.sub (k.rCut hv hl (hb.trans ha)))

private lemma pair (w : Wave D I) (hb : 0 < b) (ha : b < a) :
    (basis k.h w).Pair (a-b) (S.ins w b a) (aid _) (b := b) where
  pos := by linarith
  eqn := rfl
  land := k.h.ins_land w hb ha
  prefix_iff := by
    intro l t hl hbl e _ x d
    dsimp only [basis]
    rw [Mor.aid_seq, k.h.ins_cut w hl hbl ha e, ← Mor.seq_assoc]
    unfold Wires.Delay
    rw [(E).W.coeff_seq]
    have m := k.h.ins_monic w hl (by linarith : l < t) d
    rw [← m.cancel, Mor.zero_seq]

lemma rIns (hw : High w c) (hb : 0 < b) (ha : b < a) :
    Raised (k.A c b) (k.A c a) (-(c*(a-b))) (S.ins w b a) (k.ins c w b a) :=
  (k.pair w hb ha).integral (k.flag hw (hb.trans ha)) (k.flag hw hb) (raised_aid _)

lemma ins_pure (hw : High w c) (hb : 0 < b) (ha : b < a) :
    (E).R.stored.Supports ⊥ (k.ins c w b a) :=
  (k.rIns hw hb ha).pure (k.h.ins_pure w hb ha)

lemma ins_monic (hw : High w c) (hb : 0 < b) (ha : b < a) (d : ℝ) :
    (K (k.ins c w b a) d).Monic := by
  have e := (k.pair w hb ha).ker (k.flag hw (hb.trans ha)) (k.flag hw hb)
    (k.rIns hw hb ha) (raised_aid _) d
  rw [Mor.monic_iff_ker, e, (E).W.coeff_aid, Mor.ker_aid]

lemma ins_cut (hw : High w c)
    (hs : 0 < s) (hb : 0 < b) (ha : b ≤ a) :
    k.ins c w a (s+a) ≫ₐ k.cut c w (s+a) (s+b) =
    k.cut c w a b ≫ₐ k.ins c w b (s+b) :=
  ((k.rIns hw (hb.trans_le ha) (by linarith : a < s+a)).seq
    (k.rCut hw (add_pos hs hb) (by linarith : s+b ≤ s+a))).compare
    ((k.rCut hw hb ha).seq (k.rIns hw hb (by linarith)))
    (by linarith) (k.h.ins_cut w hb ha (by linarith) (by linarith))

lemma ins_land (hw : High w c) (hb : 0 < b) (ha : b < a) :
    k.ins c w b a ≫ₐ k.cut c w a (a-b) = 0 :=
  ((k.rIns hw hb ha).seq (k.rCut hw (sub_pos.mpr ha) (by linarith))).compare
    raised_nil rfl (k.h.ins_land w hb ha)

include k

private lemma bill (hb : 0 < b) (ha : b < a) :
    (E).W.rank (S.T b) = (E).W.rank (S.T a) - (E).W.rank (S.T (a-b)) := by
  rw [k.rank hb, k.rank (hb.trans ha), k.rank (sub_pos.mpr ha), sub_sub_cancel]

lemma plain_range (w : Wave D I) (hb : 0 < b) (ha : b < a) (d : ℝ) :
    (K (S.ins w b a) d).range = (K (S.cut w a (a-b)) d).ker :=
  exact_monic (k.h.ins_monic w hb ha d)
    (epic_cut (k.h.incl_cut w (sub_pos.mpr ha) (by linarith)) d)
    (k.h.ins_land w hb ha) (k.bill hb ha)

lemma ins_range (hw : High w c) (hb : 0 < b) (ha : b < a) (d : ℝ) :
    (K (k.ins c w b a) d).range = (K (k.cut c w a (a-b)) d).ker :=
  exact_monic (k.ins_monic hw hb ha d)
    (k.cut_epic hw (sub_pos.mpr ha) (by linarith) d)
    (k.ins_land hw hb ha) (k.bill hb ha)

end Kit
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise
