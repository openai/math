module

public import OAI.NumberTheory.EllipticRank.IPC.Recoup

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.IPC
open Gems _root_.OAI.NumberTheory.EllipticRank.Inv LEX LEX.Env
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test Read)
open scoped Classical
open Inv.Palette Inv.Palette.Wallet
open Trace

namespace Expedition
variable {E : Env} {P : Palette} {D : Expedition E P}

namespace Trio
variable {K I : Shape P.g} {a b : Bundle P.W (K.prod I)}
    {k : Bundle P.W K} {i : Bundle P.W I}
    {A : D.Arm a} {J : Trio A b k i} {T : D.Stage}

namespace Runs
variable (h : J.Runs T)
include h

lemma hybrid :
    (A.cut.foyer T).Bid none
      (A.cut.tape T + tap J.X 1 + tap J.F 1)
      (A.spark T + Arm.dues D I + J.minorQ T + J.cableQ T + J.deltaQ T -
        wr b + we b + 10*P.s.dust) := by
  let G := T.foot + tap A.y + tap J.X 1
  have l : (A.cut.foyer T).Bid none
      (G + tap J.F + tap A.f.sym (Arm.m D) + tap J.Y (1 + -1) + tap A.p.sym)
      (J.bid T + (- wr b + we b + P.s.dust)) := by
    rw [add_neg_cancel]
    unfold G
    exact h.recoup.down (Test.both (Test.both (Test.both (Test.both (by skim)
      (h.f0.trans (by skim))) (by skim)) (by skim)) (by skim))

  have r : (A.cut.foyer T).Bid none
      (G.stamp 0 + tap J.F + tap A.f.sym + tap A.p.sym 1) I.vol := by
    have z := h.boot_zero 0 1
    rw [zero_mul,zero_add,one_mul] at z
    have k : (A.cut.foyer T).Knows G (A.deck T) :=
      .add (.add (.le (Test.fst_le.trans Test.fst_le)) h.y) (Live.tap h.liveX _)
    have z := z.furnish (by rw [Arm.Loaded.deck_stamp]; unfold Arm.deck; skim; norm_num) k
    exact z.down (Test.both (Test.both (Test.both Test.snd_le (h.f0.trans (by skim)))
      (by skim)) (by skim))

  have c := (h.R.trampoline h.small A.f h.typeF (b := -1) (by norm_num)).joint A.p l r
  rw [show (2:ℝ)+ -1 = 1 by norm_num] at c
  change (A.cut.foyer T).Bid none
    (G + tap J.F 1 + tap A.f.sym (Arm.m D) + tap A.p.sym 1 + tap A.z 1) _ at c
  unfold G at c
  exact (c.down (Test.both (Test.both
    (h.do_tape (by skim) (by skim) (by skim) (by skim) (by skim))
    (by skim)) (by skim))).mono (by unfold bid Arm.dues; linarith only)

end Runs
end Trio
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
