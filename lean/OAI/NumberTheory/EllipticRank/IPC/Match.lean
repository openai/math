module

public import OAI.NumberTheory.EllipticRank.IPC.Trio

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

private lemma color_shift :
    (A.cut.foyer T).May (tap J.color 1) (tap J.delta 1 + tap A.f.sym) P.s.dust := by
  have u := h.send (h.R.typed_sub h.type_img h.typeF) 1 0 le_rfl
  rw [sub_zero,zero_mul,abs_one,add_zero,one_mul] at u
  exact ((h.R.T_sub A.f h.type_img h.typeF).symm.tap u).up
    (add_le_add (tap_right (a := J.delta) le_rfl) le_rfl)

lemma add_difference {U v}
    (t : Tab (A.cut.foyer T) (A.deck T) U v)
    (e : tap J.delta ≤ U) (c : tap J.color ≤ U) :
    Tab (A.cut.foyer T) (A.deck T) (U + tap J.delta 1 + tap J.color 1)
      (v + (J.deltaQ T + P.s.dust)) := by
  have l : T.τ.Live T.foot J.delta := .le h.delta0
  have q := h.good.H_bid (h.promote l)
  rw [h.H l,Arm.Loaded.deck_stamp] at q
  have q' := q.use h.color_shift (Test.both Test.snd_le (by unfold Arm.deck; skim))
  rw [add_assoc]
  refine t.grow q' (by rw [Arm.Loaded.deck_stamp]; skim) (.add ?_ ?_)
    (.add (Live.tap (h.promote l) _) (Live.tap h.liveColor _))
  · exact .tap 0 1 e (by skim) (by simp)
  · exact .tap 0 1 c Test.snd_le (by simp)

private lemma start :
    Tab (A.cut.foyer T) (A.deck T)
      (T.foot + tap A.f.sym (Arm.m D) + tap A.p.sym + tap A.y)
      (A.spark T + Arm.m D * E.rate D.machine.fuel + 2*P.s.dust) := by

  have u := h.send h.type_img 1 1 zero_le_one
  rw [sub_self,abs_one,one_mul,one_add_one_eq_two] at u
  have i := h.boot (h.fire 1) (Arm.m D) 0
  rw [zero_mul,add_zero,h.spark] at i
  exact ⟨h.good,(i.use u (by skim)).down (by change _ ≤ _ + tap A.y; skim),
    .add (.blind (by simp [Arm.deck])) h.y⟩

lemma match_bid :
    (A.cut.foyer T).Bid none
      (T.foot + tap A.f.sym (Arm.m D) + tap A.p.sym + tap A.y + tap J.X 1 +
        tap J.minor 1 + tap J.cable 1)
      (J.bid T) := by
  have l : T.τ.Live T.foot J.minor := .le h.minor0
  have t := h.start.extendOne (h.promote l) (h.minor0.trans (by skim))
  rw [h.H l,← minorQ] at t
  have u := h.send h.typeF 1 1 zero_le_one
  rw [sub_self,abs_one,one_mul,one_add_one_eq_two] at u
  change (A.cut.foyer T).May (tap J.Y) _ _ at u
  have t := t.append u (Test.both (J.minor_F Test.snd_le) (by skim)) h.liveY
  have t := t.extendOne h.liveCable (Test.tap_sub (h.i0.trans (by skim)) Test.snd_le)
  rw [h.cableH] at t
  have t := h.add_difference t (h.delta0.trans (by skim)) (Test.tap_sub (by skim) (by skim))
  refine (t.bid.down ?_).mono (by unfold bid; linarith only)
  exact Test.both (Test.both (Test.both (by skim)
    (J.build (by skim) (by skim) (by skim) (by skim))) (by skim)) (by skim)

end Runs
end Trio
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
