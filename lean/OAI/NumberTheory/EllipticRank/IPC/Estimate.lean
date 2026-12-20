module

public import OAI.NumberTheory.EllipticRank.IPC.Survey
public import OAI.NumberTheory.EllipticRank.IPC.Hybrid
public import OAI.NumberTheory.EllipticRank.IPC.Entropy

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

variable {K I : Shape P.g} {a b : Bundle P.W (K.prod I)}
    {k : Bundle P.W K} {i : Bundle P.W I}
    {A : D.Arm a} {J : Trio A b k i} {S V T : D.Stage}

abbrev Arm.one (A : D.Arm a) := A.stamp.one (K.prod I)

def Arm.compare (A : D.Arm a) (k : Bundle P.W K) (i : Bundle P.W I) : Cold P :=
  (A.one.prod (k.prod i)).read 1 (fun u r => (u r).1 - (u r).2)

lemma Arm.compare_slots (A : D.Arm a) (k : Bundle P.W K) (i : Bundle P.W I) :
    (A.compare k i).slots = (SlotList.single (.key A.port)).prod (k.prod i).slots :=
  Bundle.slots_prod A.one (k.prod i)

namespace Trio.Runs

lemma compare (h : J.Runs T) (m : V.Model (A.cut.post T)) :
    (A.cut.post T).τ.Good ((A.cut.post T).foot + tap J.X 1 + tap J.F 1) ∧
    V.wallet.cold ((A.compare k i).prod (b.proj 0 1)) =
      (A.cut.post T).τ.p ((A.cut.post T).foot + tap J.X 1 + tap J.F 1) := by
  let w : D.Draw A.one.slots := Draw.single A.head
  have wb : w.box = A.cut.give := Draw.single_box _
  have ws : w.beam A.one = A.out := Draw.solo_beam A.head
  let y := Draw.duo k i J.uk J.ui J.ki
  have yk : y.box ⊆ A.cut.keep T := by
    rw [Draw.duo_box]; exact Finset.union_subset h.k_keep h.i_keep

  have d : Disjoint w.box y.box := by rw [wb]; exact h.feasible.give_dis.symm.mono_right yk
  let x := Draw.duo A.one (k.prod i) w y d
  have xu : x.box ⊆ (A.cut.post T).box := by
    rw [Draw.duo_box,wb]
    exact Finset.union_subset (A.cut.mint T) (yk.trans (A.cut.save T))
  have xb : Disjoint x.box J.ub.box := by
    rw [Draw.duo_box,wb,Draw.duo_box]
    exact (h.feasible.give_dis.symm.mono_right h.b_keep).sup_left
      (J.bk.symm.sup_left J.bi.symm)
  have c := m.survey (A.one.prod (k.prod i)) b (fun u r => (u r).1 - (u r).2)
    (fun u r => (u r).2) x J.ub xu (h.b_keep.trans (A.cut.save T)) xb 1 1
  rw [Draw.duo_beam,Draw.duo_beam,ws] at c
  exact c

lemma quote (h : J.Runs T) (m : V.Model (A.cut.post T)) :
    V.wallet.cold ((A.compare k i).prod (b.proj 0 1)) ≤
      J.minorQ T + J.cableQ T + J.deltaQ T - wr b + we b + 26 * P.s.fee I.vol := by
  obtain ⟨g,e⟩ := h.compare m
  rw [e]
  have q := h.hybrid
  rw [Cut.tape,← h.feasible.foot, add_assoc, add_assoc] at q
  rw [add_assoc] at g ⊢
  rw [← Test.dil_one A.cut.freeze] at q
  apply le_trans (Cut.secant q g)
  pay [h.floor,I.vol_nonneg]

lemma estimate (h : J.Runs T) (p : A.cut.Pair S V T) :
    V.wallet.cold ((A.compare k i).prod (b.proj 0 1)) ≤
      S.wallet.q.minusK b k + S.wallet.wire b i + S.wallet.q.diff a b
        - wr b + we b + 26 * P.s.fee I.vol := by
  rw [p.pre.minusK b k J.ub J.uk h.bu h.ku J.bk,
    p.pre.wire_two b i J.ub J.ui h.bu h.iu J.bi h.fuel,
    p.pre.diff a b A.x J.ub h.sub h.bu h.ab]
  exact h.quote p.post

end Trio.Runs
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
