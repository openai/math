module

import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Flag
public import OAI.NumberTheory.Langlands.BlochKato.World.Bellows.Budget
public import OAI.NumberTheory.Langlands.BlochKato.World.Lit.Stack
import OAI.NumberTheory.Langlands.EN.ReadLine
import OAI.NumberTheory.Langlands.MarkerLaws
import OAI.NumberTheory.Langlands.Port.PortTensor
import OAI.NumberTheory.Langlands.ScoreTensorSpace

/-!
# Blowing up a mask into an arithmetic graph reading
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.World.Bellows

open ArithmeticIntersections Packet EN Lab GaloisReciprocity Winding

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
variable {C : Reel K} {ℓ : Nat.Primes} {k : ℕ}
variable {B E : Base} {r : Arith.Reversal B.R E.R}
variable [Arith.HaveSys] [E.R.Ambient] {s : Mixed.Spindle E.R} {N : Sky finiteKit E.R}
variable (g : GLift N) (W : World C k B E r ⟨s,g.regs 1⟩)
variable {Y Z : ALab finiteKit}


variable {A D : Lab finiteKit}

omit [Arith.HaveSys] in
private theorem ge_act {U V : Row E.R.B} (i : U.Iso V) (x : E.R.generic U) (t : ℝ) :
    (V.toScore (E.R.generic.act i x)).ge t =
      (Port.ofIso i.toIsoA).cut ((U.toScore x).ge t) := by
  erw [Row.toScore_act,Port.cut_ofIso]
  rfl

theorem flag_gate (e : Gate A D) (x : State N.gen A) (t : ℝ) :
    (g.flag 1 (push e x)).ge t =
      (Port.ofIso ((g.regs 1).bGate e)).cut ((g.flag 1 x).ge t) := by
  rw [GLift.flag,(g.gen 1).map_push]
  exact ge_act ..

omit [Arith.HaveSys] in
private theorem ge_cyl (U : Row E.R.B) {V : Row E.R.B} (x : E.R.generic V) (t : ℝ) :
    ((U * V).toScore (E.R.generic.mul 0 x)).ge t =
      (Port.inr U.bdl.inB V.bdl.inB).cut ((V.toScore x).ge t) := by
  rw [Row.toScore_mul, Row.toScore_zero, Score2.tensor, IndepPair.zero_tensor2, Port.cut_inr]
  erw [Sb.top_tensor]
  rfl

theorem flag_right (A : Lab finiteKit) (x : State N.gen D) (t : ℝ) :
    (g.flag 1 ((0 : State N.gen A) ⊗ₑ x)).ge t =
      ((g.regs 1).bRight A D).cut ((g.flag 1 x).ge t) := by
  erw [GLift.flag, (g.gen 1).map_tens, (g.gen 1).map_zero, Regs.bRight, Port.cut_trans]
  refine (ge_act ..).trans ?_
  exact congrArg ((Port.ofIso ((g.regs 1).bMul A D)).cut) (ge_cyl ..)

variable [HaveMarker]
variable {H : Heat W.Ext} (h : W.Lit g H)
variable (y : Mark.Place Y.lab) (z : Mark.Place Z.lab) (d : Disjoint y.wires z.wires)
include h

theorem bare_trace (u : ℝ) :
    W.fresh.emb (OrderDual.ofDual ((H.line z.wires 1).val.gt (-u))) =
      W.marker.putCut (y.prod z d) ((g.flag 1 (readLine N.gen (.snd ..) 1)).ge u) := by
  rw [h, readLine_snd, flag_right]
  exact (W.marker.putCut_right ..).symm

theorem mask_trace (a : Y →+ Z) (u : ℝ) :
    W.fresh.emb (OrderDual.ofDual ((W.maskLine H y z d a).val.gt (-u))) =
      W.marker.putCut (y.prod z d) ((g.flag 1 (readLine N.gen (graph Y Z a) 1)).ge u) := by
  erw [maskLine,graph,readLine_pull,flag_gate, ← W.marker.act_putCut_gate, ← bare_trace g W h]
  rw [Centered.val_smul,Score2.toScore_smul,Score.smul_eq,RankMono.gt_mapScore]
  exact W.fresh_emb_circuit _ _

omit h [HaveMarker] in
theorem flag_speed [IsCone N.gen] (P : Piece A Z.lab) (hne : 1 < Nat.card Z) (u : ℝ) :
    (g.flag 1 (readLine N.gen P 1)).ge (speed Z * u) =
      (g.flag 1 (readLine N.gen P (speed Z)⁻¹)).ge u := by
  have d := speed_pos hne
  have e : readLine N.gen P 1 = dilate (speed Z) (readLine N.gen P (speed Z)⁻¹) := by
    rw [dilate_readLine _ _ _ d.le,mul_inv_cancel₀ d.ne']
  rw [e,g.flag_dilate,Score2.dilate_eq]
  erw [Score.ge_scale _ d,mul_div_cancel_left₀ _ d.ne']

omit h
variable [IsCone N.gen]
variable {y z d}

/-- World mask test written jointly as a rectangle union. -/
def Rects (P : Pack) (p : Mark.Place A) (X : W.mega.space.pred Mat.one)
    (U : ((s.X P.size).tensor (g.row 1 A).bdl).Cut) : Prop :=
  ∃ (ι : Type) (u : ι → Profile (C.A k)) (v : ι → (g.row 1 A).bdl.Cut),
    X = (⨆ i, W.stage.slot P (.single 0 ((u i).pull (C.label k))) ⊓ W.marker.putCut p (v i)) ∧
    U = ⨆ i, (s.slot P.size (C.F k) (u i)).tensor (v i)

theorem flare_rects (hne : 1 < Nat.card Z) (P : Pack) (f : C.A k → Profile (C.A k))
    (b : ℝ → ℝ) (m : C.A k → Centered W.Ext) (p : Mark.Place A)
    (a : C.A k → Piece A Z.lab)
    (e : ∀ i u, W.fresh.emb (OrderDual.ofDual ((m i).val.gt (-u))) =
      W.marker.putCut p ((g.flag 1 (readLine N.gen (a i) 1)).ge u)) :
    Rects g W P p (W.flareSlot P f b m)
      (⨆ i, ⨆ t, (s.slot P.size (C.F k) ((b (speed Z * t)).toNNReal • f i)).tensor
        ((g.flag 1 (readLine N.gen (a i) (speed Z)⁻¹)).ge t)) := by
  refine ⟨_ × ℝ, fun it => (b (speed Z * it.2)).toNNReal • f it.1,
    fun it => (g.flag 1 (readLine N.gen (a it.1) (speed Z)⁻¹)).ge it.2, ?_, ?_⟩
  · rw [iSup_prod,flareSlot]
    refine iSup_congr fun i => ?_
    have mlt : Function.Surjective (speed Z * ·) :=
      fun t => ⟨t / speed Z, mul_div_cancel₀ _ (speed_pos hne).ne'⟩
    rw [← mlt.iSup_comp]
    refine iSup_congr fun t => ?_
    rw [e,flag_speed g _ hne]
  · rw [iSup_prod]

end OAI.NumberTheory.Langlands.BlochKato.World.Bellows
