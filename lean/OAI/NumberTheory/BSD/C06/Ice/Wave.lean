module

public import OAI.NumberTheory.BSD.C06.Ice.Finish
public import OAI.NumberTheory.BSD.C06.Ice.EastRect
public import OAI.NumberTheory.BSD.C07.Rays.North
public import OAI.NumberTheory.BSD.C07.Rays.Gather
import OAI.NumberTheory.BSD.C07.Pair.Plus.Cap

/-!
High display and score lower bound for the tensor push;
assuming rows fit in row packets.
-/

noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen
namespace OAI.NumberTheory.BSD.C06.Ice.Test
open Pair C07

variable [RFClosed] {S : ArithSys} {E : Geo}
variable {ι : Type} [Fintype ι] (T : Test ι) (x : T.Trial)
variable (D : Source S E .M ι)

public abbrev topBoard := (T.game x D).board T.topY (T.topZ x)

public abbrev high :=
  (T.topBoard x D).diags (fun b => .axis (T.f.pick b)) T.f.pick 0 (fun _ => x.l) (fun _ => x.e)

public abbrev north := (T.game x D).liftNorth T.V T.topY

public abbrev wave := ((T.north x D).tens (T.east x D)).send (T.high x D)

public lemma fit : (T.game x D).Fit T.topY (T.topZ x) :=
  D.fit T.S x T.topY_pos (T.topZ_pos x)

private lemma board_eq :
    T.topBoard x D = D.board x (T.aa N) (T.bb (10*N)) := by
  rw [Source.board, T.smul_aa, T.smul_bb]
  rfl

public lemma high_display [CoupledCutsAPI] (hD : D.Valid) :
    (T.game x D).Display T.topY (T.topZ x) (T.cut D x) (T.high x D) := by
  rw [cut, D.cut_pair]
  have hc := CoupledCutsAPI.cuts (C := T.game x D) (hD.coupled T.S x) (T.fit x D)
  refine hc.diags T.f.pick_injective T.f.pick_injective 0 (fun _ => x.slope) ?_
  intro i
  rw [← (T.fit x D).crit, show (T.game x D).board _ _ = _ from T.board_eq x D]
  exact (D.e_lt_crit x T.ready_top (T.f.pick_mem i)).le

private abbrev yCell (p q : Dyad) : ((T.game x D).V.gen.eval T.V).DCut :=
  (T.spire D).pixel S.A.genPoint x.B x.B.m p q

private lemma burst_eq :
    (T.spire D).burst S.A.genPoint x.B x.B.m = T.north x D := by
  refine congrArg Burst.mk (funext fun i => ?_)
  exact AC.Bundle.Hom.comp_fiber
    (D.marks.slotMap x.B x.B.m T.S.y.view T.topY)
    ((T.vSlot D x.B x.B.m).act T.V T.crown i.val)

private lemma yCell_eq (p q) :
    T.yCell x D p q = (T.north x D).send
      ((T.topBoard x D).yRect (fun b => .axis (T.f.pick b)) p q T.dy) := by
  rw [yCell, Icicle.pixel, T.burst_eq]
  rfl

variable [BoardAPI] {D}

private lemma box (hD : D.Valid) (p q : Dyad) :
    T.yCell x D p q ⊗ᵈ T.zCell x D p q ≤ T.wave x D := by
  have hb : (T.topBoard x D).Valid .full := by
    rw [T.board_eq]
    exact hD.board x T.ready_top
  rw [T.yCell_eq, zCell, ← Burst.tens_send]
  unfold wave high
  apply Burst.mono
  exact hb.rect_le_pair (l := x.l) (e := x.e) (d := T.dy) (k := T.dz x)
    (fun b => .axis (T.f.pick b)) T.f.pick p q
    (by exact_mod_cast T.dy_pos.le)
    (by exact_mod_cast (T.dz_pos x).le) (by
      rw [add_comm]
      exact (T.cutoff x).le)

variable [LexLength] [HorizontalPacketAPI] [Horiz.PktPanelAPI] [LocalPanel.TensorAPI]

public lemma wave_lower (hD : D.Valid)
    (e : ((T.game x D).H.gen.eval (T.W x)) ≅ₒ (horizObj S.coord (T.tipped x)).fiber)
    (shear : ∀ p q, T.zCell x D p q ≤ e.hom.dmap
      (horizPkt S.coord auxCurve (T.tipped x) T.f.j
        ((turnDyad p + q : Dyad) : Pt) (2*T.dz x)))
    (a : Pattern N Dyad) (ha : a.Good turnDyad) :
    T.score D x a * T.zUnit x ≤ len (T.wave x D) := by
  let row (i : Rows N) := e.hom.dmap (horizPkt S.coord auxCurve (T.tipped x) T.f.j
    (a.tag i) (2*T.dz x))
  have le (i : Cells N) : (a.grid (T.zCell x D)) i ≤ row (a.row i) := by
    unfold row
    rw [← ha.label]
    exact shear _ _
  exact a.score_mul_le (drect _ _) (a.grid (T.yCell x D))
    (a.grid (T.zCell x D)) (T.wave x D)
    (fun i => T.box x hD _ _) (T.zUnit x) (fun i => T.zCell_len x D hD _ _)
    row le (direct S T x e ha.tag_inj)

end OAI.NumberTheory.BSD.C06.Ice.Test
