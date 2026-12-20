module

public import OAI.NumberTheory.BSD.C06.Pair.SourceAPI
public import OAI.NumberTheory.BSD.C07.Rays.API
public import OAI.NumberTheory.BSD.C07.Rays.Shear
public import OAI.NumberTheory.BSD.C07.Pair.BoardAPI
public import OAI.NumberTheory.BSD.C07.Pair.Plus.VerticalPacket
public import OAI.NumberTheory.BSD.C07.Pair.Plus.HorizontalPacket
public import OAI.NumberTheory.BSD.C07.Horiz.Packets.PanelSpec
public import OAI.NumberTheory.BSD.C04.Packet.TensorSpec
public import OAI.NumberTheory.BSD.C04.LocalEval.Defs
public import OAI.NumberTheory.BSD.C04.Slot.API
public import OAI.NumberTheory.BSD.C06.LexCut.RedWidth
import OAI.NumberTheory.BSD.C06.Ice.Wave
import OAI.NumberTheory.BSD.C07.Rays.Split

/-!
# Ice theorem

Combine mixed wave bound, split display, shear.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2

open OAI.NumberTheory.RankCircuits.EC (Geo)
namespace OAI.NumberTheory.BSD.C06.Ice
open Pair C07 AG
open scoped ComplexOrder

variable [_root_.OAI.NumberTheory.BSD.RFClosed] [_root_.OAI.NumberTheory.BSD.C07.ShearAPI]
  [_root_.OAI.NumberTheory.BSD.C07.CoupledCutsAPI] [_root_.OAI.NumberTheory.BSD.C07.AmbientAPI]
  [_root_.OAI.NumberTheory.BSD.C07.BoardAPI] [_root_.OAI.NumberTheory.BSD.AG.stage.GradeAPI]
  [_root_.OAI.NumberTheory.BSD.AG.EncodeAPI] [_root_.OAI.NumberTheory.BSD.LexLength]
  [_root_.OAI.NumberTheory.BSD.C07.HorizontalPacketAPI]
  [_root_.OAI.NumberTheory.BSD.Horiz.PktPanelAPI]
  [_root_.OAI.NumberTheory.BSD.LocalPanel.TensorAPI]

private lemma pays {S : ArithSys} {E : Geo}
    {ι : Type} [Fintype ι]
    {D : Source S E .M ι} (hD : D.Valid)
    (T : Test ι) (x : T.Trial) :
    T.Pays D x := by
  intro a ha
  have h : (T.game x D).Valid := hD.coupled T.S x
  have hv : T.V ≤ (T.game x D).view.wt T.topY :=
    T.V_le_top.trans_eq (T.S.y.view_wt _).symm
  have hw : T.W x ≤ (T.game x D).zwidth (T.topZ x) :=
    (T.W_le_top x).trans_eq (T.S.z.diag_eq_diagW _)
  rw [h.len_split T.V_good (T.W_good x) hv hw (T.high_display x D hD)]
  have he := T.W_eq x
  rw [T.S.z.diag_eq_diagW] at he
  have lt {i} (hi : i ∈ T.f.pair) : T.dz x < T.topZ x i := by
    rw [T.topZ_pair x hi]
    exact lt_mul_of_one_lt_left (T.dz_pos x) (by
      exact_mod_cast (show (1 : ℝ) < 10 * N by rw [N_real]; norm_num))
  obtain ⟨e, shear⟩ := ShearAPI.shear h T.f .turn (T.dz_pos x).le (T.topZ_pos x)
    (lt T.f.i_mem_pair) (lt T.f.j_mem_pair) (t := T.tipped x) (W := T.W x) he
  exact T.wave_lower x hD e shear a ha

variable [stage.PDDAPI] [LexSiteAPI] [EP.EulerAPI] [RaysAPI]
variable [VerticalPacketAPI] [LexRedAPI] [SlotAPI] [AC.BarePlace.EvalGap]

public theorem fillSource : SourceAPI where
  law h A _ _ x := h.provesLaw A x
  ice h A p good inert _ _ lo hi cross f :=
    finish h (pays h) A p good inert lo hi cross f

end OAI.NumberTheory.BSD.C06.Ice
