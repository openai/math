module

public import OAI.NumberTheory.BSD.C06.Ice.BarForce
public import OAI.NumberTheory.BSD.C06.Ice.Icicle
public import OAI.NumberTheory.BSD.C06.Ice.Pick
public import OAI.NumberTheory.BSD.C06.Pair.Config
public import OAI.NumberTheory.BSD.C07.Pair.Plus.VerticalPacket
public import OAI.NumberTheory.BSD.C06.Ice.PointPush
public import OAI.NumberTheory.BSD.C06.Lex.WidthGrid

import OAI.NumberTheory.BSD.C04.Herm.Order
import OAI.NumberTheory.BSD.C06.Poly.Nonneg
import OAI.NumberTheory.BSD.C13.CashRat

/-!
Vertical model at the top diagonal. Diagonal display of the
second-axis packet, also at points, and Euler extrapolation
computing a lower bound on its push.
-/

set_option maxSynthPendingDepth 2

noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR OrderDual
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen ComplexOrder OAI.NumberTheory.BSD.CashRat
open OAI.NumberTheory.RankCircuits.EC (Geo)
namespace OAI.NumberTheory.BSD.C06.Ice.Test
open Pair C07 AG

public section
variable [RFClosed] {S : ArithSys} {E : Geo}
variable {ι : Type} [Fintype ι]
variable (T : Test ι) (D : Source S E .M ι)

abbrev vSlot (B w) := D.marks.slot B w T.S.y.view

abbrev vPkt (B w) (g : Dyad) : (T.vSlot D B w).gen.Cut :=
  D.marks.packet B w T.S.y.view T.f.j g T.dy

abbrev crown := T.S.y.view.wt T.topY

@[expose] def spire : Icicle S (RayKey E (T.crown - T.V)) where
  base := ((D.marks.vertical T.S.y.view).eval T.V).rf
  source := D.pkt.R (.diag T.topY)
  f i := (D.marks.vertMap T.S.y.view T.topY).rf.comp
    ((D.marks.vertical T.S.y.view).act T.V T.crown i.val).rf
  data B w b := D.pkt.Y (.diag T.topY) B w (.axis (T.f.pick b))
  d := T.dy

omit [RFClosed] in
private lemma span_diag {a : ι → ℚ} (ha : ∀ i, 0 < a i) (i) :
    (Herm.diag a).span ((Col.axis i).vec ℚ) = a i := by
  classical
  rw [Herm.span, Herm.inv_diag (fun i => (ha i).ne'), Col.vec_axis,
    Herm.quad_single, Herm.diag_diag, inv_inv]

variable {D} (hD : D.Valid)
include hD

lemma spire_valid : (T.spire D).Valid N where
  base := ((D.marks.vertical T.S.y.view).eval T.V).rfPre
  source := D.pkt.pre _
  law := by
    have hf : PktMode.full.Frame (.diag T.topY) (fun b => .axis (T.f.pick b)) :=
      .axes _ (Herm.isDiag_diag _) (Herm.pd_diag_iff.mpr T.topY_pos)
        ⟨_, T.f.pick_injective⟩
    have spans : (fun _ : Bool => (N : ℝ) * (T.spire D).d) =
        fun b => ((Herm.diag T.topY).span ((Col.axis (T.f.pick b)).vec ℚ) : ℝ) := by
      funext b
      rw [span_diag T.topY_pos, T.topY_pair (T.f.pick_mem b), Rat.cast_mul, Rat.cast_natCast]
      rfl
    rw [spans]
    exact hD.base.packets hf

variable [VerticalPacketAPI] (x : T.Trial) (w : ℝ) (g : Dyad)

private lemma showPkt {a : ι → ℚ} (ha : ∀ i, 0 < a i) (hj : T.dy ≤ a T.f.j) :
    D.marks.SlotDisplay x.B w T.S.y.view a
      (T.vPkt D x.B w g) (D.pkt.Y (.diag a) x.B w (.axis T.f.j) g T.dy) :=
  (VerticalPacketAPI.packetLaw hD.full.valid hD.base T.S.y.view_valid _ _).single
    (T.S.y.view_fit ha) _ _ (by exact_mod_cast hj)

private lemma showY {u v} (hu : 0 < u) (hv : 1 < v) :
    D.marks.SlotDisplay x.B w T.S.y.view (T.Y u v)
      (T.vPkt D x.B w g) (D.pkt.Y (.diag (T.Y u v)) x.B w (.axis T.f.j) g T.dy) := by
  refine T.showPkt hD x w g (T.Y_pos hu (zero_lt_one.trans hv)) ?_
  rw [Y, Focus.edit_j]
  exact le_mul_of_one_le_left T.dy_pos.le hv.le

variable [LexRedAPI] [EP.EulerAPI]
variable {P : S.A.Point} (hp : P.Good (S.goodEnv auxCurve).place)
include hp

private lemma bar_euler :
    T.yUnit x * ((N : ℝ) / 8) ≤
      ((T.vSlot D x.B w).specCut P (T.vPkt D x.B w g)).dualEuler T.V := by
  apply T.barForce
  · rw [← T.S.y.view_wt]
    have h := T.showY hD x w g (u := 17) (v := 14) (by norm_num) (by norm_num)
    have nn := LexMod.Cut.dualEuler_nonneg ((T.vSlot D x.B w).good_red P h.ambient) (h.redGood hp)
    exact fun _ le => nn.le le_rfl le
  · intro u v hu hv
    have hu' := zero_lt_one.trans hu
    have hv' := zero_lt_one.trans hv
    have ha := T.Y_pos hu' hv'
    have pd : PktMode.full.PD (.diag (T.Y u v)) := ⟨trivial, Herm.pd_diag_iff.mpr ha⟩
    have hj : PktMode.full.Column (.axis T.f.j) := Col.allowed_axis _
    have yt : T.Y u v T.f.j = v * T.dy := T.f.edit_j ..
    rw [← T.S.y.view_wt, (T.showY hD x w g hu' hv).spec_dualEuler hp,
      hD.base.len_Y hj, hD.base.rank, one_mul, pd.delta, Herm.det_diag, Rat.cast_prod,
      mul_comm _ x.B.m, T.Y_volume, span_diag ha, yt]
    rw [max_eq_left (by exact_mod_cast T.dy_pos.le), Rat.cast_mul, min_eq_right]
    · cash [T.dy_pos]
    · cash [T.dy_pos]

variable [stage.GradeAPI] [stage.PDDAPI] [LexSiteAPI] [LexLength]

/-- The second-axis packet push has large length at every good Point. -/
lemma bar_lower :
    T.yUnit x * ((N : ℝ) / 8) ≤ len ((T.spire D).bar P x.B w g) := by
  have h := T.showPkt hD x w g T.smallY_pos T.fits_smallY.le
  have m := T.V_margin
  rw [← T.S.y.view_wt] at m
  have hv : (T.vSlot D x.B w).Good T.V :=
    LexMod.Good.of_pd h.ambient T.V_good m
  have hg := LexMod.Good.of_pd (h.redGood hp) T.V_good m
  have le : T.V ≤ T.crown := by rw [crown, Row.view_wt]; exact T.V_le_top
  have n : (1 : ℝ) < N := by rw [N_real]; norm_num
  have k := T.showPkt hD x w g T.topY_pos (by
    rw [T.topY_pair T.f.j_mem_pair]
    exact le_mul_of_one_le_left T.dy_pos.le (by exact_mod_cast n.le))
  refine (T.bar_euler hD x w g hp).trans (le_of_eq ?_)
  rw [LexMod.Cut.dualEuler_eval ((T.vSlot D x.B w).good_red P hv) hg]
  exact (k.len_push hp hv le ((T.spire D).burst P x.B w) (fun _ => rfl)).symm

end
end OAI.NumberTheory.BSD.C06.Ice.Test
