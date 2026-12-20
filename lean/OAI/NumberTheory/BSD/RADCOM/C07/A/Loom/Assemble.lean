module
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Loom.Theory
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Loom.Jet
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Pricing
import OAI.NumberTheory.BSD.RADCOM.C07.A.Loom.View
import OAI.NumberTheory.BSD.RADCOM.C07.A.Loom.DB
import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Fundamentals
import OAI.NumberTheory.BSD.RADCOM.Pencil.Diag.Basic
import OAI.NumberTheory.BSD.RADCOM.Pencil.Diag.Erase
import OAI.NumberTheory.BSD.RADCOM.HMat.SpanBasic

/-!
# Loom service

Use single-thread theory on tag-zero jets. All mixed frames required
are obtained by signed retagging and external tensoring.
-/

namespace OAI.NumberTheory.BSD.RADCOM.Cones
open Single Sheet Coh
namespace Assemble

section Vertical
variable {W : Coh} [W.Coords] {Ps : GoodSet} [W.RRegular Ps]
  {E : Curve} {q : PacketRF W Ps E} {Y : Finset ℕ} {A : HMat ℕ} {c K : ℝ}
  (full : q.Full Y c K) (ha : A.DP Y)

include ha

lemma valid : (WallDom.rat Y).Valid A := by
  refine ⟨ha.on, ?_⟩
  intro i j
  change A i j ∈ qRat
  by_cases h : i = j
  · subst j
    obtain ⟨t,ht⟩ := ha.rat i
    rw [← HMat.coe_diagonal, ← ht]
    exact mem_qRat.mpr ⟨t, by norm_cast⟩
  · rw [ha.diag h]
    exact zero_mem _

include full

lemma threaded {i} (hi : i ∈ Y) :
    (q.rf A).Threaded Ps (A.diagonal i) (q.axes A i) := by
  have h := (full.axes (valid ha) ha.pd ha.diag).packet hi
  refine ⟨(W.isRF (q.X A)).toPeriodRF,?_,h.map_res⟩
  intro s
  cases s with
  | gen => exact h.fan
  | loc p d hp hd => exact h.spec_fan hp hd

local notation "G" => (CombStage.gen : CombStage W Ps)

lemma diag [PacketRF.Pricing] {i} (hi : i ∈ Y)
    {t : ℝ} (rt : RatReal t) (ht : 0 < t) (B : Box) (w : ℝ) :
    (((q.rf A).warp (q.axes A i) B w).frame (jetWeft G E 0 t)).Diag B (G).q (A.diagonal i) t := by
  rw [← ha.pd.span_unitRow (fun _ hij => ha.diag hij) hi]
  have d := full.diagBound (valid ha) ha.pd (.axis hi) ht rt B w
  unfold Table.PacketDB Table.dbAmbient Table.dbRect Ob.cross at d
  simp_rw [← W.η.ob_mulT, Cut.sup_mul_cut] at d
  exact d

end Vertical

section Horizontal
variable {W : Coh} [W.Coords] {Ps : GoodSet}
  (E : Curve) (h : Color) (good : ∀ p ∈ Ps, E.Good p)

include good

-- As in EC.Coord.FrameProof.good_color.
lemma curve_good : ∀ p ∈ Ps, (h.curve E).Good p := by
  intro p hp
  cases h
  · exact good p hp
  · refine ⟨(good p hp).1,?_⟩
    change ¬ (p.val : ℤ) ∣ -4
    rw [dvd_neg]
    exact_mod_cast Nat.not_dvd_of_pos_of_lt (by decide : 0 < 4) (good p hp).1

variable [HorizontalAPI] [HJetAPI] [JetShortenAPI]

lemma jet_shuttle [JetAxesThm] [W.TorComplete] (s : CombStage W Ps) :
    Shuttle (jetWeft s E 0) where
  good _ := jetWeft_zero_good E good s
  rank _ _ hc := (W.r_unary ..).trans (max_eq_left hc.le)
  shorten _ _ := jetWeft_shorten E good s 0
  axes _ _ := JetAxesThm.axes s E good

variable [W.RRegular Ps] (q : PacketRF W Ps (h.curve E)) (A : HMat ℕ) {C : HMat ℕ}
  {Z : Finset ℕ}

lemma weft (hc : C.DP Z) (s : CombStage W Ps) {j} (hj : j ∈ Z) {tag} (ht : SignedTag tag) :
    (q.loom E h A C).weft s j tag =
      (taggedJet s (h.curve E) j (C.diagonal j) tag).right
        (W.horiz E (C - C.diagonal j • HMat.diagId {j})) := by
  have decomp := W.horiz_factor E hc hj
  have bun := (W.neutral_horiz E (hc.erase hj).toPD).bundle
  simp only [Loom.weft,PacketRF.loom,Weft.right,taggedJet,jetWeft]
  rw [decomp]
  congr 1
  funext g x
  have gg := taggedJet_good (h.curve E) (curve_good E h good)
    (CombStage.gen (W := W)) (hc.rat j) (hc.pos hj) j ht
  have host : W.Host (W.unary j (C.diagonal j)) (W.jet (h.curve E) j (C.diagonal j) (tag g) x) :=
    ⟨gg.bundle,(gg.fan.mem g x).2⟩
  exact s.sp_right host bun

end Horizontal

end Assemble

open Assemble

public theorem loomTheory [PacketRF.Pricing] [HorizontalAPI] [HJetAPI] [JetShortenAPI]
    [JetAxesThm] [ThreadTheory.{0}] : LoomTheory := by
  constructor
  intro W _ _ Ps _ E h q Y Z A C m c K full good axes ha hc vp signed
  have st : (q.loom E h A C).Strung Ps (.diag Y Z A C) :=
    { rf := (W.isRF (q.X A)).toPeriodRF
      thread := fun _ hi => threaded full ha hi
      vertical := full.fam (valid ha) ha.pd ha.diag
      bundle := (W.neutral_horiz E hc.toPD).bundle
      horizontal := fun s => stage_hdy s E good hc axes }
  apply st.law vp (fun i hi => (signed i hi).bijective)
  intro s B w i hi
  have gv := curve_good E h good
  have sh := jet_shuttle (h.curve E) gv s
  have thread := threaded full ha (vp.left hi)
  let v := (q.rf A).warp (q.axes A i) B w
  have hv : v.Good Ps (A.diagonal i) := thread.good B w
  have weave : Weaves v (jetWeft s (h.curve E) 0) (A.diagonal i) := by
    refine ⟨hv, sh, ?_⟩
    intro t rt ht
    exact thread.db s (jetWeft_zero_good (h.curve E) gv .gen rt ht) (sh.good rt ht)
      B w (fun _ => diag full ha (vp.left hi) rt ht _ _)
  have hj := vp.right i hi
  have t := signed i hi
  have pos := hc.pos hj
  have rat := hc.rat (m.j i)
  have core := ThreadTheory.law weave rat pos
  have tagGood := taggedJet_good (h.curve E) gv s rat pos (m.j i) t
  obtain ⟨_,iso⟩ := jetWeft_iso (h.curve E) gv s rat pos (m.j i) t
  have tagLaw := hv.law_iso (sh.good rat pos) iso tagGood.bundle core
  dsimp only
  rw [weft E h good q A hc s hj t]
  exact hv.law_right tagGood (W.neutral_horiz E (hc.erase hj).toPD).bundle tagLaw

end OAI.NumberTheory.BSD.RADCOM.Cones
