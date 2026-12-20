module
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.HJetAPI
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.MarkerAPI
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.AxisImage
public import OAI.NumberTheory.BSD.RADCOM.LitMult.API
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Rectangle
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.JetLaw
import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.HJetBase
import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.ActBasic
import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.WallDomain
import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.PacketMap
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Rectangle
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Total
import OAI.NumberTheory.BSD.RADCOM.C03.SpecArrow.Basic
import OAI.NumberTheory.BSD.RADCOM.EC.Width.Lin

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh

open HMat Sheet Arr Ob Cut LitMult Filter
open scoped Topology

namespace HJetProof

variable {s t : Finset ℕ} {i : ℕ} {a : Color} {A B : HMat ℕ}
variable {r : ℚ} {p : Nat.Primes} {h : ℝ}
variable [Arithmetic]

lemma axisAdm {E : Curve} {P : (a.curve E).Point KB}
    (hc : color i = a) (hp : IsOfFinAddOrder P) (hr : 0 ≤ r) :
    Adm (r • diagId {i}) (wall E a (QMat.unitRow i) P r) := by
  rw [← QMat.sq_unitRow]
  exact (QMat.HorizontalRay.unitRow (Finset.mem_singleton_self i) hc).adm hp hr

variable [MarkerAPI] [AxisImageAPI]
variable (W : Coh) [W.Coords] (E : Curve) {P : (a.curve E).Point KB}

lemma axisImage (ha : A.DP s) (hi : i ∈ s) (hc : color i = a)
    (hp : IsOfFinAddOrder P) (hr : 0 ≤ r) (lt : (r : ℝ) < A.diagonal i) :
    (W.act E (A - r • diagId {i}) A (wall E a (QMat.unitRow i) P r)).im =
      W.hjet E a A i P r := by
  obtain ⟨q,B,hq,hB,e,rfl⟩ := splitAxis ha hi
  rw [e] at lt
  have hrq : r < q := Rat.cast_lt.mp lt
  have ad := axisAdm hc hp hr
  have h := W.act_tensor (axis i (sub_pos.mpr hrq)).toPD (axis i hq).toPD hB.toPD hB.toPD
    (by simp) (by rwa [_root_.sub_smul, sub_sub_cancel]) (by rw [sub_self]; exact .one)
    (m := wall E a (QMat.unitRow i) P r) (n := 1)
  rw [mul_one] at h
  rw [hjet, e, Rat.cast_smul_eq_qsmul, add_sub_cancel_left,
    add_sub_right_comm, ← _root_.sub_smul, h, W.act_one E hB.toPD, im_mul, im_id,
    W.act_wall_singleton E hc hp hr hrq]

lemma axisImageAt [HWallsAPI] (gp : E.Good p) (hh : 0 ≤ h)
    (ha : A.DP s) (hi : i ∈ s) (hc : color i = a)
    (hp : P ∈ (a.curve E).dyadic) (hr : 0 ≤ r) (lt : (r : ℝ) < A.diagonal i) :
    (W.actAt E p h (A - r • diagId {i}) A (wall E a (QMat.unitRow i) P r)).im =
      W.hjetAt E a p h A i P r := by
  have e := W.spec_act_wall_im E gp hh (subStep ha hi lt).toPD
    (QMat.HorizontalRay.unitRow hi hc) hp hr
  rw [QMat.sq_unitRow, sub_add_cancel,
    axisImage W E ha hi hc ((a.curve E).dyadic_le_tors hp) hr lt] at e
  exact e.symm

variable [JetLaw]

lemma act_hjet (ha : A.DP s) (hb : B.DP s) (hab : A ≤ B) (hi : i ∈ s)
    (hc : color i = a) {m : LitMult E} (hm : Adm (B-A) m) (hp : IsOfFinAddOrder P) :
    ∀ b, (W.act E A B m).map (W.hjet E a A i P b) ≤ W.hjet E a B i P b := by
  apply (fan_hjet W E a ha hi).map_le_from_rat (by simp) ((fan_hjet W E a hb hi).anti P)
  intro r hr l
  have k := l.trans_le (diagonal_mono hab i)
  have e := (sub_sub_sub_cancel_right B A (r • diagId {i})).symm
  rw [← axisImage W E ha hi hc hp hr l, ← axisImage W E hb hi hc hp hr k,
    ← im_comp, W.act_central (subStep ha hi l).toPD ha.toPD (subStep hb hi k).toPD hb.toPD e
      (by rw [sub_sub_cancel]; exact axisAdm hc hp hr) (e ▸ hm)]
  exact im_comp_le_im ..

lemma mark_hjet [OAI.NumberTheory.BSD.RADCOM.Tower.BaseMultAPI] (T : OAI.NumberTheory.BSD.RADCOM.Tower) [T.Laws] [T.Levels] [T.Bridge]
    (ha : A.DP s) (hb : B.DP s) (hi : i ∈ s) (hc : color i = a)
    {x} (hx : x ∈ T.H (B-A)) {j} (hj : IsOfFinAddOrder j) (b) :
    (W.η.arr (W.mark T A B x)).map (W.hjet T.E a A i j b) ≤ W.hjet T.E a B i j b := by
  rw [W.eta_mark T ha.toPD hb.toPD hx]
  have ad := T.adm_baseMult (hb.allowed.sub ha.allowed) hx
  by_cases e : x = 0
  · subst x
    have := W.act_smul 0 ha.toPD hb.toPD ad
    rw [map_zero, _root_.zero_smul, Arr.zero_smul] at this
    rw [map_zero, this]
    simp
  exact act_hjet W _ ha hb (sub_nonneg.mp (T.nonneg hx e)) hi hc ad hj b

open CategoryTheory AG.Space in
lemma deck_hjet (ha : A.DP s) (hi : i ∈ s) (hc : color i = a)
    {t : pt KB ⟶ E.world} (ht : IsOfFinAddOrder t) (hp : IsOfFinAddOrder P)
    {Δ} (he : t ≫ E.row kbI a color (QMat.unitRow i) = (a.curve E).points KB Δ) :
    ∀ b, (W.η.arr (W.deck E A t)).map (W.hjet E a A i P b) = W.hjet E a A i (P-Δ) b := by
  apply (fan_hjet W E a ha hi).map_eq_from_rat (by simp)
    (W.η.iso_arrT (W.deck_iso E ha.toPD ht)).mono
  have hq : IsOfFinAddOrder (P-Δ) := by
    apply (a.curve E).tors.sub_mem hp
    change IsOfFinAddOrder Δ
    obtain ⟨n, hn, hz⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp ht
    refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n,hn,((a.curve E).points KB).injective ?_⟩
    have add := E.row_additive kbI a color (QMat.unitRow i)
    rw [map_nsmul, map_zero, ← he, ← add.nsmul_comp, hz, add.zero_comp]
  intro r hr lt
  have hb := (subStep ha hi lt).toPD
  have ad : Adm (A - (A - r • diagId {i})) (wall E a (QMat.unitRow i) P r) := by
    rw [sub_sub_cancel]
    exact axisAdm hc hp hr
  have e := deck_wall E (QMat.HorizontalRay.unitRow hi hc).integral hp hr ht he
  rw [QMat.sq_unitRow, ← sub_sub_cancel A (r • diagId {i})] at e
  rw [← axisImage W E ha hi hc hp hr lt, ← axisImage W E ha hi hc hq hr lt,
    ← im_comp, W.deck_act hb ha.toPD ad ht, W.act_congr hb ha.toPD (ad.deck ht) e]
  exact im_comp_le_im ..

variable [WallGeometry]
variable {v : QRow ℕ} {g : ℕ → (a.curve E).Point KB} {d : ℕ → ℝ}

lemma matched (ha : A.DP s) (hb : (A - r • v.sq).PD s)
    (m : MatchedWall E a s t v P r g d) :
    (W.act E (A - r • v.sq) A (wall E a v P r)).im ≤
      t.sup fun i => W.hjet E a A i (g i) (d i) := by
  classical
  choose! u nonneg lt le lim using fun i hi =>
    (fan_hjet W E a ha (m.sub hi)).tendsto_cut_of_rat (g i) (m.depths i hi)
  refine ge_of_tendsto' (Tendsto.finset_sup_nhds_apply lim) ?_
  intro n
  let b i := u i n
  have hlt : ∀ i ∈ t, (b i : ℝ) < A.diagonal i := fun i hi => lt i hi n
  have sum : ∑ i ∈ t, b i ≤ r := by
    apply (Rat.cast_le (K := ℝ)).mp
    rw [Rat.cast_sum]
    exact (Finset.sum_le_sum fun i hi => le i hi n).trans m.total
  have hp : IsOfFinAddOrder P := (a.curve E).dyadic_le_tors m.site
  have hg (i) (hi : i ∈ t) : IsOfFinAddOrder (g i) :=
    (a.curve E).dyadic_le_tors (m.sites i hi)
  have geo := WallGeometry.imgLE_matched E m.sub m.axes m.ray.integral m.ray.cols m.ray.ne
    hp hg m.matched m.nonneg (fun i hi => nonneg i hi n) sum ha.toPD hb (by
      simpa only [QMat.sq_unitRow] using (subSteps ha m.sub hlt).toPD)
  simp only [QMat.sq_unitRow] at geo
  apply (W.act_image_le ha.toPD hb
    (fun i => (subStep ha (m.sub i.property) (hlt _ i.property)).toPD)
    (m.ray.adm hp m.nonneg)
    (fun i => axisAdm (m.axes _ i.property) (hg _ i.property) (nonneg _ i.property n)) geo).trans
  apply Finset.sup_le
  rintro ⟨i,hi⟩ -
  rw [axisImage W E ha (m.sub hi) (m.axes _ hi) (hg _ hi) (nonneg _ hi n) (hlt _ hi)]
  exact Finset.le_sup (f := fun i => W.hjet E a A i (g i) (b i)) hi

lemma matchedAt (gp : E.Good p) (hh : 0 ≤ h) (ha : A.DP s) (hb : (A - r • v.sq).PD s)
    (m : MatchedWall E a s t v P r g d) :
    (W.actAt E p h (A - r • v.sq) A (wall E a v P r)).im ≤
      t.sup fun i => W.hjetAt E a p h A i (g i) (d i) := by
  rw [← spec_hjet_rect W E a gp hh ha m.sub g d m.sites]
  have sp := W.spec_act p hh hb ha.toPD (m := wall E a v P r) (by
    rw [sub_sub_cancel]
    exact m.ray.adm ((a.curve E).dyadic_le_tors m.site) m.nonneg)
  have h' := sp.map_spec (W.extended _) le_rfl (Finset.sup_le fun i hi =>
    hjet_le W E a ha (m.sub hi) ..) (by rw [map_full (by simp)]; exact matched W E ha hb m)
  rwa [(W.place p).spec_full hh sp.left, map_full (by simp)] at h'

end HJetProof

open HJetProof

public theorem hJetAPI [Arithmetic] [WallGeometry] [OAI.NumberTheory.BSD.RADCOM.Tower.BaseMultAPI]
    [MarkerAPI] [AxisImageAPI] [HWallsAPI] [JetLaw] : HJetAPI where
  reg_hjet W _ E := fun ha hi _ => HJetProof.reg_hjet W E _ ha hi
  hjet_le W _ E := fun ha hi _ => HJetProof.hjet_le W E _ ha hi
  horiz_factor W _ E := fun ha hi => HJetProof.horiz_factor W E ha hi
  hjet_axis W _ E := fun _ _ => HJetProof.hjet_axis W E _ _ _
  hjet_add_left W _ E := fun ha hb d hi _ => HJetProof.hjet_add_left W E _ ha hb d hi
  hjet_add_right W _ E := fun ha hb d hi _ => HJetProof.hjet_add_right W E _ ha hb d hi
  fam_hjet W _ E := fun ha ht _ => HJetProof.fam_hjet W E _ ha ht
  fam_hdy W _ E := fun ha ht _ => HJetProof.fam_hdy W E _ ha ht
  fam_hdyAt W _ E := fun gp hh ha ht _ => HJetProof.fam_hdyAt W E _ gp hh ha ht
  spec_hjet_rect W _ E := fun gp hh ha ht _ => HJetProof.spec_hjet_rect W E _ gp hh ha ht
  cut_hjet := fun F => fun E => fun ha hi _ => HJetProof.cut_hjet E _ F ha hi
  act_axis_im W _ E := fun ha hi => axisImage W E ha hi
  actAt_axis_im W _ E := fun gp hh ha hi => axisImageAt W E gp hh ha hi
  act_wall_matched W _ E := fun ha hb => matched W E ha hb
  actAt_wall_matched W _ E := fun gp hh ha hb => matchedAt W E gp hh ha hb
  act_hjet W _ E := fun ha hb le hi hc hm => HJetProof.act_hjet W E ha hb le hi hc hm
  actAt_hjet W _ E := fun p => fun hh ha hb le hi hc hm hp b =>
    (W.spec_act p hh ha.toPD hb.toPD hm).map_spec (W.extended _)
      (HJetProof.hjet_le W E _ ha hi ..) (HJetProof.hjet_le W E _ hb hi ..)
      (HJetProof.act_hjet W E ha hb le hi hc hm hp b)
  mark_hjet W _ T := fun ha hb hi hc hx => HJetProof.mark_hjet W T ha hb hi hc hx
  deck_hjet W _ E := fun ha hi hc ht hp he => HJetProof.deck_hjet W E ha hi hc ht hp he

end OAI.NumberTheory.BSD.RADCOM.Coh
