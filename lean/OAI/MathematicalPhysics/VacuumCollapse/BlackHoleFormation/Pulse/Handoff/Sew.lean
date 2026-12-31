module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Handoff.Blend
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.PhysicalZoom
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.API

/-!
# Gluing the metric

We combine four patches (compact, past, strip, future) on the cylinder.
First we verify the *exact* compatibility, obtaining local identities
for the glued metric. We obtain smooth AP presentations (`sew_presented`,
using one coarse seam bound), the desired match with incoming data,
and information at past null infinity. We also prepare the estimates
by expressing each piece at scale.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Handoff

set_option autoImplicit false
noncomputable section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Kerr
open AP hiding Pt
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
sb_fix_matrix

open Spatial Chart

section

def earlyPiece (a : V 3) (c : Chest) : Tensor :=
  Coord.pullback (radial a) (cg 1 c.u)

def piece (s : Chart) (A : ℝ) (a : V 3) (W : Wings) : Tensor :=
  repull (s.toAP A 1 a) (cg 1 (W.raw s.wing))

def stripPiece (A : ℝ) (a : V 3) (W : Wings) : Tensor :=
  repull (bridgeMap A a W) (cg 1 (W.raw .past))

/-- Metric on `zone`. Priority on overlaps does not matter, thanks to
compatibility. The piece `B` expresses the past piece in the radial chart. -/
def sew (A : ℝ) (a : V 3) (c : Chest) (W : Wings) : Tensor := fun z =>
  if χ A z < 1.01 then
    if advanced z < 5.5 * A then earlyPiece a c z
    else piece .P A a W z
  else if χ A z < 1.03 then stripPiece A a W z
  else piece .F A a W z

/-- Past AP state in the advanced chart. -/
def tail (A : ℝ) (W : Wings) : Raw :=
  W.raw .past ∘ AP.Pt.shift (-(4 * A))

/-! ## Compatibility -/

variable {A : ℝ} {z : V 4}

private lemma repull_congr {Y Y' : V 4 → V 4} (g : Tensor) (he : Y =ᶠ[𝓝 z] Y') :
    repull Y g z = repull Y' g z := by
  rw [repull, repull, he.eq_of_nhds, (Coord.pullback_congr he g).eq_of_nhds]

private lemma repull_pg (Y : V 4 → V 4) (s : Raw) (z : V 4) :
    repull Y (cg 1 s) z = x z ^ 2 • Coord.pullback Y (pg 1 s) z := by
  rw [repull, Coord.pullback, Coord.pullback, pg, smul_pull, smul_smul,
    div_eq_mul_inv, mul_pow]

private lemma pb_shift (W : Wings) {Y X : V 4 → V 4}
    (he : ∀ y, Y y = X y + tx (-(4 * A)) 0) :
    Coord.pullback Y (cg 1 (W.raw .past)) z = Coord.pullback X (cg 1 (tail A W)) z := by
  apply bil_ext
  intro v w
  simp only [Coord.bil_pullback, jacmat_mulVec]
  rw [he z, cg_add_time, funext he, fderiv_add_const]
  rfl

private lemma piece_P (a : V 3) (W : Wings) (hz : x z ∈ Ioo 0 2) :
    piece P A a W z = Coord.pullback (radial a) (cg 1 (tail A W)) z :=
  (repull_pb _ hz.1.ne' (P.x_toAP _ _ _ hz.2)).trans (pb_shift W (P_trans A a))

private lemma piece_B (a : V 3) (W : Wings) (hz : x z ∈ Ioo 0 2) :
    piece B A a W z = cg 1 (tail A W) z := by
  refine (repull_pb _ hz.1.ne' (B.x_toAP _ _ _ hz.2)).trans ?_
  exact (pb_shift W (X := id) (B_trans A a)).trans (congrFun (Coord.pullback_id _) z)

variable (h : GoodSize A) {c : Chest} {W : Wings}
include h

private lemma reach (w : Wing) {y : AP.Pt} (ht : w.start A ≤ y.v)
    (hx : y.v * y.w ∈ w.range) (hu : y.u ≠ 0) :
    w.domain A (fromAP y) ∧ (fromAP y).ap = y := by
  have hv := (Wing.start_pos h.pos w).trans_le ht
  exact ⟨⟨ht.trans_eq (Real.exp_log hv).symm, hx, hu⟩, ap_fromAP hv⟩

private lemma reach_tail {y : AP.Pt} (ht : A < y.v - 4 * A) (hw : 0 ≤ y.w)
    (hm : (y.v - 4 * A) * y.w < 7 / 5) (hu : y.u ≠ 0) :
    let y' := y.shift (-(4 * A))
    Wing.past.domain A (fromAP y') ∧ (fromAP y').ap = y' := by
  rw [sub_eq_add_neg] at ht hm
  exact reach h .past ht.le ⟨mul_nonneg (h.pos.trans ht).le hw, hm.le⟩ hu

private lemma collar (hf : W.Fits A c) {y : AP.Pt}
    (ht : y.v - 4 * A ∈ Ioo A (2 * A)) (hw : 0 ≤ y.w)
    (hm : (y.v - 4 * A) * y.w < 7 / 5) (hu : y.u ≠ 0) :
    c.u y = tail A W y := by
  let u := fromAP (y.shift (-(4 * A)))
  obtain ⟨hd, he : u.ap = _⟩ := reach_tail h ht.1 hw hm hu
  have hb : Wing.past.band A u := by
    refine ⟨hd, show u.ap.v ≤ 2 * A from ?_⟩
    rw [he, AP.Pt.shift_v, ← sub_eq_add_neg]
    exact ht.2.le
  have hy : toChest A u.ap = y := by
    rw [he]
    exact Prod.ext (Prod.ext (neg_add_cancel_right ..) rfl) rfl
  rw [tail, Function.comp_apply, ← he, hf.collar u hb, hy]

variable [PhysicalAPI] (a : V 3)

private lemma early_P (hf : W.Fits A c) (hz : z ∈ zone 0.02)
    (hp : A < p A z) (he : advanced z < 5.5 * A) :
    earlyPiece a c z = piece P A a W z := by
  have hd := zone_depth hz
  have hx := x_radial a hd.2
  have hc : c.u (liftPt (radial a z)) = tail A W (liftPt (radial a z)) := by
    refine collar h hf ⟨hp, h.compact_p he⟩ (hd.1.le.trans_eq hx.symm) ?_
      (liftPt_ne (hx.trans_lt hd.2))
    change p A z * x (radial a z) < _
    rw [hx]
    exact (h.compact_χ hz he).trans (by norm_num)
  rw [earlyPiece, piece_P _ _ hd, Coord.pullback, Coord.pullback, cg, cg]
  rw [hc]

private lemma strip_P (hw : W.Ok A) (hz : Strip A z) (hc : χ A z < 1.01) :
    stripPiece A a W z = piece P A a W z := by
  apply repull_congr
  filter_upwards [hz.eventually,
    continuousAt_χ A (zone_depth hz.1).1 (Iio_mem_nhds hc)] with _ h1 h2
  exact bridge_low h hw h1 h2

open Spatial.Seam

omit h [PhysicalAPI] in
private lemma through_bil {φ : Spatial.Pt → Spatial.Pt} (s : Raw)
    {l : V 4 → Spatial.Pt} (hl : ContDiffAt ℝ ∞ l z)
    (hφ : ContDiffAt ℝ ∞ (project ∘ φ) (l z))
    {Y : V 4 → V 4} (he : Y =ᶠ[𝓝 z] (project ∘ φ) ∘ l)
    (v w : V 4) :
    bil (Coord.pullback Y (pg 1 s) z) v w =
      fundamental s φ (l z) (fderiv ℝ l z v) (fderiv ℝ l z w) := by
  rw [(Coord.pullback_congr he _).eq_of_nhds, Coord.bil_pullback,
    jacmat_mulVec, jacmat_mulVec, fderiv_comp z
      (hφ.differentiableAt (by simp)) (hl.differentiableAt (by simp))]
  rfl

/-- Key compatibility: on the high side of the strip the maps
lift through the physical isometry in the cylindrical variables. -/
private lemma strip_F (hw : W.Ok A) (hz : Strip A z) (hc : 1.02 < χ A z) :
    stripPiece A a W z = piece F A a W z := by
  obtain ⟨l, hl, ho⟩ := strip_lift (a := a) h hz
  have hu := ho.self_of_nhds
  have hs := hw.seam _ (strip_band h hz hu)
  have ef : F.toAP A 1 a =ᶠ[𝓝 z] (project ∘ id) ∘ l :=
    ho.mono fun _ ho => ho.proj.symm
  have ep : bridgeMap A a W =ᶠ[𝓝 z] (project ∘ W.seam) ∘ l := by
    filter_upwards [hz.eventually, ho,
      continuousAt_χ A (zone_depth hz.1).1 (Ioi_mem_nhds hc)] with _ hz ho hc
    exact bridge_high h hw hz ho hc
  rw [stripPiece, piece, repull_pg, repull_pg]
  apply congrArg
  apply bil_ext
  intro v w
  exact (through_bil _ hl ((cd_project hs.ne).comp _ hs.smooth) ep v w).trans
    ((congrFun (congrFun hs.metric.symm _) _).trans
      (through_bil _ hl (cd_project hu.ne) ef v w).symm)

/-! ## Reading on each patch -/

omit [PhysicalAPI] in
lemma sew_early (hz : z ∈ zone 0.02) (hp : advanced z < 5.5 * A) :
    sew A a c W =ᶠ[𝓝 z] earlyPiece a c := by
  filter_upwards [zone_mem_nhds hz, adv_cont (zone_depth hz).1 (Iio_mem_nhds hp)]
    with y hz (hp : advanced y < _)
  rw [sew, ite_eq_left ((h.compact_χ hz hp).trans (by norm_num)), ite_eq_left hp]

variable (hf : W.Fits A c)
include hf

lemma sew_P (hz : z ∈ zone 0.02) (hp : A < p A z) (hc : χ A z < 1.01) :
    sew A a c W =ᶠ[𝓝 z] piece P A a W := by
  filter_upwards [zone_mem_nhds hz,
    continuousAt_p A (zone_depth hz).1 (Ioi_mem_nhds hp),
    continuousAt_χ A (zone_depth hz).1 (Iio_mem_nhds hc)] with y hz hp (hc : χ A y < _)
  rw [sew, ite_eq_left hc]
  split
  · exact early_P h a hf hz hp ‹_›
  · rfl

lemma sew_strip (hz : Strip A z) :
    sew A a c W =ᶠ[𝓝 z] stripPiece A a W := by
  filter_upwards [hz.eventually] with y hz
  by_cases hc : χ A y < 1.01
  · have hp : A < p A y :=
      lt_trans (lt_mul_of_one_lt_left h.pos (by norm_num)) (h.lt_strip_p hz.1 hz.2.1)
    rw [strip_P h a hf.toOk hz hc]
    exact (sew_P h a hf hz.1 hp hc).self_of_nhds
  · rw [sew, ite_eq_right hc, ite_eq_left hz.2.2]

lemma sew_F (hz : z ∈ zone 0.02) (hc : 1.02 < χ A z) :
    sew A a c W =ᶠ[𝓝 z] piece F A a W := by
  filter_upwards [zone_mem_nhds hz, continuousAt_χ A (zone_depth hz).1 (Ioi_mem_nhds hc)]
    with y hz (hc : 1.02 < χ A y)
  rw [sew, ite_eq_right (show 1.01 ≤ χ A y from le_of_lt (lt_trans (by norm_num) hc)).not_gt]
  split
  · exact strip_F h a hf.toOk ⟨hz, lt_trans (by norm_num) hc, ‹_›⟩ hc
  · rfl

end

/-! ## Presentations -/

section

variable {A : ℝ} (h : GoodSize A) {z : V 4}

lemma intervals (hz : z ∈ zone 0.02) :
    χ A z < 1.01 ∨ Strip A z ∨ 1.02 < χ A z := by
  rcases lt_or_ge (χ A z) 1.01 with hc | hc
  · exact .inl hc
  right
  rcases lt_or_ge (χ A z) 1.03 with h' | h'
  · exact .inl ⟨hz, lt_of_lt_of_le (by norm_num) hc, h'⟩
  · exact .inr (lt_of_lt_of_le (by norm_num) h')

include h

lemma patch_cover (hz : z ∈ zone 0.02) :
    advanced z < 5.5 * A ∨ (A < p A z ∧ χ A z < 1.01) ∨ Strip A z ∨ 1.02 < χ A z := by
  rcases h.compact_or_late z with hp | hp
  · exact .inl hp
  exact .inr ((intervals hz).imp_left (fun hc => ⟨hp, hc⟩))

lemma Inside.range_mem {w : Wing} (hz : Inside w A z) : w.range ∈ 𝓝 (z 0 * x z) := by
  have hp := mul_pos ((Wing.start_pos h.pos w).trans hz.time) hz.depth.1
  cases w
  · exact Icc_mem_nhds hp hz.top
  · exact Ioc_mem_nhds hp hz.top

variable (a : V 3)

private lemma past_lb {v : ℝ} (hv : 5.2 * A < v) : A < v - 4 * A := by
  linarith only [hv, h.pos]

lemma B_inside (hz : z ∈ pastZone A 0.02) :
    Inside .past A (B.toAP A 1 a z) := by
  have hd := past_depth h hz
  have ht := B_time A a z
  constructor
  · rwa [x_toAP _ _ _ _ hd.2]
  · exact (past_lb h hz.1).trans_eq ht.symm
  · rw [ht, x_toAP _ _ _ _ hd.2]
    exact hz.2.2.1.trans (by norm_num [Wing.high])

variable {c : Chest} {W : Wings}

variable (hf : W.Fits A c)
include hf

lemma wing_valid {w : Wing} (hz : Inside w A z) :
    Valid ∞ (W.raw w) z := by
  refine ⟨hz.depth, hf.equiv _, ?_⟩
  filter_upwards [continuous_fst.continuousAt (le_mem_nhds hz.time),
    (continuous_fst.mul continuous_snd).continuousAt (hz.range_mem h)] with y hy hx u hu
  obtain ⟨ht, he⟩ := reach h w (y := (y, u)) hy hx hu
  rw [← he]
  exact ⟨((hf.works w).cd _ ht).self_of_nhds, (hf.works w).full _ ht⟩

variable [PhysicalAPI]

lemma sew_presented (hc : c.Late ∞ (7 * A)) (hz : z ∈ zone 0.02)
    (hs : Steady A a W) :
    Presented (sew A a c W) z := by
  have hd := zone_depth hz
  rcases patch_cover h hz with hp | ⟨hp, hχ⟩ | hst | hχ
  · refine ⟨_, _, contDiffAt_radial a hd, early_valid h a hc hz hp,
      (sew_early h a hz hp).trans ?_⟩
    filter_upwards [zone_mem_nhds hz] with _ hz
    exact (repull_pb _ (zone_depth hz).1.ne' (x_radial a (zone_depth hz).2)).symm
  · exact ⟨_, _, P.cd_toAP_one _ a hd nofun,
      wing_valid h hf (P_inside a hz hp (hχ.trans (by norm_num))), sew_P h a hf hz hp hχ⟩
  · obtain ⟨cd, hi⟩ := bridge_safe h hf.toOk hs hst
    exact ⟨_, _, cd, wing_valid h hf hi, sew_strip h a hf hst⟩
  · have hχ' : 1.005 < χ A z := lt_trans (by norm_num) hχ
    exact ⟨_, _, F.cd_toAP_one _ a hd (fun _ => h.small_future hz hχ'),
      wing_valid h hf (h.F_inside a hz hχ'), sew_F h a hf hz hχ⟩

/-! ## Past null infinity -/

omit h hf [PhysicalAPI] in
private lemma advanced_radInv (hz : x z < 2) : advanced (radInv a z) = z 0 := by
  rw [advanced, x_radInv _ hz, radInv_time, sub_add_cancel]

omit h hf [PhysicalAPI] in
private lemma back_eq {g g' : Tensor} (hd : x z ∈ Ioo 0 2)
    (he : g (radInv a z) = Coord.pullback (radial a) g' (radInv a z)) :
    back a g z = g' z := by
  refine Eq.trans ?_ (back_radial a _ hd)
  rw [back, back, Coord.pullback, he]
  rfl

lemma sew_tail (hz : z ∈ pastZone A 0.02) :
    back a (sew A a c W) z = cg 1 (tail A W) z := by
  have hd := past_depth h hz
  have hz' := h.zone_of_past a hz
  have hp : A < p A (radInv a z) := by
    rw [p, advanced_radInv _ hd.2]
    exact past_lb h hz.1
  have hχ : χ A (radInv a z) < 1.01 := by
    rw [χ, p, advanced_radInv _ hd.2, x_radInv _ hd.2]
    exact hz.2.2.1.trans (by norm_num)
  exact back_eq a hd
    ((sew_P h a hf hz' hp hχ).self_of_nhds.trans (piece_P _ _ (zone_depth hz')))

lemma sew_B (hz : z ∈ pastZone A 0.02) :
    back a (sew A a c W) =ᶠ[𝓝 z] piece B A a W := by
  filter_upwards [past_mem_nhds hz] with _ hz
  rw [sew_tail h a hf hz, piece_B _ _ (past_depth h hz)]

lemma sew_affine (hz : z ∈ pastZone A 0.02) (U : V 4) :
    bil (back a (sew A a c W) z) (depthVec z) U = -U 0 := by
  have hd := (past_depth h hz).2
  rw [sew_tail h a hf hz]
  have he := bil_gmat_depthVec 1 (tail A W (liftPt z)) (liftPt_ne hd) hd U
  rw [event_liftPt hd, one_mul] at he
  exact he

lemma sew_matches : Matches A 0.02 a (sew A a c W) c := by
  constructor
  · intro z ht hx hc
    have hd : x z ∈ Ioo 0 2 := depth_std hx
    have he := advanced_radInv a hd.2
    have hz : radInv a z ∈ zone 0.02 :=
      ⟨hc, (x_radInv a hd.2).symm ▸ hx, ht.1.trans_eq he.symm⟩
    exact back_eq a hd (sew_early h a hz (he.trans_lt ht.2)).self_of_nhds
  · refine ⟨tail A W, ?_, ?_, ?_⟩
    · intro y hy
      exact hf.equiv .past (y.shift _) hy
    · intro v u hv hu
      have he := hf.encodes (v + -(4 * A)) u
        (by rw [← sub_eq_add_neg]; exact (past_lb h hv).le) hu
      rw [neg_add_cancel_right] at he
      exact he
    · intro z ht hx
      filter_upwards [past_nhds ht hx] with y hy
      refine ⟨?_, fun hw => sew_tail h a hf (hy.2.2 hw)⟩
      intro hw u hu
      let v : AP.Pt := ((y 0, x y), u)
      obtain ⟨ht, he⟩ := reach_tail h (y := v)
        (past_lb h hy.1) hw (hy.2.1.trans (by norm_num)) hu
      have cs : ContDiffAt ℝ ∞ (AP.Pt.shift (-(4 * A))) v := by
        rw [funext (AP.Pt.shift_add _)]
        exact contDiffAt_id.add contDiffAt_const
      have cd := ((hf.works .past).cd _ ht).self_of_nhds
      have hf := (hf.works .past).full _ ht
      rw [he] at cd hf
      exact ⟨cd.comp v cs, hf.shift⟩

lemma sew_lock [Spatial.API] {c' : Chest} {W' : Wings} (hf' : W'.Fits A c') :
    Lock A a c c' (sew A a c W) (sew A a c' W') := by
  intro hs b hb he z hz hthin
  rw [sew_tail h a hf hz, sew_tail h a hf' hz]
  have he : tail A W (liftPt z) = tail A W' (liftPt z) := by
    obtain ⟨ht, ht'⟩ := reach_tail h (y := liftPt z)
      (past_lb h hz.1) hz.2.1.le (hz.2.2.1.trans (by norm_num))
      (liftPt_ne (past_depth h hz).2)
    simp only [sub_eq_add_neg] at hthin
    have hh := Spatial.API.thin ((show 3 ≤ (100 : ℝ) by norm_num).trans h.large)
      hf hf' hs hb.le he _ ht hthin
    rw [ht'] at hh
    exact hh
  rw [cg, cg, he]

end

open Spatial.Seam

variable {A r : ℝ} {a : V 3} {z : V 4}

/-! ## Pullback of the metric by zoom -/

lemma zoom_pullback_congr (hz : x z < 2) {g g' : Tensor}
    (he : g =ᶠ[𝓝 (zoom r z)] g') :
    Coord.pullback (zoom r) g =ᶠ[𝓝 z] Coord.pullback (zoom r) g' := by
  filter_upwards [(contDiffAt_zoom (k := ∞) r hz).continuousAt.eventually he] with _ he
  rw [Coord.pullback, Coord.pullback, he]

variable [PhysicalAPI]

/-- For a chart written at two scales, the zoomed pullback is
exactly a pullback of the zoomed AP metric. -/
private lemma scale_square (hr : 1 ≤ r) (hz : x z < 2)
    {Q Y : V 4 → V 4} (hy : x (Y z) < 2)
    (dq : ContDiffAt ℝ 1 Q (zoom r z)) (dy : ContDiffAt ℝ 1 Y z)
    (sq : Q ∘ zoom r =ᶠ[𝓝 z] zoom r ∘ Y) (s : Raw) :
    Coord.pullback (zoom r) (repull Q (cg 1 s)) =ᶠ[𝓝 z]
      repull Y (cg 1 (focus r s)) := by
  have dz := contDiffAt_zoom (k := 1) r hz
  filter_upwards [Coord.pullback_congr sq (cg 1 s), sq,
    continuous_x.continuousAt (Iio_mem_nhds hz),
    (continuous_x.continuousAt.comp dy.continuousAt) (Iio_mem_nhds hy),
    dy.eventually (by decide), dz.continuousAt.eventually (dq.eventually (by decide))]
      with z he (sq : Q (zoom r z) = _) (hz : x z < 2) (hy : x (Y z) < 2) dy dq
  rw [Coord.pullback_comp (dq.differentiableAt one_ne_zero)
      ((contDiffAt_zoom r hz).differentiableAt one_ne_zero),
    Coord.pullback_comp ((contDiffAt_zoom r hy).differentiableAt one_ne_zero)
      (dy.differentiableAt one_ne_zero)] at he
  have hr0 := (zero_lt_one.trans_le hr).ne'
  have hp : Coord.pullback (zoom r) (cg 1 s) (Y z) = cg 1 (focus r s) (Y z) :=
    pullback_cg_zoom hr0 hy (scaled_lt hr hy) 1 s
  calc
    _ = (x (zoom r z) / x (Q (zoom r z))) ^ 2 •
        Coord.pullback (zoom r) (Coord.pullback Q (cg 1 s)) z := smul_pull ..
    _ = _ := by
      rw [he, repull, sq, Function.comp_apply, x_zoom hy (scaled_lt hr hy),
        x_zoom hz (scaled_lt hr hz), mul_div_mul_left _ _ (inv_ne_zero hr0),
        Coord.pullback, hp]
      rfl

lemma piece_zoom (s : Chart) (hr : 1 ≤ r) (hz : x z ∈ Ioo 0 2)
    (hf : s = .F → r⁻¹ * x z < 0.1) (W : Wings) :
    Coord.pullback (zoom r) (piece s A a W) =ᶠ[𝓝 z]
      Coord.pullback (s.toAP A r a) (cg 1 (focus r (W.raw s.wing))) := by
  have hp := inv_pos.mpr (zero_lt_one.trans_le hr)
  have hd : x (zoom r z) ∈ Ioo 0 2 := by
    rw [x_zoom hz.2 (scaled_lt hr hz.2)]
    exact ⟨mul_pos hp hz.1, scaled_lt hr hz.2⟩
  have dq := s.cd_toAP_one A a hd
    (fun e => (x_zoom hz.2 (scaled_lt hr hz.2)).trans_lt (hf e))
  have dy : ContDiffAt ℝ ∞ (s.toAP A r a) z :=
    s.cd_map _ _ _ hp hz (fun e => (hf e).trans (by norm_num))
  have he : s.toAP A 1 a ∘ zoom r =ᶠ[𝓝 z] zoom r ∘ s.toAP A r a := by
    filter_upwards [continuous_x.continuousAt (Iio_mem_nhds hz.2)]
      with _ hz using zoom_toAP _ _ _ hr hz
  refine (scale_square hr hz.2 ((s.x_toAP _ _ _ hz.2).trans_lt hz.2)
    (dq.of_le (by simp)) (dy.of_le (by simp)) he _).trans ?_
  filter_upwards [continuous_x.continuousAt (Ioo_mem_nhds hz.1 hz.2)]
    with _ hz using repull_pb _ hz.1.ne' (s.x_toAP _ _ _ hz.2)

/-! ## Strip at scale

Here `l` is a local lift of the normalized chart going to the future wing.
We construct another local map (into the past wing, via the seam). It
produces the normalized chart used to read the metric on the strip.
-/

section
variable (A r : ℝ) (a : V 3)

/-- Reference cylinder point in the past wing. -/
def baseLift (l : V 4 → Pt) (z : V 4) :=
  base r⁻¹ a (P.toAP A r a z) (l z)

/-- Seam error at a cylinder point, after translation in the log-coordinate. -/
def slip (W : Wings) (l : V 4 → Pt) (z : V 4) : Pt :=
  W.seam (tick r (l z)) - reference a (tick r (l z))

/-- Adjusted cylinder point in the past wing. -/
def adjusted (W : Wings) (l : V 4 → Pt) (z : V 4) :=
  interpolate (baseLift A r a l z) (slip r a W l z)

end

variable {l : V 4 → Pt}

variable (h : GoodSize A) {W : Wings}
include h

private lemma bridge_tick (hr : 1 ≤ r) (hz : x z < 2)
    (hs : Strip A (zoom r z))
    (ho : Over (F.toAP A r a z) (l z)) :
    bridge a W (tick r (l z)) = tick r (adjusted A r a W l z) := by
  rw [bridge, adjusted, ← interpolate_tick, baseLift, ← (base_law h hr hz hs ho).2]
  rfl

def Reads (A r : ℝ) (a : V 3) (W : Wings)
    (Y : V 4 → V 4) (z : V 4) : Prop :=
  Coord.pullback (zoom r) (stripPiece A a W) =ᶠ[𝓝 z]
    repull Y (cg 1 (focus r (W.raw .past)))

/-- Read the strip piece at scale r using a local lift. -/
lemma read_adjusted (hr : 1 ≤ r) (hz : x z < 2)
    (hs : Strip A (zoom r z)) (hw : W.Ok A) (ht : Steady A a W)
    (ho : ∀ᶠ y in 𝓝 z, Over (F.toAP A r a y) (l y))
    (cd : ContDiffAt ℝ 1 (adjusted A r a W l) z)
    (hne : (adjusted A r a W l z).q ≠ 0)
    (hd : (adjusted A r a W l z).ap.w < 2) :
    Reads A r a W (project ∘ adjusted A r a W l) z := by
  have dy := ((cd_project hne).of_le (by simp)).comp z cd
  refine scale_square hr hz ?_ ((bridge_safe h hw ht hs).1.of_le (by simp)) dy ?_ _
  · rw [Function.comp_apply, project, x_event (p := (adjusted A r a W l z).ap) hne hd]
    exact hd
  filter_upwards [ho, continuous_x.continuousAt (Iio_mem_nhds hz),
    (contDiffAt_zoom (k := 1) r hz).continuousAt.eventually hs.eventually,
    cd.continuousAt.snd.eventually_ne hne,
    (continuous_ap.continuousAt.comp cd.continuousAt).fst.snd (Iio_mem_nhds hd)]
    with _ ho hz hs hne hd
  rw [Function.comp_apply, bridgeMap_eq h hw hs (future_tick hr hz ho), bridge_tick h hr hz hs ho]
  exact project_tick hr hne hd

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Handoff
