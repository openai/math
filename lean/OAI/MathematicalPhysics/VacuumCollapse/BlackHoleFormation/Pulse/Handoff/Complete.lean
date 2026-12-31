module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Handoff.API
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Handoff.Raw
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.PhysicalAPI
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Attachment
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Handoff.Window
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.VacuumLimit
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.Metric
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.SkyBasics
import OAI.MathematicalPhysics.VacuumCollapse.VIKerrBnormLimit
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorLorentz
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsTensor
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveSpin

/-!
# Finite-regularity handoff

Proves `CourierAPI` given `SmoothGoal`: we use the local AP presentations to check vacuum,
then pass to limits.
Constant-zoom windows let us use the same conormal norm completeness at the
far end and on the initial Kerr slab; locking near scri retains a smooth germ.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Handoff.Complete

set_option autoImplicit false
noncomputable section
open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix SmoothBranching.RealArith

open _root_.Set _root_.Filter Kerr
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
sb_fix_matrix

/-!
## Checking vacuum in local AP charts

It suffices to check the determinant after the fact: nondegeneracy of a metric
locally presented as a rescaled pullback ensures that the Jacobian in that
presentation is nonsingular. Thus vacuum of the physical metric transfers by
naturality.
-/

section Vacuum

open AP

structure VacuumAt (k : ℕ∞ω) (g : Tensor) (z : V 4) : Prop where
  cd : ContDiffAt ℝ k g z
  symm : (g z).IsSymm
  ricci : Coord.ricci (physical g) z = 0

variable {k : ℕ∞ω} {z : V 4} {g : Tensor}

lemma det_of_pull {Y : V 4 → V 4} (hd : (Coord.pullback Y g z).det ≠ 0) :
    (g (Y z)).det ≠ 0 :=
  (pull_det_ne_iff.mp hd).1

lemma rephysical {Y : V 4 → V 4} {m : Tensor} (hx : 0 < x z)
    (he : g =ᶠ[𝓝 z] repull Y m) :
    physical g =ᶠ[𝓝 z] Coord.pullback Y (physical m) := by
  filter_upwards [he, continuous_x.continuousAt.eventually (eventually_gt_nhds hx)]
    with y he hx
  rw [physical, he, repull, smul_smul, div_pow, div_eq_mul_inv, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ hx.ne'), one_mul]
  unfold Coord.pullback physical
  rw [smul_pull]

lemma VacuumAt.transfer [CurvatureAPI] {Y : V 4 → V 4} {m : Tensor}
    (h : VacuumAt k m (Y z)) (hs : ∀ᶠ y in 𝓝 (Y z), (m y).IsSymm)
    (hk : k ∈ Icc 2 ∞) (hx : x z ∈ Ioo 0 2) (hy : x (Y z) ∈ Ioo 0 2)
    (cd : ContDiffAt ℝ ∞ Y z)
    (he : g =ᶠ[𝓝 z] repull Y m)
    (hd : (g z).det ≠ 0) : VacuumAt k g z := by
  constructor
  · have cdp := Coord.contDiffAt_pullback h.cd (cd.of_le
      ((add_le_add_left hk.2 _).trans (by simp)))
    have cds := ((contDiffAt_x hx.2).div
      ((contDiffAt_x hy.2).comp z (cd.of_le hk.2)) hy.1.ne').pow 2
    exact (cds.smul cdp).congr_of_eventuallyEq he
  · rw [he.eq_of_nhds]
    exact (h.symm.pull _).smul _
  · have e := rephysical hx.1 he
    have hdp := det_physical hx.1 hd
    rw [e.eq_of_nhds] at hdp
    obtain ⟨hmd, hY⟩ := pull_det_ne_iff.mp hdp
    have hg : Coord.IsMetricAt 2 (physical m) (Y z) :=
      ⟨(((contDiffAt_x hy.2).pow 2).inv (pow_ne_zero _ hy.1.ne')).smul
          (h.cd.of_le hk.1), hs.mono (fun _ h => h.smul _), hmd⟩
    rw [Coord.ricci_congr e, hg.ricci_pullback (cd.of_le (by decide)) hY,
      Coord.pullback, h.ricci, zero_pull]

section AP

variable [PhysicalAPI] {s : Pt → State}

lemma lorentz_valid (h : Valid k s z) : Lorentz (cg 1 s z) :=
  let hu := liftPt_ne h.depth.2
  lorentz_gmat hu h.depth.2 (h.ok.self_of_nhds _ hu).2.good

lemma vacuum_valid (hk : k ∈ Icc 2 ∞) (h : Valid k s z) :
    VacuumAt k (cg 1 s) z := by
  let p := liftPt z
  have hu : p.u ≠ 0 := liftPt_ne h.depth.2
  have ep : event p = z := event_liftPt h.depth.2
  have hw : p.w < 2 := h.depth.2
  have cd : ContDiffAt ℝ k s p := (h.ok.self_of_nhds _ hu).1
  have eqs : ∀ᶠ q in 𝓝 p,
      InvAt (1 : Pt → ℝ) q ∧ EquivAt s q ∧ FullAt 1 1 s q := by
    exact (h.ap (p := p) rfl rfl hu).mono fun q hq =>
      ⟨fun _ _ => rfl, h.equiv q hq.1, hq.2.2⟩
  constructor
  · exact ep ▸ cd_cg hu hw contDiffAt_const cd hk.2
      (eqs.mono fun _ hx => ⟨hx.1, hx.2.1⟩)
  · exact (lorentz_valid h).isSymm
  · have e : physical (cg 1 s) = pg 1 s := by
      funext y
      rw [physical, pg, inv_pow]
    rw [e, ← ep]
    exact ricci_pg hu hw h.depth.1.ne' contDiffAt_const (cd.of_le hk.1) eqs

lemma VacuumAt.ofValid [CurvatureAPI] {Y : V 4 → V 4}
    (hk : k ∈ Icc 2 ∞) (hx : x z ∈ Ioo 0 2) (hd : (g z).det ≠ 0)
    (cd : ContDiffAt ℝ ∞ Y z) (hv : Valid k s (Y z))
    (he : g =ᶠ[𝓝 z] repull Y (cg 1 s)) :
    VacuumAt k g z := by
  refine (vacuum_valid hk hv).transfer ?_ hk hx hv.depth cd he hd
  filter_upwards [continuous_x.continuousAt (isOpen_Ioo.mem_nhds hv.depth),
    ((continuous_apply 0).prodMk continuous_x).continuousAt.eventually
      hv.ok.eventually_nhds] with _ hx ok
  exact (lorentz_valid (k := k) ⟨hx, hv.equiv, ok⟩).isSymm

end AP

lemma radial_time_back (a : V 3) (hx : x z < 2) : cTime (radial a z) = z 0 := by
  rw [cTime, radial_time, x_radial a hx, add_sub_cancel_right]

/-- Vacuum follows from compact matching in the first part of the zone. -/
lemma VacuumAt.compact [PhysicalAPI] [CurvatureAPI] {A : ℝ} {a : V 3} {c : Chest}
    (hk : k ∈ Icc 2 ∞) (h : GoodSize A)
    (hm : Matches A 0.02 a g c) (hc : c.Late k (7 * A))
    (hz : z ∈ zone 0.02) (ht : advanced z < 5.5 * A) :
    VacuumAt k g z := by
  have hx := zone_depth hz
  have hv := early_valid h a hc hz ht
  have he : ∀ᶠ y in 𝓝 z, back a g (radial a y) = cg 1 c.u (radial a y) := by
    filter_upwards [zone_mem_nhds hz, adv_cont hx.1 (gt_mem_nhds ht)] with y hy ht
    exact hm.compact _ ⟨hy.2.2, ht⟩ (radial_depth a hy)
      ((radial_time_back a (zone_depth hy).2).trans_lt hy.1)
  refine ofValid hk hx ?_ (contDiffAt_radial a hx) hv ?_
  · have hdet : (back a g (radial a z)).det ≠ 0 := by
      rw [he.self_of_nhds]
      exact (lorentz_valid hv).det_ne
    rw [← radInv_radial a hx.2]
    exact det_of_pull hdet
  · filter_upwards [zone_mem_nhds hz, he] with y hy he
    have hx := zone_depth hy
    rw [repull_pb _ hx.1.ne' (x_radial a hx.2)]
    rw [← radial_back a g hx, Coord.pullback, Coord.pullback, he]

end Vacuum

/-!
## The vacuum test

Choose the size `A` so that nondegeneracy in both families of far windows follows
from the size estimates. Together with the compact calculation, this gives a
reusable way to check vacuum: only points in far regions where the metric is
nondegenerate remain. For the smooth candidates obtained from `SmoothGoal`,
local AP presentation thus suffices.
-/

section Coverage

/-- A large parameter sufficient for coverage and checking nondegeneracy. -/
structure Reserve (A : ℝ) : Prop extends GoodSize A where
  det {s : ℝ} (hs : s = 1 ∨ s = -1) {r z} (w : Window A r z) {g : Tensor} {k : ℕ}
    (h : skyErr k s r g z ≤ r ^ (-0.125 : ℝ)) :
    (g z).det ≠ 0

lemma reserves : ∀ᶠ A in atTop, Reserve A := by
  let K := Metric.closedBall (0 : V 4) 10 ∩ x ⁻¹' Iic 1.3
  have hK : IsCompact K :=
    (isCompact_closedBall ..).inter_right (isClosed_Iic.preimage continuous_x)
  have hx {z : V 4} (hz : z ∈ K) : x z < 2 := lt_of_le_of_lt hz.2 (by norm_num : (1.3 : ℝ) < 2)
  let M := sky 1 '' K ∪ sky (-1) '' K
  have hc (s : ℝ) : IsCompact (sky s '' K) :=
    hK.image_of_continuousOn (fun _ hz => (contDiffAt_sky s (hx hz)).continuousAt.continuousWithinAt)
  have hM : IsCompact M := (hc _).union (hc _)
  have hdet : M ⊆ {m | m.det ≠ 0} := by
    rintro _ (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
    · exact (metric_sky (by rarith) (hx hz)).det_ne
    · exact (metric_sky (by rarith) (hx hz)).det_ne
  obtain ⟨δ, hδ, hsub⟩ := hM.exists_thickening_subset_open
    (isOpen_ne_fun continuous_id.matrix_det continuous_const) hdet
  have he := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 0.125)).eventually
    (eventually_lt_nhds hδ)
  filter_upwards [eventually_goodSize, eventually_forall_ge_atTop.mpr he] with A h he
  refine ⟨h, ?_⟩
  intro s hs r z w g k err
  rw [← w.inv]
  apply det_of_pull
  refine hsub (Metric.mem_thickening_iff.mpr ⟨sky s (zoom r⁻¹ z), ?_, ?_⟩)
  · have hm : zoom r⁻¹ z ∈ K :=
      ⟨mem_closedBall_zero_iff.mpr w.bound, w.zoomed.2.le⟩
    rcases hs with rfl | rfl
    · exact .inl ⟨_, hm, rfl⟩
    · exact .inr ⟨_, hm, rfl⟩
  · rw [dist_eq_norm]
    exact lt_of_le_of_lt ((norm_le_bnorm k (Coord.pullback (zoom r) g - sky s) _).trans
      (bnorm_le_bnorm2.trans err)) (he r w.large.le)

variable {k : ℕ} {A : ℝ} {a : V 3} {g : Tensor} {c : Chest} {z : V 4}

lemma centered {r : ℝ} (hr : 0 < r) : r ∈ Ioo (0.99 * r) (1.01 * r) :=
  ⟨mul_lt_of_lt_one_left hr (by norm_num), lt_mul_of_one_lt_left hr (by norm_num)⟩

lemma Reserve.pastCenter (h : Reserve A) (hz : z ∈ pastZone A 0.02) :
    z 0 - 4 * A ∈ Ioo (0.99 * (z 0 - 4 * A)) (1.01 * (z 0 - 4 * A)) :=
  centered (sub_pos.mpr
    ((mul_lt_mul_of_pos_right (by norm_num : (4 : ℝ) < 5.2) h.toGoodSize.pos).trans hz.1))

lemma Reserve.futureCenter (h : Reserve A) (hz : z ∈ skyZone (4 * A) 0.02) :
    4 * A - z 0 ∈ Ioo (0.99 * (4 * A - z 0)) (1.01 * (4 * A - z 0)) :=
  centered (lt_trans (mul_pos (by norm_num) h.toGoodSize.pos) (h.toGoodSize.q_lb hz.1))

variable [AP.PhysicalAPI] [CurvatureAPI]

lemma vacuum_zone {j : ℕ∞ω} (h : Reserve A)
    (hj : j ∈ Icc 2 ∞) (hc : c.Late j (7 * A))
    (hm : Matches A 0.02 a g c)
    (ep : PastBound k A a g) (ef : FutureBound k A g)
    (test : ∀ z ∈ zone 0.02, (g z).det ≠ 0 →
      (radial a z ∈ pastZone A 0.02 ∨ z ∈ skyZone (4 * A) 0.02) → VacuumAt j g z) :
    VacuumOn j (zone 0.02) g := by
  suffices h : ∀ z ∈ zone 0.02, VacuumAt j g z from
    ⟨fun z hz => (h z hz).cd, fun z hz => (h z hz).symm, fun z hz => (h z hz).ricci⟩
  intro z hz
  have H := h.toGoodSize
  by_cases ht : advanced z < 5.5 * A
  · exact VacuumAt.compact hj H hm hc hz ht
  rcases lt_or_ge (p A z * x z) 0.99 with hx | hx
  · have hz' := (zone_depth hz).2
    have hy : radial a z ∈ pastZone A 0.02 := by
      refine ⟨(mul_lt_mul_of_pos_right (by norm_num) H.pos).trans_le (not_lt.mp ht), ?_⟩
      rw [radial_time_back a hz', x_radial a hz']
      exact ⟨hz.2.1.1, hx.trans (by norm_num), hz.1⟩
    refine test z hz ?_ (.inl hy)
    rw [← radInv_radial a hz']
    have cr := h.pastCenter hy
    exact det_of_pull (h.det (.inr rfl) (H.pastWindow hy cr) (ep _ hy _ cr))
  · have hy := H.future_of_split le_rfl hz.1 hz.2.1.1 hx
    have cr := h.futureCenter hy
    exact test z hz (h.det (.inl rfl) (H.futureWindow le_rfl hy cr) (ef _ hy _ cr)) (.inr hy)

lemma raw_vacuum (h : Reserve A) (hc : c.Late ∞ (7 * A))
    (r : Candidate k A a c g) :
    VacuumOn ∞ (zone 0.02) g := by
  have hk : (∞ : ℕ∞ω) ∈ Icc 2 ∞ := ⟨by decide, le_rfl⟩
  refine vacuum_zone h hk hc r.matchAP r.past r.future ?_
  intro z hz hd _
  obtain ⟨Y, s, cd, hv, he⟩ := r.presented z hz
  exact VacuumAt.ofValid hk (zone_depth hz) hd cd hv he

end Coverage

/-!
## The candidate finite-regularity solution

Fix a sequence of smooth samples, then define the metric by pointwise limit.
Here we show the matching properties even before obtaining higher-order convergence:
* On compact scales this follows by pointwise approximation of AP states.
* Along past scri we can actually keep the germ of any one smooth sample.
  The metrics lock in a common collar (depending on the aperture of the
  approximation), a stronger statement than would follow from just choosing
  an arbitrary smooth approximation.
-/

section Trial

structure Trial (n : ℕ) (A : ℝ) (a : V 3) (α : ℝ) (c : Chest) where
  late : c.Late n (7 * A)
  seq : ℕ → Chest
  sample (i) : Sample n A a α (seq i)
  error : ℕ → ℝ
  pos (i) : 0 < error i
  small : Tendsto error atTop (𝓝 0)
  near (i) : Chest.Near n (7 * A) (seq i) c (error i)
  beam (i) : (seq i).S = c.S
  exact : ∃ b > 0, ∀ i p, p ∈ (Chest.late (7 * A)).set →
    p.w ≤ b → (seq i).u p = c.u p

variable {k n : ℕ} {A : ℝ} {a : V 3} {α C : ℝ}
  {F : ADM.Expansion} {f : Chest → Tensor} {c : Chest}

lemma trial_exists (ha : 0 < α) (hc : Admissible n A a α c) :
    Nonempty (Trial n A a α c) := by
  obtain ⟨b, hb, h⟩ := hc.1.approx
  let e (i : ℕ) := α * (1 / (i + 1 : ℝ))
  have pos (i) : 0 < e i := mul_pos ha (one_div_pos.mpr (by positivity))
  choose d hl hn he hg using (fun i => h (e i) (pos i))
  refine ⟨⟨hc.1.late, d, fun i => ⟨hl i, ?_⟩, e, pos, ?_, hn, he, b, hb, hg⟩⟩
  · have hle : e i ≤ α := mul_le_of_le_one_right ha.le (one_div_le_one_div_of_le
      zero_lt_one (le_add_of_nonneg_left (Nat.cast_nonneg i)) |>.trans (by rarith))
    exact ((hn i).trans hc.2).weaken (by rarith [hle])
  · simpa only [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul α

/-- Pointwise limit tensor of a sequence (only used where defined by convergence). -/
def plim (g : ℕ → Tensor) : Tensor :=
  fun z => limUnder atTop fun i => g i z

def Trial.solution (t : Trial n A a α c) (f : Chest → Tensor) :=
  plim (fun i => f (t.seq i))

/-- At a fixed point, if pulling back to the advanced chart produces
a convergent sequence, the original sequence also converges there.
The pullback of that limit must then be the limit in the advanced chart. -/
lemma back_plim {g : ℕ → Tensor} {z : V 4} (hx : x z ∈ Ioo 0 2) {m : Mat 4 4}
    (h : Tendsto (fun i => back a (g i) z) atTop (𝓝 m)) :
    back a (plim g) z = m := by
  have h' : ∃ w, Tendsto (fun i => g i (radInv a z)) atTop (𝓝 w) := by
    refine ⟨pull m (jacmat (radial a) (radInv a z)),
      (h.pull tendsto_const_nhds).congr fun i => ?_⟩
    have e := radial_back a (z := radInv a z) (g i) ((transition a).map_target hx)
    rw [Coord.pullback, radial_radInv a hx.2] at e
    exact e
  obtain ⟨w, hw⟩ := h'
  unfold back Coord.pullback plim
  rw [hw.limUnder_eq]
  exact tendsto_nhds_unique (hw.pull tendsto_const_nhds) h

namespace Trial
open AP

variable (t : Trial n A a α c) (s : Seed k n A a α C F f)

lemma state_dist {p : Pt} (hp : p ∈ (Chest.late (7 * A)).set) (i) :
    dist ((t.seq i).u p) (c.u p) ≤ t.error i := by
  have hq := hp.2.2
  let r := ‖p.u‖⁻¹
  let y := p.turn (r : ℂ)
  have hr : 0 < r := inv_pos.mpr (norm_pos_iff.mpr hq)
  have hu : ‖y.u‖ = 1 := by
    change ‖((‖p.u‖⁻¹ : ℝ) : ℂ) • p.u‖ = 1
    rw [Complex.ofReal_inv]
    exact norm_smul_inv_norm hq
  have hy : y ∈ (Chest.late (7 * A)).set :=
    ⟨hp.1, hp.2.1, norm_ne_zero_iff.mp (show ‖y.u‖ ≠ 0 from hu ▸ one_ne_zero)⟩
  rw [← (t.sample i).1.equiv.radialSpin p hq r hr,
    ← t.late.equiv.radialSpin p hq r hr]
  have h := (t.near i).slab y hy (by rw [hu]; exact ⟨by rarith, by rarith⟩)
  have h' := (norm_le_jnorm ..).trans h.2
  simpa only [dist_eq_norm, Function.comp_apply, Pi.sub_apply, Pt.lens_self] using h'

variable {z : V 4}

lemma tends_metric [PhysicalAPI] (h : GoodSize A)
    (ht : z 0 ∈ Ioo 0.02 (5.5 * A)) (hx : x z ∈ Ioo 0 0.62) :
    Tendsto (fun i => cg 1 (t.seq i).u z) atTop (𝓝 (cg 1 c.u z)) := by
  have hw : x z < 2 := (depth_std hx).2
  let p := liftPt z
  have hp : p.u ≠ 0 := liftPt_ne hw
  have hc := (cd_gmat (k := ∞) 1 (c.u p) hp hw).continuousAt
  have hv : Tendsto (fun i => (t.seq i).u p) atTop (𝓝 (c.u p)) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
      (t.state_dist (p := p) (compact_mem h ht hx hp)) t.small)
  have e (d : Chest) : cg 1 d.u z = gmat 1 (d.u p) p := rfl
  rw [e c]
  exact (hc.tendsto.comp
    (tendsto_const_nhds.prodMk_nhds (hv.prodMk_nhds tendsto_const_nhds))).congr
      (fun i => (e (t.seq i)).symm)

lemma resume (hA : 3 ≤ A) (i) (p : Scri.Sky) (hp : p.2 ≠ 0) :
    Spatial.resumed A (t.seq i) p = Spatial.resumed A c p := by
  obtain ⟨b, hb, hc⟩ := t.exact
  exact Spatial.resumed_eq (t.beam i) (fun _ h => hc i _ (Spatial.anchor_mem hA h) hb.le) _ hp

include s

lemma compare (i j) :
    RawPair k A a (t.seq i) (t.seq j) (f (t.seq i)) (f (t.seq j))
      (C * α) (C * (t.error i + t.error j)) :=
  s.pair _ _ _ (t.sample i) (t.sample j)
    (add_pos (t.pos i) (t.pos j)) ((t.near i).trans (t.near j).symm)

lemma raw (i) : Candidate k A a (t.seq i) (f (t.seq i)) :=
  (t.compare s i i).candidate

/-- A whole logarithmically widening sector in which even the first approximant
is exact. Used for both scri germs and spatial infinity. -/
lemma lock (h : GoodSize A) :
    ∃ b > 0, ∀ z ∈ pastZone A 0.02,
      (z 0 - 4 * A) * x z ≤ b * Real.exp (Real.log (z 0 - 4 * A) / 8) →
      back a (t.solution f) z = back a (f (t.seq 0)) z := by
  obtain ⟨b, hb, hc⟩ := t.exact
  refine ⟨b, hb, ?_⟩
  intro y hz hm
  refine back_plim ⟨hz.2.1, (h.past_small hz).trans (by norm_num)⟩
    (tendsto_const_nhds.congr fun i => ?_)
  exact (t.compare s 0 i).lock ((t.beam 0).trans (t.beam i).symm) b hb
    (fun p hp hq => (hc 0 p hp hq).trans (hc i p hp hq).symm) y hz hm

lemma match_solution [PhysicalAPI] (h : GoodSize A) :
    Matches A 0.02 a (t.solution f) c where
  compact z ht hx hs :=
    back_plim (depth_std hx)
      ((t.tends_metric h ht hx).congr
        fun i => ((t.raw s i).matchAP.compact z ht hx hs).symm)
  germ := by
    obtain ⟨u, he, ht, hg⟩ := (t.raw s 0).matchAP.germ
    rw [t.beam] at ht
    refine ⟨u, he, ht, fun z ht hx => ?_⟩
    obtain ⟨b, hb, hc⟩ := t.lock s h
    filter_upwards [hg z ht hx, past_collar 0.02 hb ht hx] with y hy hp
    refine ⟨hy.1, fun hx => ?_⟩
    obtain ⟨hz, hm⟩ := hp hx
    rw [← hy.2 hx]
    have hlog := Real.log_nonneg (show 1 ≤ y 0 - 4 * A by linarith [h.large, hz.1])
    exact hc y hz (hm.le.trans (le_mul_of_one_le_right hb.le
      (Real.one_le_exp_iff.mpr (by linarith))))

end Trial
end Trial

/-!
## Local convergence tools

The `bnorm2` Cauchy estimate gives local ordinary C^(k+2)
convergence on any one coordinate window (an interior statement).
We must use fixed dilation to see this in the far regions; the
local limit in window coordinates pulls back, and then is
automatically identified with the pointwise limit tensor. No
uniform estimate on this change of coordinates is needed.
-/

section Local

variable {k : ℕ} {g : ℕ → Tensor} {z : V 4}

lemma finite2 : (k + 2 : ℕ∞ω) ≤ ∞ :=
  WithTop.coe_le_coe.mpr le_top

lemma finite21 : (k + 2 + 1 : ℕ∞ω) ≤ ∞ :=
  WithTop.coe_le_coe.mpr le_top

/-- Local convergence to some limit. -/
def HasLimit (k : ℕ) (g : ℕ → Tensor) (z : V 4) : Prop :=
  ∃ m, ∀ᶠ y in 𝓝 z, TendsCAt (k + 2) atTop g m y

lemma window_depth {A r : ℝ} (w : Window A r z) :
    x (zoom r⁻¹ z) ∈ Ioo 0 2 :=
  ⟨w.zoomed.1, w.zoomed.2.trans (by norm_num)⟩

namespace HasLimit

lemma tends (h : HasLimit k g z) : TendsCAt (k + 2) atTop g (plim g) z := by
  obtain ⟨m, h⟩ := h
  exact h.self_of_nhds.congr (Eventually.of_forall fun _ => rfl)
    (h.mono fun _ hy => (hy.tendsto_apply tendsto_const_nhds).limUnder_eq.symm)

lemma congr {g' : ℕ → Tensor} (h : HasLimit k g z)
    (he : ∀ᶠ y in 𝓝 z, ∀ i, g i y = g' i y) : HasLimit k g' z := by
  obtain ⟨m, h⟩ := h
  refine ⟨m, ?_⟩
  filter_upwards [h, he.eventually_nhds] with y hy he
  exact hy.congr ((tendsto_snd.eventually he).mono fun _ h => h _) (EventuallyEq.refl ..)

lemma pullback {Y : V 4 → V 4} (h : HasLimit k g (Y z))
    (cd : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ Y y) :
    HasLimit k (fun i => Coord.pullback Y (g i)) z := by
  obtain ⟨m, h⟩ := h
  refine ⟨Coord.pullback Y m, ?_⟩
  filter_upwards [cd, cd.self_of_nhds.continuousAt.eventually h] with y cd hy
  exact hy.coord_pullback (cd.of_le finite21).tendsCAt

lemma of_est {e : ℕ → ℝ} (C : ℝ) (he : Tendsto e atTop (𝓝 0))
    (h : ∀ᶠ y in 𝓝 z, x y ∈ Ioo 0 2 ∧
      (∀ i, ContDiffAt ℝ ∞ (g i) y) ∧
      (∀ i j, bnorm2 k 0.5 (g i - g j) y ≤ C * (e i + e j))) :
    HasLimit k g z := by
  obtain ⟨s, hs, ho, hz⟩ := mem_nhds_iff.mp h
  have hr := ((he.comp tendsto_fst).add (he.comp tendsto_snd)).const_mul C
  rw [add_zero, mul_zero] at hr
  obtain ⟨m, hm, -⟩ := exists_limit_of_bnorm2_cauchy (k := k)
    ho (fun _ hy => (hs hy).1)
    (.of_forall fun i _ hy => ((hs hy).2.1 i).of_le finite2)
    (fun ε hε => (hr.eventually (ge_mem_nhds hε)).mono fun _ hij _ hy =>
      ((hs hy).2.2 _ _).trans hij)
  exact ⟨m, (ho.eventually_mem hz).mono hm⟩

lemma of_sky {A r : ℝ} (hr : 1 < A) {e : ℕ → ℝ} (C : ℝ)
    (he : Tendsto e atTop (𝓝 0))
    (h : ∀ᶠ y in 𝓝 z, Window A r y ∧
      (∀ i, ContDiffAt ℝ ∞ (g i) y) ∧
      (∀ i j, skyDist k r (g i) (g j) y ≤ C * (e i + e j))) :
    HasLimit k g z := by
  have w := h.self_of_nhds.1
  have r1 := hr.trans w.large
  have rp := zero_lt_one.trans r1
  have hm : HasLimit k (fun i => Coord.pullback (zoom r) (g i)) (zoom r⁻¹ z) := by
    have hc : Tendsto (zoom r) (𝓝 (zoom r⁻¹ z)) (𝓝 z) :=
      by simpa only [w.inv] using (contDiffAt_zoom (k := ∞) r (window_depth w).2).continuousAt.tendsto
    refine of_est C he ?_
    filter_upwards [hc.eventually h, continuous_x.continuousAt
      (isOpen_Ioo.mem_nhds (window_depth w))] with y hy hx
    refine ⟨hx, fun i => Coord.contDiffAt_pullback (hy.2.1 i)
      (contDiffAt_zoom _ hx.2), fun i j => ?_⟩
    have hi := hy.2.2 i j
    have hb : r⁻¹ * x y < 2 :=
      lt_trans (mul_lt_of_lt_one_left hx.1 (inv_lt_one_of_one_lt₀ r1)) hx.2
    rwa [skyDist, zoom_inv hx.2 hb rp.ne'] at hi
  refine (hm.pullback (h.mono fun _ hy => contDiffAt_zoom _ hy.1.depth.2)).congr ?_
  filter_upwards [h, h.eventually_nhds] with y hy h i
  exact undo_pullback (contDiffAt_zoom _ hy.1.depth.2)
    (contDiffAt_zoom _ (window_depth hy.1).2)
    (h.mono fun _ hy => hy.1.inv) _

end HasLimit

variable {m : Tensor}

lemma sky_limit {A s : ℝ}
    {r B : ℝ} (w : Window A r z) (ht : TendsCAt (k + 2) atTop g m z)
    (hb : ∀ i, skyErr k s r (g i) z ≤ B) :
    skyErr k s r m z ≤ B := by
  have hx := window_depth w
  have tp : TendsCAt (k + 2) atTop (fun i => Coord.pullback (zoom r) (g i))
      (Coord.pullback (zoom r) m) (zoom r⁻¹ z) :=
    TendsCAt.coord_pullback (by rwa [w.inv]) (contDiffAt_zoom r hx.2).tendsCAt
  have ts := tp.sub ((contDiffAt_sky s hx.2).of_le finite2).tendsCAt
  exact le_of_tendsto' (ts.bnorm2 hx tendsto_const_nhds) hb

lemma two_le : (2 : ℕ∞ω) ≤ k + 2 := self_le_add_left _ _

end Local

/-!
## Passing to finite-regularity inputs

We obtain local convergence (and hence vacuum and passing of estimates)
from three separate types of windows: Kerr slab, past wing (there is
also a fixed germ in the tail touching scri), and future wing. No control
of convergence of derivatives is needed elsewhere in the compact piece,
as we have its explicit AP representation.
-/

section Finite

lemma vacuum_mono {k : ℕ∞ω} {U V : Set (V 4)} {g : Tensor}
    (h : VacuumOn k U g) (hs : V ⊆ U) : VacuumOn k V g :=
  ⟨fun z hz => h.smooth z (hs hz), fun z hz => h.symm z (hs hz), fun z hz => h.ricci z (hs hz)⟩

variable [AP.PhysicalAPI] [CurvatureAPI]
variable {k n : ℕ} {A : ℝ} {a : V 3} {α C : ℝ}
  {F : ADM.Expansion} {f : Chest → Tensor} {c : Chest}

namespace Trial

variable (t : Trial n A a α c) (s : Seed k n A a α C F f) (h : Reserve A)
include s h

lemma vac (i) : VacuumOn ∞ (zone 0.02) (f (t.seq i)) :=
  raw_vacuum h (t.sample i).1 (t.raw s i)

variable {z : V 4}

lemma slab_limit (hz : z ∈ InSlab) :
    TendsCAt (k + 2) atTop (fun i => f (t.seq i)) (t.solution f) z := by
  refine (HasLimit.of_est C t.small ?_).tends
  have ev : InSlab ∈ 𝓝 z :=
    inter_mem ((continuous_apply _).continuousAt (isOpen_Ioo.mem_nhds hz.1))
      (continuous_x.continuousAt (isOpen_Ioo.mem_nhds hz.2))
  filter_upwards [ev] with y hy
  have hz := slab_subset_zone hy
  exact ⟨zone_depth hz, fun i => (t.vac s h i).smooth y hz,
    fun i j => (t.compare s i j).slab y hy⟩

omit [AP.PhysicalAPI] [CurvatureAPI] s in
lemma large : 1 < A := lt_of_lt_of_le (by norm_num) h.large

lemma future_limit (hz : z ∈ skyZone (4 * A) 0.02) :
    TendsCAt (k + 2) atTop (fun i => f (t.seq i)) (t.solution f) z := by
  refine (HasLimit.of_sky (r := 4 * A - z 0) (large h) C t.small ?_).tends
  filter_upwards [sky_mem_nhds hz,
    (continuous_const.sub (continuous_apply _)).continuousAt
      (isOpen_Ioo.mem_nhds (h.futureCenter hz))] with y hy hc
  exact ⟨h.futureWindow le_rfl hy hc,
    fun i => (t.vac s h i).smooth y (h.sky_subset_zone le_rfl hy),
    fun i j => (t.compare s i j).future y hy _ hc⟩

lemma back_has (hz : z ∈ pastZone A 0.02) :
    HasLimit k (fun i => back a (f (t.seq i))) z := by
  refine HasLimit.of_sky (r := z 0 - 4 * A) (large h) C t.small ?_
  filter_upwards [past_mem_nhds hz,
    ((continuous_apply _).sub continuous_const).continuousAt
      (isOpen_Ioo.mem_nhds (h.pastCenter hz))] with y hy hc
  refine ⟨h.pastWindow hy hc, fun i => ?_,
    fun i j => (t.compare s i j).past y hy _ hc⟩
  exact Coord.contDiffAt_pullback ((t.vac s h i).smooth _ (h.zone_of_past a hy))
    ((contDiffAt_radInv a (past_depth h.toGoodSize hy)).of_le (by simp))

lemma past_limit (hz : z ∈ zone 0.02) (hp : radial a z ∈ pastZone A 0.02) :
    TendsCAt (k + 2) atTop (fun i => f (t.seq i)) (t.solution f) z := by
  have ev : ∀ᶠ y in 𝓝 z, x y ∈ Ioo 0 2 :=
    continuous_x.continuousAt (isOpen_Ioo.mem_nhds (zone_depth hz))
  exact (((t.back_has s h hp).pullback (ev.mono fun _ hy => contDiffAt_radial a hy)).congr
    (ev.mono fun _ hy i => radial_back a (f (t.seq i)) hy)).tends

lemma back_limit (hz : z ∈ pastZone A 0.02) :
    TendsCAt (k + 2) atTop (fun i => back a (f (t.seq i))) (back a (t.solution f)) z := by
  have hx := past_depth h.toGoodSize hz
  exact (t.past_limit s h (h.zone_of_past a hz)
    ((radial_radInv a hx.2).symm ▸ hz)).coord_pullback
      ((contDiffAt_radInv a hx).of_le finite21).tendsCAt

lemma far_solution : Far k A 0.02 a (t.solution f) := by
  have ep := fun z hz r hr => sky_limit (h.pastWindow hz hr)
      (t.back_limit s h hz) (fun i => (t.raw s i).past z hz r hr)
  have ef := fun z hz r hr => sky_limit (h.futureWindow le_rfl hz hr)
      (t.future_limit s h hz) (fun i => (t.raw s i).future z hz r hr)
  have hc : c.Late (k + 2) (7 * A) :=
    t.late.lower (by exact_mod_cast s.order)
  have v : VacuumOn (k + 2) (zone 0.02) (t.solution f) := by
    refine vacuum_zone h ⟨two_le, finite2⟩ hc (t.match_solution s h.toGoodSize) ep ef ?_
    intro z hz hd ww
    have ht := ww.elim (t.past_limit s h hz) (t.future_limit s h)
    obtain ⟨hs, hv⟩ := vacuum_limit (zone_depth hz) hd (ht.of_le two_le)
      (.of_forall fun i => (t.vac s h i).symm z hz) (.of_forall fun i => (t.vac s h i).ricci z hz)
    exact ⟨ht.contDiffAt, hs, hv⟩
  refine ⟨v, ⟨vacuum_mono v (h.sky_subset_zone le_rfl), ef⟩, ?_, ep⟩
  intro z hz U
  exact tendsto_nhds_unique
    (((t.back_limit s h hz).tendsto_apply tendsto_const_nhds).bil
      tendsto_const_nhds tendsto_const_nhds)
    (tendsto_const_nhds.congr fun i => ((t.raw s i).affine z hz U).symm)

omit [AP.PhysicalAPI] [CurvatureAPI] s h in
lemma close_limit {u v : ℕ → Tensor} {m m' : Tensor} {e : ℕ → ℝ} {B : ℝ}
    (hm : ∀ {z}, z ∈ InSlab → TendsCAt (k + 2) atTop u m z)
    (hm' : ∀ {z}, z ∈ InSlab → TendsCAt (k + 2) atTop v m' z)
    (hb : ∀ i, InClose k (u i) (v i) (e i))
    (he : Tendsto e atTop (𝓝 B)) : InClose k m m' B := by
  intro z hz
  exact le_of_tendsto_of_tendsto' (((hm hz).sub (hm' hz)).bnorm2
    (zone_depth (slab_subset_zone hz)) tendsto_const_nhds)
    he (fun i => hb i z hz)

lemma input_solution (ha : ‖tx 0 a‖ < 1 / 100) :
    Input k (tx 0 a) (t.solution f) (C * α) := by
  refine ⟨fun _ hz => (t.slab_limit s h hz).contDiffAt, ?_, ?_⟩
  · refine close_limit (t.slab_limit s h) ?_
      (fun i => (t.compare s i i).near) tendsto_const_nhds
    intro z hz
    have hx : x z ∈ Model.band := ⟨lt_trans (by norm_num) hz.2.1, hz.2.2.trans (by norm_num)⟩
    exact ((Model.contDiffAt_g ha hx).of_le finite2).tendsCAt
  · intro η hη
    have hs := t.small.const_mul C
    rw [mul_zero] at hs
    obtain ⟨i, hi⟩ := (hs.eventually (ge_mem_nhds hη)).exists
    have hd : InClose k (f (t.seq i)) (t.solution f) (C * t.error i) := by
      refine close_limit ?_ (t.slab_limit s h)
        (fun j => (t.compare s i j).slab) ?_
      · exact fun hz => (((t.vac s h i).smooth _ (slab_subset_zone hz)).of_le finite2).tendsCAt
      · simpa only [add_zero] using (t.small.const_add (t.error i)).const_mul C
    exact ⟨_, vacuum_mono (t.vac s h i) slab_subset_zone,
      fun z hz => (hd z hz).trans hi⟩

lemma close_solution {d} (r : Trial n A a α d) {β} (hb : Chest.Near n (7 * A) c d β) :
    InClose k (t.solution f) (r.solution f) (C * β) := by
  have he := ((t.small.add_const β).add r.small).const_mul C
  rw [zero_add, add_zero] at he
  exact close_limit (t.slab_limit s h) (r.slab_limit s h)
    (fun i => (s.pair _ _ _ (t.sample i) (r.sample i)
      (add_pos (add_pos_of_pos_of_nonneg (t.pos i) hb.nonneg) (r.pos i))
      (((t.near i).trans hb).trans (r.near i).symm)).slab)
    he

end Trial
end Finite

/-!
## Stability of the leading expansion under approximation

Since the locked sector widens, it includes our AF cone at late times.
-/

section Bonuses

open SmoothBranching.Ultra
variable [AP.PhysicalAPI] [CurvatureAPI]
variable {k n : ℕ} {A : ℝ} {a : V 3} {α C : ℝ} {F : ADM.Expansion} {f : Chest → Tensor}

namespace Trial

variable {c : Chest} (t : Trial n A a α c) (s : Seed k n A a α C F f)
  (h : Reserve A)
include s h

lemma fits :
    FitsBundle F (c.finalCharge A) (back a (t.solution f)) := by
  have pn := eventually_pastZone A h.toGoodSize.pos 0.02
  have bundle : FitsBundle F ((t.seq 0).finalCharge A) (back a (f (t.seq 0))) := by
    obtain ⟨hc, hf⟩ := s.fits _ (t.sample 0)
    refine ⟨hc, hf, ?_⟩
    filter_upwards [pn] with z hz
    exact Coord.contDiffAt_pullback ((t.vac s h 0).smooth _ (h.zone_of_past a hz))
      ((contDiffAt_radInv a (past_depth h.toGoodSize hz)).of_le (by simp))
  apply bundle.congr
  · intro q hq
    have read (d : Chest) : d.finalCharge A q = limUnder atTop fun v =>
      (d.S (v, q), (Spatial.resumed A d (v, q)).ψ 2) := rfl
    rw [read, read, t.beam]
    apply congrArg
    funext v
    rw [t.resume (by linarith [h.large]) 0 (v, q) hq]
  · obtain ⟨b, hb, hl⟩ := t.lock s h.toGoodSize
    have tv : Tendsto (fun z => z 0 - 4 * A) nook atTop :=
      tendsto_atTop_add_const_right nook (-(4 * A)) nook_v
    have tw : Tendsto (fun z => Real.exp (Real.log (z 0 - 4 * A) / 8)) nook atTop :=
      Real.tendsto_exp_atTop.comp
        ((Real.tendsto_log_atTop.comp tv).atTop_div_const (by norm_num))
    filter_upwards [pn, tw.eventually (eventually_ge_atTop (1.005 / b))] with z hz hw
    rw [div_le_iff₀' hb] at hw
    exact (hl z hz (hz.2.2.1.le.trans hw)).symm

structure Snapshot (n : ℕ) (A : ℝ) (a : V 3) (α η : ℝ)
    (c d : Chest) (m m' : Mat 4 4) : Prop where
  sample : Sample n A a α d
  near : Chest.Near n (7 * A) d c η
  error : dist m' m ≤ η
  raw (p) : p ∈ (Chest.late (7 * A)).set → dist (c.u p) (d.u p) ≤ η
  scri (p : AP.Scri.Sky) : p.2 ≠ 0 → Spatial.resumed A c p = Spatial.resumed A d p

/-- For passing a particular secant, approximate pointwise to
better than its scale. -/
lemma approx {z} (hz : z ∈ InSlab) {η} (hp : 0 < η) :
    ∃ d, Snapshot n A a α η c d (t.solution f z) (f d z) := by
  have lim := (t.slab_limit s h hz).tendsto_apply tendsto_const_nhds
  obtain ⟨i, he, hd⟩ := ((t.small.eventually (ge_mem_nhds hp)).and
    (lim.eventually (Metric.ball_mem_nhds _ hp))).exists
  refine ⟨_, t.sample i, (t.near i).weaken he,
    (Metric.mem_ball.mp hd).le,
    fun p hp => (dist_comm _ _).le.trans ((t.state_dist hp i).trans he),
    fun p hp => (t.resume (by linarith [h.large]) i p hp).symm⟩

end Trial

omit [AP.PhysicalAPI] [CurvatureAPI] in
lemma smooth_of_error {θ : Quad} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y : Hy (Four → E)} (hx : θ.Smooth x)
    (h : ∀ i, Ev (dist (x i) (y i) ≤ θ.ε ^ 2)) :
    θ.Smooth y := by
  apply Quad.Smooth.of_near (x := Quad.limit x) (v := θ.sec x false)
  · intro i
    apply (hx.near i).trans_dist
    have he : Near (𝓝 0) (θ.ε ^ 2) := by simpa using θ.near_zero.pow 2
    exact squeeze_zero' (.of_forall fun _ => dist_nonneg) (h i) he.tendsto
  · intro i
    rw [hx.sec_const false i]
    apply (hx.secant i).trans_dist
    have he : Near (𝓝 0) (θ.ε + θ.ε) := by simpa using θ.near_zero.add θ.near_zero
    refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ he.tendsto
    filter_upwards [θ.pos, h (i, true), h (i, false)] with _ hp h₁ h₂
    rw [Quad.slope, Quad.slope, dist_smul₀, Real.norm_eq_abs, abs_inv, abs_of_pos hp,
      inv_mul_le_iff₀ hp, mul_add, ← sq]
    exact (dist_sub_sub_le ..).trans (add_le_add h₁ h₂)

lemma calm (s : Seed k n A a α C F f) (h : Reserve A)
    (g : Chest → Tensor)
    (hg : ∀ c, Admissible n A a α c → ∃ t : Trial n A a α c, g c = t.solution f)
    {θ : Quad} {c : Hy (Four → Chest)}
    (hc : Ev (∀ i, Admissible n A a α (c i))) (r : Ready θ n A c) :
    θ.Calm InSlab (fun i => g (c i)) := by
  intro z hz
  have hx : Ev (∃ d : Four → Chest, ∀ i,
      Trial.Snapshot n A a α (θ.ε ^ 2) (c i) (d i) (g (c i) z) (f (d i) z)) := by
    filter_upwards [hc, θ.pos] with _ hc hp
    choose t ht using fun i => hg _ (hc i)
    choose d hd using fun i => (t i).approx s h hz (pow_pos hp 2)
    exact ⟨d, fun i => by rw [ht i]; exact hd i⟩
  obtain ⟨d, hd⟩ := ev_exists.mp hx
  have rd : Ready θ n A d := by
    constructor
    · intro i j
      obtain ⟨δ, hδ, hc⟩ := r.tame i j
      refine ⟨θ.ε + δ + θ.ε, ((θ.pace_ε i j).add hδ).add (θ.pace_ε i j), ?_⟩
      filter_upwards [hd, hc, θ.pos, θ.near_zero.ev (ge_mem_nhds zero_lt_one)] with _ hd hc hp he
      have e : θ.ε ^ 2 ≤ θ.ε := by rw [sq]; exact mul_le_of_le_one_right hp.le he
      exact (((hd i).near.weaken e).trans hc).trans ((hd j).near.weaken e).symm
    · exact fun p hp => smooth_of_error (r.calm p hp)
        (fun i => hd.mono fun h => (h i).raw p hp)
    · exact fun p hp => (r.resumed p hp).congr
        (fun i => hd.mono fun h => (h i).scri p hp.2)
  exact smooth_of_error (s.calm (hd.mono fun h i => (h i).sample) rd z hz)
    (fun i => hd.mono fun h => (h i).error)

end Bonuses

/-!
## Completion of the handoff

`SmoothGoal` produces the uniform operator `f` of `Seed` on smooth inputs.
Here we extend it per value of `α`, choosing one approximating sequence
per admissible chest; `close_solution` already gives the bound between
any two such choices. No canonical extension is required.
-/

public lemma extend [AP.PhysicalAPI] [CurvatureAPI]
    (seeds : SmoothGoal) : CourierAPI where
  build := by
    obtain ⟨F, hF⟩ := seeds
    refine ⟨F, fun k => ?_⟩
    filter_upwards [reserves, hF k] with A h hs
    obtain ⟨n, C, δ, kn, Cpos, δpos, ready⟩ := hs
    refine ⟨n, C, min δ ((1 / 200) ^ 2), kn, Cpos, lt_min δpos (by rarith), ?_⟩
    intro a α ha hu hsmall
    obtain ⟨f, s⟩ := ready a α ha (le_min_iff.mp hu).1 hsmall
    have htx : ‖tx 0 a‖ < 1 / 100 := by
      rw [norm_tx, norm_zero]
      refine max_lt (by rarith) (lt_of_not_ge fun h => ?_)
      have hlo := pow_le_pow_left₀ (by rarith) h 2
      rarith [hlo, hsmall, (le_min_iff.mp hu).2]
    have ex (c) : ∃ g, Admissible n A a α c → ∃ t : Trial n A a α c, g = t.solution f := by
      by_cases hc : Admissible n A a α c
      · obtain ⟨t⟩ := trial_exists ha hc
        exact ⟨_, fun _ => ⟨t, rfl⟩⟩
      · exact ⟨0, fun hc' => False.elim (hc hc')⟩
    choose g hg using ex
    refine ⟨g, ?_, ?_, ?_, calm s h g hg⟩
    · intro c hc
      obtain ⟨t, e⟩ := hg c hc
      rw [e]
      exact ⟨t.far_solution s h, t.match_solution s h.toGoodSize, t.input_solution s h htx⟩
    · intro c d hc hd β hb
      obtain ⟨t, ec⟩ := hg c hc
      obtain ⟨r, ed⟩ := hg d hd
      rw [ec, ed]
      exact t.close_solution s h r hb
    · intro c hc
      obtain ⟨t, e⟩ := hg c hc
      rw [e]
      exact t.fits s h

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Handoff.Complete
