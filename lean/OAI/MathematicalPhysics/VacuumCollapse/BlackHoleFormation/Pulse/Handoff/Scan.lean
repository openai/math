module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Handoff.Raw
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.HandoffConversion
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.API
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.PhysicalAPI
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Handoff.Estimate
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Handoff.Nook
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.BnormTools

/-!
# Smooth handoff

Assemble the metric estimates for the slab and both sky regions. The
comparisons work in all the patches involved and for every zoom towards
spatial infinity used by the sky targets. We also check smooth secants
for the slab metric. Finally we pass to standard estimates, obtaining the
`Seed` used to start the closure argument.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Handoff

set_option autoImplicit false
noncomputable section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Kerr Spatial Chart SmoothBranching.Ultra
open AP hiding Pt
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
sb_fix_matrix

/-! ## Passing through the linear Kerr model -/

namespace BTwin

variable {k : ℕ} {d A : Hy ℝ} {f : Hy (Bool → Tensor)} {z : Hy (V 4)}

lemma between {G : Hy Tensor} (h : BTwin d k A (fun i => f i - G) z) :
    bnorm2 k 0.5 (f false - f true) z ≲ A * d := by
  simpa only [sub_sub_sub_cancel_right] using h.diff

end BTwin

lemma error_add {k : ℕ} {z : V 4} {f g h : Tensor} (hz : x z < 2)
    (hc : ContDiffAt ℝ ↑(k + 2) (f - g) z) (hc' : ContDiffAt ℝ ↑(k + 2) (g - h) z) :
    bnorm2 k 0.5 (f - h) z ≤ bnorm2 k 0.5 (f - g) z + bnorm2 k 0.5 (g - h) z := by
  rw [← sub_add_sub_cancel f g h]
  push_cast at hc hc'
  exact bnorm2_add hz hc hc'

/-! ## Accessing the wings -/

namespace Scene

/-- Both to study the metric on the slab, and to study it near spatial
infinity in the future region, we need to compare in different patches
depending on χ. This structure records what's needed in either case
(outside of the early patch). -/
structure Scan (D : Scene) (r : Hy ℝ) (z : Hy (V 4)) : Prop
    extends Base r z where
  zone : Ev (zoom r z ∈ Handoff.zone 0.02)
  past : Ev (D.A < p D.A (zoom r z))
  ptime : Ev (0.5 * r < p D.A (zoom r z))
  qtime : Ev (0.9 * r < q D.A (zoom r z))

variable {D : Scene} {s : Chart} {r : Hy ℝ} {z : Hy (V 4)}

/-- Past-chart margins cost nothing at these scales: if normalized
depth is infinitesimal, then χ is already well into the future patch. -/
lemma past_normal (hb : Base r z) (hc : Ev (χ D.A (zoom r z) < 1.03)) :
    Normal P r z := by
  refine ⟨hb, fun _ => ?_, nofun⟩
  by_contra hx
  have hx := near_zero_iff.mpr hx
  obtain ⟨_, hm⟩ := hb.mass_limit
  obtain ⟨_, hz, _⟩ := hb.limit
  have hd := hm.mul hx
  rw [mul_zero] at hd
  have hp : Ev (r⁻¹ * x z ∈ Ioi 0) := (hb.pos.and hb.depth_pos).mono
    fun h => mul_pos (inv_pos.mpr h.1) h.2
  have ha := ((hd.within hp).map tendsto_mul_vShift).sub
    (hx.mul (((Near.const (4 * D.A)).mul hm).sub (hz.apply 0)))
  rw [zero_mul, sub_zero] at ha
  refine (by norm_num : (1.03 : ℝ) < 2).not_ge (ha.le (.const _) ?_)
  filter_upwards [hc, hb.depth', hb.scale] with _ hc hx hr
  rw [χ, p, advanced, zoom_time, x_zoom hx.2 (scaled_lt hr hx.2)] at hc
  refine le_trans (le_of_eq ?_) hc.le
  linear_combination -(z 0 * x z) * (mul_inv_cancel₀ (zero_lt_one.trans_le hr).ne')

namespace Scan

variable (h : Scan D r z)
include h

lemma probeP (hc : Ev (χ D.A (zoom r z) < 1.03)) : Probe D P r z := by
  refine ⟨past_normal h.toBase hc, ?_, ?_⟩
  · filter_upwards [h.zone, h.past, hc] with _ hz hp hc using P_inside D.a hz hp hc
  · simp only [Y, P_time]
    exact h.ptime

lemma probeF (hc : Ev (1.005 < χ D.A (zoom r z))) : Probe D F r z := by
  refine ⟨⟨h.toBase, nofun, fun _ => ?_⟩, ?_, ?_⟩
  · filter_upwards [h.zone, hc, h.scale, h.depth'] with _ hz hc hr hx
    rw [← x_zoom hx.2 (scaled_lt hr hx.2)]
    exact D.size.small_future hz hc
  · filter_upwards [h.zone, hc] with _ hz hc using D.size.F_inside D.a hz hc
  · simp only [Y, F_time]
    filter_upwards [h.zone, h.qtime, h.pos] with _ hz ht hr
    linarith only [ht, hr, D.size.f_lb hz]

lemma cross (hs : Ev (Strip D.A (zoom r z))) : Cross D r z :=
  ⟨h.probeP (hs.mono fun h => h.2.2), h.probeF (hs.mono fun h => h.2.1), hs⟩

lemma compare [Conversion] [PhysicalAPI] :
    ∃ s, s ≠ Chart.B ∧ Compares D s r D.metrics z := by
  have cases := h.zone.mono fun hz => intervals (A := D.A) hz
  rw [ev_or, ev_or] at cases
  rcases cases with hc | hs | hc
  · have hc' : Ev (χ D.A (zoom r z) < 1.03) := hc.mono fun hc => hc.trans (by norm_num)
    refine ⟨P, nofun, (h.probeP hc').compare ?_⟩
    filter_upwards [h.zone, h.past, D.leave.fits, hc] with _ hz ht hf hc i
    exact sew_P D.size _ (hf i) hz ht hc
  · exact ⟨P, nofun, (h.cross hs).compare⟩
  · have hf := h.probeF (hc.mono fun hc => lt_trans (by norm_num) hc)
    refine ⟨F, nofun, hf.compare ?_⟩
    filter_upwards [h.zone, D.leave.fits, hc] with _ hz hf hc i
    exact sew_F D.size _ (hf i) hz hc

end Scan

/-! ## Kerr initial slab -/

lemma base_slab (h : Ev (z ∈ InSlab)) : Base 1 z := by
  refine .of_bound (.of_forall le_rfl) ?_ (h.mono fun h => ⟨h.2.1, h.2.2.trans (by norm_num)⟩)
  filter_upwards [h] with _ h
  rw [← tx_sp z, norm_tx]
  refine max_le ?_ ((norm_le_rad _).trans ?_)
  · exact (abs_lt.mpr h.1).le.trans (by norm_num)
  · rw [← two_sub_x]
    exact (sub_le_self _ h.2.1.le).trans (by norm_num)

lemma slab_compare [PhysicalAPI] [Conversion]
    (D : Scene) (h : Ev (z ∈ InSlab)) :
    ∃ s, s ≠ Chart.B ∧
      BTwin D.d D.k D.α (fun i => D.metrics i - s.extension 1 D.a) z := by
  have hz : Ev (z ∈ zone 0.02) := h.mono fun h => slab_subset_zone h
  have hb := base_slab h
  have hp : Ev (advanced z < 5.5 * D.A ∨ D.A < p D.A z) := .of_forall
    (D.size.compact_or_late _)
  rcases ev_or.mp hp with he | hp
  · refine ⟨P, nofun, D.early_compare hz he (past_normal (D := D) hb ?_)⟩
    simp only [zoom_one]
    filter_upwards [hz, he] with _ hz he using (D.size.compact_χ hz he).trans (by norm_num)
  · have hs : Scan D 1 z := by
      refine ⟨hb, ?_, ?_, ?_, ?_⟩ <;> simp only [zoom_one, mul_one]
      · exact hz
      · exact hp
      · exact hp.mono fun hp => lt_trans (by norm_num) (D.size.large.trans_lt hp)
      · exact hz.mono fun hz => by linarith only [D.size.q_lb hz.1, D.size.large]
    have e : zoom 1 = id := funext zoom_one
    simpa only [Compares, e, Coord.pullback_id, inv_one, cost, Real.one_rpow, mul_one] using
      hs.compare

lemma slab [PhysicalAPI] [Conversion]
    (D : Scene) (h : Ev (z ∈ InSlab)) :
    (bnorm2 D.k 0.5 (D.metrics false - Model.g (tx 0 D.a)) z ≲ D.α) ∧
    bnorm2 D.k 0.5 (D.metrics false - D.metrics true) z ≲ D.α * D.d := by
  have hb := base_slab h
  obtain ⟨s, ne, hc⟩ := D.slab_compare h
  have hk := kerr_jet hb ne D.reg.spin D.spin (D.k + 2)
  refine ⟨?_, hc.between⟩
  refine Bound.trans (.of_le (.of_forall (bnorm2_nonneg ..)) ?_)
    ((hc.size false).add (bnorm2_of_jet hb.depth hk))
  filter_upwards [hc.cd, hk.cd, h] with _ hc hk h using
    error_add (h.2.2.trans (by norm_num)) (hc false) hk

/-! ## Both sky regions -/

lemma window_base (D : Scene) (hw : Ev (Window D.A r z)) :
    Base r (zoom r⁻¹ z) :=
  .of_bound (hw.mono fun h => le_trans (by norm_num) (D.size.large.trans h.large.le))
    (hw.mono fun h => h.bound) (hw.mono fun h => h.zoomed)

def SkyOK (D : Scene) (w : ℝ) (r : Hy ℝ) (g : Hy (Bool → Tensor)) (z : Hy (V 4)) : Prop :=
  Ev (skyErr D.k w r (g false) z ≤ r ^ (-0.125 : ℝ)) ∧
    skyDist D.k r (g false) (g true) z ≲ D.α * D.d

lemma sky_ok {g : Hy (Bool → Tensor)}
    (hw : Ev (Window D.A r z))
    (hc : Compares D s r g (zoom r⁻¹ z)) : SkyOK D s.side r g z := by
  unfold Compares at hc
  have hb := D.window_base hw
  refine ⟨?_, hc.between.trans ((D.cost_le hb.scale).mul (.refl _))⟩
  have hs : r ^ (-(1 / 2) : ℝ) ≲ r ^ (-0.125 : ℝ) :=
    rpow_bound hb.scale (by norm_num)
  have hs' := D.reg.small.little.mul_bound hs
  simp only [one_mul] at hs'
  have he := (hc.size false).trans_little hs' (by norm_num : (0 : ℝ) < 1 / 2)
  have ha := (near_zero_iff.mpr D.spin).ev (ge_mem_nhds zero_lt_one)
  filter_upwards [hw, hb.depth, hb.pos, he, hc.cd, ha] with _ hw hx hr he hc ha
  rw [abs_of_pos (Real.rpow_pos_of_pos hr _), one_div, inv_mul_eq_div (a := (2 : ℝ))] at he
  obtain ⟨hd, hk⟩ := D.tests r hw.large s _ _ ha hw.bound hw.zoomed
  exact (error_add (hx.2.trans (by norm_num)) (hc false) hd).trans
    ((add_le_add ((le_abs_self _).trans he) hk).trans_eq (add_halves _))

lemma past [PhysicalAPI] [Conversion] (D : Scene)
    (hz : Ev (z ∈ pastZone D.A 0.02))
    (ht : Ev (z 0 - 4 * D.A ∈ Ioo (0.99 * r) (1.01 * r))) :
    SkyOK D (-1) r (fun i => back D.a (D.metrics i)) z := by
  have hw : Ev (Window D.A r z) :=
    (hz.and ht).mono fun h => D.size.pastWindow h.1 h.2
  have hb := D.window_base hw
  have hp : Probe D B r (zoom r⁻¹ z) := by
    refine ⟨⟨hb, nofun, nofun⟩, ?_, ?_⟩
    · filter_upwards [hw, hz] with _ hw hz
      rw [hw.inv]
      exact B_inside D.size D.a hz
    · filter_upwards [hw, ht, hb.pos] with _ hw ht hr
      rw [hw.inv, Y, B_time]
      exact lt_trans (mul_lt_mul_of_pos_right (by norm_num) hr) ht.1
  refine sky_ok (s := B) hw (hp.compare ?_)
  filter_upwards [hw, hz, D.leave.fits] with _ hw hz hf i
  rw [hw.inv]
  exact sew_B D.size _ (hf i) hz

lemma future_scan (D : Scene)
    (hz : Ev (z ∈ skyZone (4 * D.A) 0.02))
    (ht : Ev (q D.A z ∈ Ioo (0.99 * r) (1.01 * r))) :
    Ev (Window D.A r z) ∧ Scan D r (zoom r⁻¹ z) := by
  have hw : Ev (Window D.A r z) :=
    (hz.and ht).mono fun h => D.size.futureWindow le_rfl h.1 h.2
  have hb := D.window_base hw
  refine ⟨hw, hb, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hw, hz] with _ hw hz
    rw [hw.inv]
    exact D.size.sky_subset_zone le_rfl hz
  · filter_upwards [hw, hz] with _ hw hz
    rw [hw.inv]
    exact lt_trans (lt_mul_of_one_lt_left D.size.pos (by norm_num))
      (D.size.future_props le_rfl hz).2.1
  · filter_upwards [hw, hz] with _ hw hz
    rw [hw.inv]
    refine lt_of_mul_lt_mul_right ?_ hw.depth.1.le
    linarith only [hw.scale, hw.zoomed.2, (D.size.future_props le_rfl hz).2.2]
  · filter_upwards [hw, ht, hb.pos] with _ hw ht hr
    rw [hw.inv]
    exact lt_trans (mul_lt_mul_of_pos_right (by norm_num) hr) ht.1

lemma future [PhysicalAPI] [Conversion] (D : Scene)
    (hz : Ev (z ∈ skyZone (4 * D.A) 0.02))
    (ht : Ev (q D.A z ∈ Ioo (0.99 * r) (1.01 * r))) :
    SkyOK D 1 r D.metrics z := by
  obtain ⟨hw, h⟩ := D.future_scan hz ht
  obtain ⟨s, ne, hc⟩ := h.compare
  rw [← show s.side = 1 by cases s; rfl; rfl; contradiction]
  exact sky_ok hw hc

/-! ## Estimates in a scene -/

lemma ev₂ {p q r : Hy Prop} (h : Ev (p → q → r)) (a : Ev p) (b : Ev q) : Ev r :=
  b.mp (a.mp h)

lemma allowed {C y v : Hy ℝ}
    (hC : Near atTop C) (hy : Ev (0 < y)) (h : v ≲ y) : Ev (v ≤ C * y) := by
  obtain ⟨M, -, hv⟩ := h
  filter_upwards [hv, hy, near_atTop.mp hC M] with i hv hy hb
  rw [abs_of_pos hy] at hv
  exact (le_abs_self _).trans (hv.trans (mul_le_mul_of_nonneg_right hb hy.le))

variable [PhysicalAPI] [Conversion]

lemma candidate (D : Scene) :
    Ev (Candidate D.k D.A D.a (D.c false) (D.metrics false)) := by
  have hp : Ev (PastBound D.k D.A D.a (D.metrics false)) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hz => ev_forall.mpr fun _ => ev_imp.mpr fun ht =>
      (D.past hz ht).1
  have hf : Ev (FutureBound D.k D.A (D.metrics false)) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hz => ev_forall.mpr fun _ => ev_imp.mpr fun ht =>
      (D.future hz ht).1
  filter_upwards [D.enter, D.leave.fits, D.steady false, hp, hf] with _ he ht hs hp hf
  exact ⟨fun _ hz => sew_presented D.size D.a (ht _) (he.late _) hz hs,
    sew_matches D.size D.a (ht _), fun _ => sew_affine D.size D.a (ht _), hp, hf⟩

lemma finish [Spatial.API] (D : Scene) {α β C : Hy ℝ}
    (hC : Near atTop C) (ha : Ev (0 < α)) (hb : Ev (0 < β))
    (da : D.α ≲ α) (db : D.α * D.d ≲ β) :
    Ev (RawPair D.k D.A D.a (D.c false) (D.c true)
      (D.metrics false) (D.metrics true) (C * α) (C * β)) := by
  have h₁ : Ev (InClose D.k (D.metrics false) (Model.g (tx 0 D.a)) (C * α)) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hz => allowed hC ha ((D.slab hz).1.trans da)
  have h₂ : Ev (InClose D.k (D.metrics false) (D.metrics true) (C * β)) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hz => allowed hC hb ((D.slab hz).2.trans db)
  have hl := D.leave.fits.mono fun hf => sew_lock D.size D.a (hf false) (hf true)
  refine ev₂ (ev₂ (ev₂ (.of_forall RawPair.mk) D.candidate h₁) hl h₂) ?_ ?_
  · exact ev_forall.mpr fun _ => ev_imp.mpr fun hz => ev_forall.mpr fun _ => ev_imp.mpr fun ht =>
      allowed hC hb ((D.past hz ht).2.trans db)
  · exact ev_forall.mpr fun _ => ev_imp.mpr fun hz => ev_forall.mpr fun _ => ev_imp.mpr fun ht =>
      allowed hC hb ((D.future hz ht).2.trans db)

end Scene

/-! ## Secants

We check the `Calm` property pointwise at fixed standard slab points:
smooth secants in the parameters pass through the metric gluing.
For the interpolated chart we use secant control of its first
spacetime derivatives too.
-/

section

variable {θ : Quad} [PhysicalAPI]

lemma gmat_smooth {q : Hy (Four → AP.Pt)} {s : Hy (Four → State)} {p : AP.Pt}
    (hu : p.u ≠ 0) (hw : p.w < 2) (hn : Near (𝓝 p) (q (false, false)))
    (hq : θ.Smooth q) (hs : θ.Smooth s) :
    θ.Smooth (fun i => gmat 1 (s i) (q i)) :=
  post ((Quad.Smooth.const (1 : ℝ)).prod (hs.prod hq))
    ((Near.const _).prodMk ((hs.near _).prodMk hn))
    (cd_gmat 1 _ hu hw)

variable {A : ℝ} {c : Hy (Four → Chest)} {W : Hy (Four → Wings)} {a : V 3} {n : ℕ}
variable (h : GoodSize A)
  (hf : Ev (∀ i, Wings.Fits A (c i) (W i))) (hw : CalmWings θ A W)
include h hf hw

lemma wing_metric {w : Wing} {q : Hy (Four → V 4)} {y : V 4}
    (hq : θ.Smooth q) (hn : Near (𝓝 y) (q (false, false))) (hi : Inside w A y) :
    θ.Smooth (fun i => cg 1 ((W i).raw w) (q i)) := by
  have ht := (Wing.start_pos h.pos w).trans hi.time
  obtain ⟨g, hg, he⟩ := exists_section ht hi.depth.2
  let u := g y
  have ho : Over y u := he.self_of_nhds
  have hc : u ∈ w.core A := by
    refine ⟨hi.time.trans_eq ho.time.symm, ?_, ho.ne⟩
    rw [ho.second]
    refine ⟨mul_pos ht hi.depth.1, ?_⟩
    cases w <;> exact hi.top
  let r : Hy (Four → AP.Pt) := fun i => (g (q i)).ap
  have ca := (contDiffAt_ap (g y)).comp y hg
  have hr : θ.Smooth r := post hq hn ca
  have rn : Near (𝓝 u.ap) (r (false, false)) := hn.map_nhds ca.continuousAt
  have hs : θ.Smooth (fun i => (W i).raw w (r i)) := by
    have ha := hw.raw w u hc
    rw [← hr.toLoose.limit_eq (a := (false, false)) rn] at ha
    exact ha.eval le_rfl hr
  refine (gmat_smooth (p := u.ap) ho.ne ho.depth rn hr hs).congr ?_
  intro i
  have ni := hq.near i
  rw [hq.toLoose.limit_eq (a := (false, false)) hn] at ni
  filter_upwards [hf, ni.ev he] with _ hf he
  have hu : (r i).u ≠ 0 := he.ne
  have eq := cg_event (l := 1) hu he.depth (fun _ _ => rfl) ((hf i).equiv w _ hu)
  rw [show event (r i) = q i from he.proj] at eq
  exact eq.symm

variable {z : V 4}

lemma secant_piece {s : Chart} (hz : x z < 2) (hi : Inside s.wing A (s.toAP A 1 a z)) :
    θ.Smooth (fun i => piece s A a (W i) z) := by
  refine secant_repull hz hi.depth (.const _) (.const _) (.const _) ?_
  exact wing_metric h hf hw (.const _) (.const _) hi

open Spatial.Seam

lemma bridge_secant (hs : Ev (∀ i, Steady A a (W i))) (hz : Strip A z) :
    ∃ Y, Inside .past A (Y z) ∧ θ.SmoothAt 1 (fun i => bridgeMap A a (W i)) Y z := by
  obtain ⟨l, hl, he⟩ := strip_lift (a := a) h hz
  have hv := he.self_of_nhds
  have band := strip_band h hz hv
  let join (p : Pt × Pt) := interpolate p.1 (p.2 - p.1)
  have cj : ContDiff ℝ ∞ join :=
    cd_interpolate.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_fst))
  have hb : ∃ b, θ.SmoothAt 1 (fun i => bridge a (W i)) b (l z) := by
    have hr := cd_reference_strip h hz hv
    have hc := hw.seam _ band
    exact ⟨_, ((Quad.SmoothAt.fixed (hr.of_le (by decide))).prodMk
      (hc.of_le (by decide : 1 ≤ 2))).post cj.contDiffAt (by decide)⟩
  obtain ⟨b, hb⟩ := hb
  have he' : dist (b (l z)) (reference a (l z)) ≤ 0.01 := by
    have bn := hb.near (false, false)
    apply (bn.dist (Near.const (reference a (l z)))).le (.const _)
    filter_upwards [hs] with _ hs
    exact hs _ _ band hv.regular
  obtain ⟨hn, hi⟩ := strip_margin h hz hv he'
  have hp := (hb.pre (hl.of_le (by decide))).post (cd_project hn) (by decide)
  refine ⟨project ∘ b ∘ l, hi, hp.congr ?_⟩
  intro i y hy
  filter_upwards [hf, hy.ev hz.eventually, hy.ev he] with _ hf hz ho
  exact (bridgeMap_eq h (hf i).toOk hz ho).symm

lemma secant_strip (hs : Ev (∀ i, Steady A a (W i))) (hz : Strip A z) :
    θ.Smooth (fun i => stripPiece A a (W i) z) := by
  obtain ⟨Y, hi, hY⟩ := bridge_secant h hf hw hs hz
  refine secant_repull (zone_depth hz.1).2 hi.depth hY.smooth (hY.near _)
    (hY.fderiv_right (m := 0) le_rfl).smooth ?_
  exact wing_metric h hf hw hY.smooth (hY.near _) hi

lemma calm_sew (hs : Ev (∀ i, Steady A a (W i))) (hc : Ready θ n A c) :
    θ.Calm InSlab (fun i => sew A a (c i) (W i)) := by
  intro z hz
  have hz := slab_subset_zone hz
  have hx := zone_depth hz
  rcases patch_cover h hz with hp | ⟨hp, hχ⟩ | hst | hχ
  · let y := radial a z
    have e : x y = x z := x_radial a hx.2
    have hy : x y ∈ Ioo 0 2 := e.symm ▸ hx
    have hu := liftPt_ne hy.2
    have hq := hc.calm (liftPt y) (compact_mem h ⟨hz.2.2, hp⟩ (radial_depth a hz) hu)
    have hg : θ.Smooth (fun i => cg 1 (c i).u y) :=
      gmat_smooth hu hy.2 (.const _) (.const _) hq
    refine (secant_repull (Y := fun _ => radial a) (g := fun i => cg 1 (c i).u)
      hx.2 hy (.const _) (.const _) (.const _) hg).congr (fun i => .of_forall ?_)
    exact (repull_pb _ hx.1.ne' e).trans (sew_early h a hz hp).eq_of_nhds.symm
  · refine (secant_piece (s := P) h hf hw hx.2
      (P_inside a hz hp (hχ.trans (by norm_num)))).congr ?_
    exact fun i => hf.mono fun hf => (sew_P h a (hf i) hz hp hχ).eq_of_nhds.symm
  · exact (secant_strip h hf hw hs hst).congr fun i =>
      hf.mono fun hf => (sew_strip h a (hf i) hst).eq_of_nhds.symm
  · refine (secant_piece (s := F) h hf hw hx.2
      (h.F_inside a hz (lt_trans (by norm_num) hχ))).congr ?_
    exact fun i => hf.mono fun hf => (sew_F h a (hf i) hz hχ).eq_of_nhds.symm

end

/-! ## Extraction

The pair of samples is within `2α` of the common reference. Feed
`4α` and distance `min (4α) β` into the spatial solution. The
relative distance `d` is their ratio. We choose a standard radius
`r` small enough that `r⁻¹` suffices as a uniform Lipschitz constant.
-/

lemma enter {n : ℕ} {A : ℝ} {a : Hy (V 3)} {α β : Hy ℝ} {c c' : Hy Chest}
    (hp : Ev (0 < α)) (hs : α ≺ 1) (hn : Ev (‖a‖ ^ 2 ≤ α))
    (hc : Ev (Sample n A a α c)) (hc' : Ev (Sample n A a α c'))
    (hb : Ev (0 < β)) (hr : Ev (Chest.Near n (7 * A) c c' β)) :
    ∃ d : Hy ℝ, 4 * α * d ≲ β ∧ BaseRegime a d (4 * α) ∧
      Ev (Enter n A a d (4 * α) (fun i => cond i c' c)) := by
  have he : Ev (∃ d ∈ Ioc (0 : ℝ) 1, 4 * α * d ≤ β ∧
      Enter n A a d (4 * α) (fun i => cond i c' c)) := by
    filter_upwards [hp, hc, hc', hb, hr] with _ hp hc hc' hb hr
    have hp' := mul_pos (by norm_num : (0 : ℝ) < 4) hp
    have hk : 2 * α ≤ 4 * α := mul_le_mul_of_nonneg_right (by norm_num) hp.le
    refine ⟨_, ⟨div_pos (lt_min hp' hb) hp', (div_le_one hp').mpr (min_le_left ..)⟩,
      ?_, ?_, ?_, ?_⟩
    · rw [mul_div_cancel₀ _ hp'.ne']; exact min_le_right ..
    · rintro (_ | _); exact hc.1; exact hc'.1
    · rintro (_ | _); exact hc.2.weaken hk; exact hc'.2.weaken hk
    · rw [mul_div_cancel₀ _ hp'.ne']
      rcases min_choice (4 * α) β with h | h <;> rw [h]
      · rw [show 4 * α = 2 * α + 2 * α by ring]
        exact hc.2.trans hc'.2.symm
      · exact hr
  obtain ⟨d, hd⟩ := ev_exists.mp he
  have h₄ : Ev (0 < 4 * α) := hp.mono fun hp => mul_pos (by norm_num) hp
  refine ⟨d, .of_le ((h₄.and hd.left).mono fun h => (mul_pos h.1 h.2.1).le) hd.right.left,
    ⟨hd.left, h₄, ((Bound.refl _).const_mul 4).trans_strict hs,
      .of_le (.of_forall (sq_nonneg _)) ?_⟩, hd.right.right⟩
  filter_upwards [hn, hp] with _ hn hp
  exact hn.trans (le_mul_of_one_le_left hp.le (by norm_num))

variable [PhysicalAPI] [Conversion] [Spatial.API]

lemma extraction {k n : ℕ} {A : ℝ} {F : V 3 → Chest → Wings}
    (hs : GoodSize A) (tests : ∀ r : ℝ, A < r → SkyTest k r)
    (hn : k + 3 ≤ n)
    (hF : ∀ {a : Hy (V 3)} {d α : Hy ℝ}, BaseRegime a d α →
      ∀ {c : Hy (Bool → Chest)}, Ev (Enter n A a d α c) →
        Leave (k + 3) A a d α c (fun i => F a (c i))) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ a α, 0 < α → α ≤ r → ‖a‖ ^ 2 ≤ α →
      ∀ c c' β, Sample n A a α c → Sample n A a α c' →
        0 < β → Chest.Near n (7 * A) c c' β →
          (Wings.Fits A c (F a c) ∧ Steady A a (F a c)) ∧
          RawPair k A a c c' (sew A a c (F a c)) (sew A a c' (F a c')) (r⁻¹ * α) (r⁻¹ * β) := by
  refine eventually_iff_near.mpr fun r hr => ev_forall.mpr fun a => ev_forall.mpr fun α =>
    ev_imp.mpr fun hp => ev_imp.mpr fun ha => ev_imp.mpr fun hnorm =>
    ev_forall.mpr fun c => ev_forall.mpr fun c' => ev_forall.mpr fun β =>
    ev_imp.mpr fun hc => ev_imp.mpr fun hc' => ev_imp.mpr fun hb => ev_imp.mpr fun he => ?_
  have small := (Bound.of_le (hp.mono fun h => h.le) ha).trans_strict
    (near_zero_iff.mp hr.of_within)
  obtain ⟨d, db, reg, e⟩ := enter hp small hnorm hc hc' hb he
  have e' : Ev (Enter (k + 3) A a d (4 * α) (fun i => cond i c' c)) :=
    e.mono fun h => ⟨h.late, fun i => (h.near i).mono hn le_rfl, h.pair.mono hn le_rfl⟩
  let D : Scene := ⟨k, A, hs, tests, a, d, _, _, _, reg, e', hF reg e⟩
  exact ((D.leave.fits.all false).and (D.steady false)).and (D.finish
    (hr.map tendsto_inv_nhdsGT_zero) hp hb ((Bound.refl α).const_mul 4) db)

public theorem smooth [ADM.EchoAPI] : SmoothGoal := by
  obtain ⟨E, hE⟩ := Spatial.API.solve
  obtain ⟨G, hG⟩ := ADM.EchoAPI.transfer E
  refine ⟨G, fun k => ?_⟩
  obtain ⟨b, hb⟩ := eventually_atTop.mp (sky_test k)
  filter_upwards [eventually_goodSize, hE (k + 3), eventually_ge_atTop b]
    with A hs he hA
  obtain ⟨n, F, hn, hF, ⟨δ, hδ, nice⟩, γ, hγ, af⟩ := he
  obtain ⟨r, ⟨hp, hr⟩, f⟩ := (eventually_mem_set.mpr
    (Ioc_mem_nhdsGT (lt_min hδ hγ)) |>.and
      (extraction hs (fun r h => hb r (hA.trans h.le)) hn hF)).exists
  have order : k + 2 ≤ n := (Nat.le_succ _).trans hn
  refine ⟨n, r⁻¹, r / 2, by omega, inv_pos.mpr hp, half_pos hp, ?_⟩
  intro a α hα ha hnorm
  have har := ha.trans (half_le_self hp.le)
  have nr := hnorm.trans har
  have pair := f a α hα har hnorm
  have good {c} (hc : Sample n A a α c) :=
    (pair c c 1 hc hc one_pos (Chest.Near.self.weaken zero_le_one)).1
  have test {c} (hc : Sample n A a α c) {r'} (le : r ≤ r') : Test n A a r' c :=
    ⟨hc.1, hc.2.weaken (((le_div_iff₀' zero_lt_two).mp ha).trans le)⟩
  refine ⟨_, order, fun c d β hc hd hp he => (pair c d β hc hd hp he).2, ?_, ?_⟩
  · intro c hc
    have hr := hr.trans (min_le_right ..)
    obtain ⟨smooth, hears⟩ := af _ (nr.trans hr) _ hc.1 (test hc hr).2
    have hf := (good hc).1
    have eqv : AP.IsEquiv (tail A (F a c)) :=
      fun p hp => hf.equiv _ (p.shift _) hp
    refine ⟨smooth, fun j => fits_congr (hG _ _ smooth _ eqv (hears j)) ?_⟩
    filter_upwards [eventually_pastZone A hs.pos 0.02] with _ hz using
      (sew_tail hs a hf hz).symm
  · intro θ c hc ready
    have hr := hr.trans (min_le_left ..)
    have hw := nice _ (nr.trans hr) _ _ (hc.mono fun hc i => test (hc i) hr) ready
    exact calm_sew hs (hc.mono fun hc i => (good (hc i)).1) hw
      (hc.mono fun hc i => (good (hc i)).2) ready

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Handoff
