module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Ref.Box
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.RefBox
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymSlope
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoHomothetyCoord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLocalInducedAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorPullAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.AFData.GlobalPAFEndEst
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.MidInverse
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.ZoomFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalRFoldAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntLocal

/-!
# Fold and data

Finishing the middle reference construction: margins, asymptotics and validity of the box,
marking, and the reference launch.

## Margins and asymptotics

Zoom the outer graph maps. At infinity they relabel time, independent of
space. Thus temporal control descends to the box limit.

Also obtain the bounds for constructing the canvas.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Ref

noncomputable section
open scoped EO Est Price

set_option autoImplicit false
open scoped Accelerate
open SmoothStep

section

open Set Filter Topology Cyl

open scoped Port Station Canvas Scene

/-! ### Adjust the tail -/

private lemma corrected_cv {e : Exterior} (h : e.Benchmark) (Y : ℝ)
    {D x : ℋ ℝ} {p : ℝ} (hD : Tendsto @D curU atTop) (hx : Cv x p) (hp : 0 < p) :
    CvJet 3000 (fun t => D * corrected e Y (D*t)) x (fun t => (2-2*Y)/t) p := by
  have hc : CAt 3000 (fun t => 2*Y/t) p := by est; exact hp.ne'
  refine ((h.coords hD hx hp).1.sub (.fixed hc hx)).congr ?_ ?_
  · evt [Follows.ev hD (eventually_gt_atTop 0)] with hd
    refine Eventually.of_forall fun t => ?_
    dsimp only
    rw [corrected, mul_sub, mul_comm _ t, div_mul_eq_div_div, mul_div_cancel₀ _ hd.ne']
  · exact Eventually.of_forall (fun t => sub_div ..)

private lemma unscale {R : ℝ} (hR : 0 < R) {g f : ℝ → ℝ} {s : ℝ}
    (e : ∀ r, f r = s * g (R⁻¹*r)) (hg : CAt 3000 g 1) :
    CAt 3000 f R ∧ deriv f R = s * (R⁻¹ * deriv g 1) := by
  rw [funext e]
  have ha := hR.ne'
  rw [← inv_mul_cancel₀ ha] at hg
  constructor
  · est
  · rw [(variation _ R 1).to_deriv.deriv, fderiv_eq_smul_deriv, smul_eq_mul]
    simp [ha]

private lemma adjusted_at {e : Exterior} {Y R : ℝ} (hR : 0 < R) {v t : ℝ → ℝ}
    (ev : ∀ r, corrected e Y r = R⁻¹ * v (R⁻¹*r)) (et : ∀ r, e.T r = R * t (R⁻¹*r))
    (hv : CAt 3000 v 1) (ht : CAt 3000 t 1)
    (h1 : v 1 ∈ Icc 1 3) (h2 : 0.5 < t 1)
    (h3 : deriv v 1 < 0) (h4 : 0 < deriv t 1) : Adjusted e Y R := by
  have hi := inv_pos.mpr hR
  obtain ⟨hV, dv⟩ := unscale hR ev hv
  obtain ⟨hT, dt⟩ := unscale hR et ht
  refine ⟨hV, ?_, ?_, hT, ?_, ?_⟩
  · rwa [ev, inv_mul_cancel₀ hR.ne', mul_inv_cancel_left₀ hR.ne']
  · price only [hi, h3, dv]
  · rw [et, inv_mul_cancel₀ hR.ne']; price +defeq only [hR, h2]
  · rw [dt]; exact mul_pos hR (mul_pos hi h4)

lemma adjusted {e : Exterior} (h : e.Benchmark) {Y : ℝ} (hY : Y ∈ Ioo 0 0.5) :
    ∀ᶠ R in atTop, Adjusted e Y R := by
  refine eventually_of_follows fun R hR => ?_
  have hv := corrected_cv h Y hR cv_const one_pos
  have ht := (h.coords hR cv_const one_pos).2
  have dx := (hv.fderiv_cv (by enat_omega)).clm_apply (cv_const (a := 1))
  have dy := (ht.fderiv_cv (by enat_omega)).clm_apply (cv_const (a := 1))
  have ex : fderiv ℝ (fun t => (2-2*Y)/t) (1 : ℝ) 1 < 0 := by
    rw [(variation _ (1:ℝ) 1 (by est; exact one_ne_zero)).velocity]
    price +defeq only [hY]
  have ey : 0 < fderiv ℝ id (1 : ℝ) 1 := by simp
  evt [hR.ev (eventually_gt_atTop 0), hv.uc 3000 le_rfl, ht.uc 3000 le_rfl,
    hv.val.ev (eventually_mem_set.mpr (Icc_mem_nhds (a := (1:ℝ)) (b := 3)
      (by price +defeq only [hY]) (by price +defeq only [hY]))),
    ht.val.ev (lt_mem_nhds (show (0.5:ℝ) < 1 by price only)),
    dx.ev (gt_mem_nhds ex), dy.ev (lt_mem_nhds ey)] with hr hv ht h1 h2 h3 h4
  refine adjusted_at hr (fun r => ?_) (fun r => ?_) hv ht h1 h2 h3 h4
  · rw [mul_inv_cancel_left₀ hr.ne', inv_mul_cancel_left₀ hr.ne']
  · rw [mul_inv_cancel_left₀ hr.ne', mul_div_cancel₀ _ hr.ne']

lemma Port.exists_canvas (P : Port) :
    ∀ᶠ Y in 𝓝[>] 0, ∃ C : Canvas, C.toPort = P ∧ C.Y = Y := by
  filter_upwards [Ioo_mem_nhdsGT (show 0 < P.d/10 by price [P.pos])] with Y hY
  obtain ⟨R, hr⟩ := eventually_atTop.1 (adjusted P.ready.toBenchmark (Y := Y) (by price [P.small]))
  obtain ⟨L, hL, hl, hL'⟩ := ((eventually_gt_atTop (100:ℝ)).and
    ((eventually_ge_atTop R).and (eventually_gt_atTop (3*P.e.start/P.d)))).exists
  exact ⟨⟨P, Y, hY, L, hL, (div_lt_iff₀ (by price)).mpr ((div_lt_iff₀' P.pos).mp hL'),
    fun h => hr _ (hl.trans h)⟩, rfl, rfl⟩

namespace Scene

variable (P : Scene)

/-! ### Tail and gate formulas; continuation to post -/

section

variable {x : X 4}

lemma pull_congr {f g : X 4 → X 4} (e : f =ᶠ[𝓝 x] g) (G : GField) :
    pullMetric f G =ᶠ[𝓝 x] pullMetric g G :=
  e.eventually_nhds.mono (fun _ h => pullMetric_congr h rfl)

/-- Pure graph map to DN. -/
def outer (x : X 4) := X.cons (-rad x * P.V (x 0, rad x)) (X.tail x)

namespace Pre

variable {P} (h : P.Pre x)
include h

lemma far_eq (hs : P.S (x 0, P.lift x) < -P.ε) :
    P.far =ᶠ[𝓝 x] P.outer := by
  have hl := h.lift_reg
  have hp := h.root.pos
  filter_upwards [(near (fun y => P.S (y 0, P.lift y)) x).eventually (gt_mem_nhds hs),
    h.lift_near] with y hs he
  have hd : P.V (y 0, rad y) = 1 - P.lift y 0 := sub_eq_zero.mp (P.D_zero he hs)
  rw [outer, hd, neg_mul, ← mul_neg, neg_sub, mul_comm]
  rfl

lemma pure_dn (hs : P.S (x 0, P.lift x) < -P.ε) :
    P.metric =ᶠ[𝓝 x] pullMetric P.far P.g :=
  h.right (h.root.pure_z hs).le

lemma tail_pure (hr : P.d ≤ w x) : P.S (x 0, P.lift x) < -P.ε := by
  by_contra! hs
  exact (h.root.viable hs).thin.not_ge hr

lemma tail_outer (hr : P.d ≤ w x) :
    P.metric =ᶠ[𝓝 x] pullMetric P.outer P.g :=
  (h.pure_dn (h.tail_pure hr)).trans (pull_congr (h.far_eq (h.tail_pure hr)) _)

lemma gate (hl : 0.75 < x 0) :
    P.metric =ᶠ[𝓝 x] pullMetric (RefBox.bypass P.Y P.Y) P.g := by
  have hs : P.S (x 0, P.lift x) < -P.ε := by
    by_contra! hs
    price +defeq only [hl, Root.early hs]
  refine (h.pure_dn hs).trans (pull_congr ((h.far_eq hs).trans ?_) _)
  filter_upwards [(near (fun y => y 0) x).eventually (lt_mem_nhds hl),
    continuous_rad.continuousAt.eventually (lt_mem_nhds (Port.pre_pos h.pre))] with y hy hr
  rw [outer, RefBox.bypass, P.V_gate hy.le, neg_mul, mul_div_cancel₀ _ hr.ne']
  congr 1
  price +defeq only

end Pre

/-- Properties needed even slightly post-horizon. -/
structure Post (x : X 4) : Prop where
  good : TemporalAt 2000 P.metric x
  gate : x 0 = 1 → P.metric =ᶠ[𝓝 x] pullMetric (RefBox.bypass P.Y P.Y) P.g

lemma Pre.post_near {P} (h : Pre P x) : ∀ᶠ y in 𝓝 x, P.Post y := by
  suffices ∀ᶠ y in 𝓝 x, y 0 = 1 → P.metric =ᶠ[𝓝 y] pullMetric (RefBox.bypass P.Y P.Y) P.g by
    filter_upwards [h.good.eventually (by simp), this] with _ h j
    exact ⟨h, j⟩
  by_cases he : x 0 = 1
  · exact (h.gate (by price)).eventually_nhds.mono (fun _ h _ => h)
  exact ((near (fun y => y 0) x).eventually (eventually_ne_nhds he)).mono
    (fun _ h he => (h he).elim)

lemma post : ∃ a ∈ Ioo 0 P.ε, ∀ x, x 0 ∈ P.window → 1 - a ≤ rad x → P.Post x := by
  have e : ∀ᶠ a in 𝓝 (0:ℝ), ∀ x ∈ {x : X 4 | x 0 ∈ P.window ∧ w x ∈ Icc (-0.5) 0},
      1 - a ≤ rad x → P.Post x := by
    apply uniform_guard (A := fun a x => 1 - a ≤ rad x)
    · exact compact_rect isCompact_Icc isCompact_Icc
    · exact isClosed_le (continuous_const.sub continuous_fst)
        (continuous_rad.comp continuous_snd)
    intro x hx h
    have hp : P.Pre x := ⟨hx.1, sub_nonneg.mpr (by simpa using h)⟩
    exact (continuousAt_snd (p := ((0:ℝ), x))).eventually hp.post_near
  obtain ⟨a, ha, h⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT P.ε_bounds.1)).and
    (e.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨a, ha, fun x hx hr => ?_⟩
  rcases le_total (w x) 0 with hw | hw
  · exact h x ⟨hx, by unfold w; price [P.ε_bounds], hw⟩ hr
  exact (Pre.post_near ⟨hx, hw⟩).self_of_nhds

end

/-! ### The metric at infinity -/

open Canvas (ζ)

/-- Limiting and actual zoomed outer graph maps. -/
def frame (p : ℝ × X 4) : X 4 :=
  X.cons (-(ζ (p.2 0) * p.1 + P.Y * (2-p.2 0))) (X.tail p.2)

def edge (x : X 4) := P.frame (2 - 2*P.Y, x)
def render (D : ℝ) (x : X 4) := X.cons (P.outer (zoom D x) 0) (X.tail x)

lemma render_tail {D : ℝ} (hD : 0 < D) {x : X 4} (hr : 4*P.L < D*rad x) :
    P.render D x = P.frame (rad x * (D * corrected P.e P.Y (D * rad x)), x) := by
  have hp : D * rad x ≠ 0 := (lt_trans (by price only [P.big]) hr).ne'
  simp only [render, outer, Mid.zoom_rad _ _ hD, zoom_zero, X.cons_zero, frame]
  rw [P.V_tail _ hr.le, neg_mul, mul_add, mul_div_cancel₀ _ hp, mul_left_comm,
    mul_comm D, mul_assoc]

lemma render_cv {D : ℋ ℝ} {x : ℋ (X 4)} {p} (hD : Tendsto @D curU atTop)
    (hx : Cv x p) (hr : 0 < rad p) :
    CvJet 3000 (P.render D) x P.edge p := by
  have hj := CvJet.fixed (k := 3000) (rad_cAt hr) hx
  have ht := hj.mul ((corrected_cv P.ready.toBenchmark P.Y hD hj.val hr).comp hj)
  refine ((ht.prodMk (.id hx)).smooth (g₀ := P.frame) (by unfold frame; est)).congr ?_ ?_
  · evt [Follows.ev hD (eventually_gt_atTop 0),
      Follows.ev (hD.atTop_mul_pos hr hj.val) (eventually_gt_atTop (4*P.L))] with hd hr
    exact ((continuousAt_const.mul continuous_rad.continuousAt).eventually
      (lt_mem_nhds hr)).mono (fun _ h => P.render_tail hd h)
  filter_upwards [continuous_rad.continuousAt.eventually (lt_mem_nhds hr)] with y hy
  rw [edge, Function.comp_apply, Function.comp_apply, mul_div_cancel₀ _ hy.ne']

lemma edge_bounds {p : X 4} (hw : p 0 ∈ P.window) : P.edge p 0 ∈ Ioo (-6) 0 := by
  simp only [edge, frame, X.cons_zero]
  price +defeq only [P.gate, P.small, P.window_bounds hw, Canvas.ζ_mem (p 0)]

lemma edge_tangent (p : X 4) : ∃ a > 0, ∀ v : X 4, (jac P.edge p).mv v =
    X.cons (a * v 0) (X.tail v) := by
  refine ⟨P.Y - deriv ζ (p 0)*(2-2*P.Y), ?_, fun v => ?_⟩
  · price only [P.gate, P.small, Canvas.ζ_deriv (p 0)]
  rw [jac_mv]
  unfold edge frame
  generalize 2 - 2*P.Y = c
  rw [(variation _ p v).velocity]
  congr 1
  rw [fderiv_eq_smul_deriv, smul_eq_mul]
  price +defeq only

lemma edge_temporal (p : X 4) {g : Mat 4} (h : Temporal g) :
    Temporal (g.pull (jac P.edge p)) := by
  obtain ⟨a, ha, he⟩ := P.edge_tangent p
  apply Mid.Timely.temporal _ h
  refine ⟨det_of_kernel (fun v hv => ?_), a, ha, fun v => congrFun (he v) 0⟩
  rw [← jac_mv, he] at hv
  have ht : a * v 0 = 0 := congrFun hv 0
  exact X.ext_tail ((mul_eq_zero.mp ht).resolve_left ha.ne') (by rw [← hv, X.tail_cons])

lemma commutes (D : ℝ) : P.outer ∘ zoom D = zoom D ∘ P.render D := by
  funext x
  simp only [Function.comp_apply, render, outer, zoom_tail, zoom_cons, X.cons_zero]

/-- Near points in the zoomed tail the scaled metric is a pull
through render, using the pinching of station activity near w = 0. -/
lemma scaled_tail {D : ℝ} {x : X 4} (hD : 0 < D) (hw : x 0 ∈ P.window)
    (hr : 2 < D*rad x) :
    scaled D P.metric =ᶠ[𝓝 x] pullMetric (P.render D) (Opt.phys (pullMetric (zoom D) P.e.h)) := by
  rw [phys_zoom hD]
  have hz : P.d ≤ w (zoom D x) := by rw [w, Mid.zoom_rad _ _ hD]; price [P.small]
  have hp : P.Pre (zoom D x) := ⟨hw, P.pos.le.trans hz⟩
  refine (Mid.scaled_congr (hp.tail_outer hz)).trans ?_
  filter_upwards [(zoom_diff D x).continuousAt.eventually
    (continuous_rad.continuousAt.eventually (lt_mem_nhds (Port.pre_pos hp.pre)))] with y hy
  have ho : CAt 1 P.outer (zoom D y) := by unfold outer; est
  have hf : DifferentiableAt ℝ (P.render D) y := by unfold render; est [zoom_slice_reg D y]
  rw [scaled, scaled, pullMetric_smul, Pi.smul_apply, Pi.smul_apply,
    ← pullMetric_comp _ ho.diff1 (zoom_diff ..), P.commutes, pullMetric_comp _ (zoom_diff ..) hf]
  rfl

/-- As D → ∞, take an ultralimit through this formula; in parallel
propagate symbol bounds for the scaled metric and use positivity
of the limiting time change to get temporal limiting metrics. -/
lemma scale_cv {D : ℋ ℝ} {x : ℋ (X 4)} {p}
    (hD : Tendsto @D curU atTop) (hx : Cv x p) (hw : p 0 ∈ Ioo (-P.ε) (1+P.ε)) (hr : 0 < rad p) :
    OB 1020 (scaled D P.metric) x 1 ∧ ∃ g₀, Cv (scaled D P.metric x) g₀ ∧ Temporal g₀ := by
  have hf := P.render_cv hD hx hr
  have hj : CvJet 1020 (jac (P.render D)) x (jac P.edge) p := by
    refine .pi fun i => .pi fun j => (hf.pd j (by enat_omega)).apply i
  obtain ⟨ht, ht'⟩ := P.edge_bounds (Ioo_subset_Icc_self hw)
  have he : ret (P.edge p) < 0 := by
    rw [ret, edge, frame, X.tail_cons, neg_lt_zero]; exact hr
  have hy : 0 < uncY (P.edge p) := div_pos_of_neg_of_neg ht' he
  obtain ⟨hb, g, hc, hg⟩ := P.ready.tail hD hf.val he
    ((hf.val.post (continuous_apply 0).continuousAt).ev
      (eventually_mem_set.mpr (Icc_mem_nhds ht ht')))
  have hl : 1020 ≤ (3000:ℕ∞) := by enat_omega
  -- Uniform symbol bounds on the triple (render, zoomed DN metric
  -- evaluated there, render Jacobian). read/triple limit gives the metric limit.
  have hs := (hf.sym.lower hl).prodMk
    (((hb.comp hf.sym.drift.fits_one).lower hl).prodMk hj.sym)
  let read (q : X 4 × Mat 4 × Mat 4) :=
    Mat.pull (((uncY q.1)⁻¹ ^ 2) • q.2.1) q.2.2
  have hr' : CAt 1020 read (P.edge p, g, jac P.edge p) := by
    unfold read
    est
    exact hy.ne'
  have hz := hf.val.prodMk_nhds (hc.prodMk_nhds hj.val)
  have eq : Ev (scaled D P.metric =ᶠ[𝓝 x]
      pullMetric (P.render D) (Opt.phys (pullMetric (zoom D) P.e.h))) := by
    have hh := hD.atTop_mul_pos hr (hx.post continuous_rad.continuousAt)
    evt [Follows.ev hD (eventually_gt_atTop 0), (hx.post (continuous_apply 0).continuousAt).ev
      (eventually_mem_set.mpr (Icc_mem_nhds hw.1 hw.2)),
      Follows.ev hh (eventually_gt_atTop 2)] with hd hw hr
    exact P.scaled_tail hd hw hr
  exact ⟨(hs.drift.post_smooth_cv hz hr').congr eq, _,
    (Cv.post hz hr'.continuousAt).congr_ev (eq.mono (fun h => h.self_of_nhds.symm)),
    P.edge_temporal p (Oriented.smul (hg.temporal hy) (pow_pos (inv_pos.mpr hy) _))⟩

lemma box : ∃ a, (RefBox.mk P.metric a).Valid ∧
    (RefBox.mk P.metric a).Enters P.Y P.e.h := by
  obtain ⟨a, ha, h⟩ := P.post
  let B : RefBox := ⟨P.metric, a⟩
  have hs : B.time ⊆ Ioo (-P.ε) (1+P.ε) :=
    Ioo_subset_Ioo (neg_le_neg ha.2.le) (by dsimp [B]; price)
  have hw : B.time ⊆ P.window := hs.trans Ioo_subset_Icc_self
  have hb (p) (hp : p ∈ B.domain) : P.Post p := h _ (hw hp.1) hp.2.le
  refine ⟨a, ⟨⟨ha.1, show a < 1 by price [P.ε_bounds]⟩,
    fun p hp => ((hb p hp).good.of_le (by enat_omega)).smooth,
    fun p hp => (hb p hp).good.temporal,
    fun p hp hr => Pre.vac ⟨hw hp.1, sub_nonneg.mpr hr⟩,
    fun p hp hr => Pre.null ⟨hw hp.1, sub_nonneg.mpr hr.ge⟩ hr,
    fun _ hd _ _ hp ht hr => P.scale_cv hd hp (hs ht) hr⟩,
    P.Y, P.gate.1, fun x hx => (hb _ ⟨?_, ?_⟩).gate rfl⟩
  · exact (show 1 ∈ Ioo (-a) (1+a) by price)
  · rwa [rad, X.tail_cons]

end Scene
end

/-!
## The fold marking

Take an early enough echo for the launch. The rounded launch fold,
through an extra collar beyond radius 1, is a piece of μ=0.
Assign its marking using the radial expansion in the plain station
map; then continue by increasing functions to match the AF tail.
Show that the piece on the station hits the graph, including locally
through the horizon point of the fold.
-/

section

open Set Filter Topology Cyl

open scoped Station Port Canvas Scene

/-- The final choices: offset N an echo multiple, to place
the normalized early geometry exactly. σ the echo length factor. -/
structure Story extends Scene where
  σ : ℝ
  σ_pos : 0 < σ
  horizon (x) : m.H (echo .outer N x) = m.H x
  matchPair (s x) : m.phys s (echo s N x) = σ^2 • m.phys s x

lemma Canvas.exists_story (P : Canvas) : ∃ S : Story, S.toCanvas = P := by
  obtain ⟨c, hc⟩ := eventually_atTop.mp (P.farBack.and (eventually_gt_atTop (10-P.tCut)))
  obtain ⟨n, hn⟩ := exists_int_gt (c / P.m.L)
  obtain ⟨hf, he⟩ := hc _ ((div_lt_iff₀ P.dss.pos).mp hn).le
  refine ⟨⟨⟨P, n*P.m.L, by price, hf⟩, Real.exp (-P.m.c * (n*P.m.L)), Real.exp_pos _,
    (P.dss.horPeriodic.int_mul n).echo _, ?_⟩, rfl⟩
  intro s x
  rw [← Real.exp_nat_mul]
  rw [show (↑(2:ℕ) : ℝ) * _ = -2 * P.m.c * (n*P.m.L) by price +defeq only]
  exact (P.dss.scale.int_mul n).phys_echo ((P.dss.periodic s).int_mul n) x

namespace Story

variable (P : Story) {z : X 3}

def E := EarlySlab.ofModel P.m P.σ

/-- Launch radius (on launch leg). -/
def R (z : X 3) := 0.47 + Fold.s z

/-- Launch radius limit, so the station clock is in its
identity range through here and both station times still work. -/
def limit := 1.25 - P.toStation.b

lemma limit_range : P.limit ∈ Ioo 1 1.01 := by unfold limit; price [P.cuts]

/-- Open range of fold coordinates through which we do the linking. -/
def Link (z : X 3) := -0.9 < Fold.s z ∧ R z < P.limit

/-- Time to aim for in the intermediate coordinates of Box.
The spatial coordinates will be given by the marking. -/
def aimZ (z : X 3) := Fold.t z - (P.tCut+P.N)
def old (z : X 3) := pt (Fold.t z - P.N) (1.5-Fold.r z) (ang z)
def depth (z : X 3) := P.q (P.old z)

lemma round_r (z : X 3) : Fold.r z = 2 * Fold.t z - 0.47 - Fold.s z := by
  have h := Fold.t_tau z
  rw [Fold.r0] at h
  unfold Fold.r
  price

lemma head_t (hs : Fold.s z < -0.005) : Fold.t z = 0.47 :=
  Fold.t_eq.mpr hs.le

lemma head_r (hs : Fold.s z < -0.005) : Fold.r z = 0.47 - Fold.s z := by
  rw [round_r, head_t hs]
  price

lemma edge_gap (n : X 3) :
    P.E.sEdge n = P.m.H (X.cons 0.47 n) - 1.03 := by
  change (0.47:ℝ) - (1.5-P.m.H (X.cons 0.47 n)) = _
  price

lemma edge_range (n : X 3) : P.E.sEdge n ∈ Ioo (-0.79) (-0.77) := by
  rw [P.edge_gap]
  price [P.H_bounds (X.cons 0.47 n)]

lemma face_lower (hf : z ∈ P.E.face) : -0.9 < Fold.s z :=
  ((by price : (-0.9:ℝ) ≤ -0.79).trans_lt (P.edge_range _).1).trans_le hf

lemma face_pos (hf : z ∈ P.E.face) : 0 < len z :=
  Fold.len_pos_of_s (by price [P.face_lower hf])

attribute [local est] Fold.s_reg Fold.t_reg Fold.tau_reg Fold.r_reg

@[scoped est] lemma R_C (hp : 0 < len z) : CAt ⊤ R z := by unfold R; est

@[scoped est] lemma aimZ_C (hp : 0 < len z) : CAt ⊤ P.aimZ z := by unfold aimZ; est

@[scoped est] lemma old_C (hp : 0 < len z) : CAt ⊤ P.old z := by
  unfold old; est
  exact len_pos.mp hp

@[scoped est] lemma depth_C (hp : 0 < len z) : CAt 200000 P.depth z := by unfold depth; est

namespace Link

variable {P} (h : P.Link z)
include h

lemma pos : 0 < len z := Fold.len_pos_of_s (by price [h.1])
lemma unit : len (ang z) = 1 := len_ang (len_pos.mp h.pos)

lemma near : ∀ᶠ u in 𝓝 z, P.Link u :=
  (Fold.continuous_s.continuousAt.eventually (lt_mem_nhds h.1)).and
    ((R_C h.pos).continuousAt.eventually (gt_mem_nhds h.2))

lemma stage (hs : -0.005 ≤ Fold.s z) : Fold.r z < P.limit := by
  rcases le_total (Fold.s z) Fold.width with hs' | hs'
  · rw [round_r, Fold.t, Fold.r0]
    price only [hs, P.limit_range, show Fold.ramp (Fold.s z) ≤ 0.005 from Fold.ramp_le_width hs']
  · rw [Fold.r, Fold.tau_eq_zero.mpr hs', add_zero, Fold.t, Fold.ramp_eq_self.mpr hs']
    exact h.2

lemma range : Fold.r z ∈ Ico 0.47 1.37 := by
  refine ⟨Fold.r_ge _, ?_⟩
  rcases lt_or_ge (Fold.s z) (-0.005) with hs | hs
  · price [head_r hs, h.1]
  · price [h.stage hs, P.limit_range]

lemma height : P.aimZ z ∈ Ioo P.start (-8) := by
  have hr := h.range
  rw [Fold.r] at hr
  unfold Scene.start aimZ
  price [show 0.47 ≤ Fold.t z from Fold.t_ge z, Fold.tau_nonneg z, P.early]

lemma rad_old : rad (P.old z) = 1.5 - Fold.r z := rad_pt (by price [h.range]) h.unit

lemma dir_old : Opt.dir (P.old z) = ang z := dir_pt (by price [h.range]) h.unit

lemma rim (hr : Fold.r z ≤ P.limit) :
    P.depth z = 1.25 - Fold.r z ∧ P.toStation.b ≤ P.depth z := by
  rw [depth, P.q_rim (by price [h.rad_old, P.limit_range]), h.rad_old]
  unfold limit at hr
  price

lemma head_gap (hs : Fold.s z < -0.005) :
    gap P.m.H (P.old z) = Fold.s z - P.E.sEdge (ang z) := by
  rw [gap, h.rad_old, P.null.radial (P.old z)]
  change _ - P.m.H (X.cons (Fold.t z - P.N) (Opt.dir _)) = _
  rw [h.dir_old, P.edge_gap, head_t hs, head_r hs]
  have e : echo .outer P.N (X.cons 0.47 (ang z)) = X.cons (0.47-P.N) (ang z) := by
    rw [echo, ← X.cons_add, add_zero, sub_eq_add_neg]
  rw [← e, P.horizon]
  price

lemma nonneg (hf : z ∈ P.E.face) : 0 ≤ P.depth z := by
  rcases lt_or_ge (Fold.s z) (-0.005) with hs | hs
  · rw [depth, P.q_ge, h.head_gap hs]
    exact sub_nonneg.mpr hf
  · price [h.rim (h.stage hs).le, P.cuts]

lemma edge (he : P.E.sEdge (ang z) = Fold.s z) : P.depth z = 0 := by
  rw [depth, P.q_zero, h.head_gap (by price [P.edge_range (ang z)]), he, sub_self]

/-- The desired placement hits the zero station-clock level:
through the rounding this is the fold identity, earlier it is
the constant-time branch of the minimum. -/
lemma clock : P.μ (Fold.t z, P.depth z) = 0 := by
  rcases le_or_gt (-0.005) (Fold.s z) with hs | hs
  · obtain ⟨e, hb⟩ := h.rim (h.stage hs).le
    rw [P.μ_pos_eq _ (by price [P.cuts]), P.Z_eq hb, e, sub_sub_cancel, Fold.r, add_sub_cancel_left]
    exact Fold.height_t_tau z
  have hd : P.depth z ≤ 0.775 := by
    unfold depth
    by_contra! hd
    have hr : 0.24 ≤ P.q (P.old z) := (le_trans (by price) hd.le)
    price only [P.rad_eq hr, hd, h.rad_old, head_r hs, hs]
  rw [head_t hs, Station.μ]
  dsimp only
  split
  · rename_i hp
    refine (Fold.height_eq_left.mpr ?_).trans (sub_self _)
    rw [Fold.r0, Fold.width]; price [P.Z_lower hp]
  · exact sub_self _

lemma thin : P.depth z ≤ 0.79 := P.q_safe (t := Fold.t z) (by price only [h.clock])

end Link

/-! ### Radial speeds -/

lemma len_velocity (hp : 0 < len z) :
    Moves len z (ang z) (len z) 1 :=
  ⟨differentiableAt_len (len_pos.mp hp), rfl, by
    rw [fderiv_len_ang (len_pos.mp hp), ← len_sq_dot, len_ang (len_pos.mp hp), one_pow]⟩

lemma ang_velocity (hp : 0 < len z) :
    Moves ang z (ang z) (ang z) 0 := by
  have hn := len_pos.mp hp
  refine ⟨by est, rfl, ?_⟩
  rw [fderiv_ang hn, tanPart, ← len_sq_dot, len_ang hn, one_pow, one_smul, sub_self, smul_zero]

lemma s_velocity (hp : 0 < len z) : Moves Fold.s z (ang z) (Fold.s z) 1 :=
  ((len_velocity hp).sub (.const _ _ 2)).change rfl (sub_zero _)

lemma R_velocity (hp : 0 < len z) : Moves R z (ang z) (R z) 1 :=
  ((Moves.const _ _ 0.47).add (s_velocity hp)).change rfl (zero_add _)

lemma t_nonneg (hp : 0 < len z) : 0 ≤ fderiv ℝ Fold.t z (ang z) := by
  have hv := s_velocity hp
  unfold Fold.t
  rw [(variation _ z (ang z)).velocity, zero_add, one_mul]
  exact (Fold.deriv_ramp_mem _).1

namespace Link

variable {P} (h : P.Link z)
include h

lemma slope_head (hf : z ∈ P.E.face) (hs : Fold.s z < -0.005) :
    0 < fderiv ℝ P.depth z (ang z) := by
  have hv := s_velocity h.pos
  have ha := ang_velocity h.pos
  have e : P.old =ᶠ[𝓝 z] fun y =>
      pt (0.47-P.N) (1.5-(0.47-Fold.s y)) (ang y) := by
    filter_upwards [Fold.continuous_s.continuousAt.eventually (gt_mem_nhds hs)] with y hy
    rw [old, head_r hy, head_t hy]
  have hp := h.pos
  have d := variation_eq e (ang z)
  unfold depth
  rw [(variation _ z (ang z)).velocity, d, smul_zero, zero_add, sub_sub_cancel, one_smul]
  have hm : X.cons 0 (ang z) = radial (P.old z) := by rw [← h.dir_old]; rfl
  rw [hm]
  exact P.q_slope (h.nonneg hf)

/-- Sign needed for increasing marking radius. Before rounding,
depth itself increases since t is constant. Otherwise, the formula
for depth as a function of fold t and s; C is large. -/
lemma speed (hf : z ∈ P.E.face) :
    0 < fderiv ℝ P.depth z (ang z) + P.depth z * P.C * fderiv ℝ Fold.t z (ang z) := by
  have hp := h.pos
  have ht := t_nonneg hp
  rcases lt_or_ge (Fold.s z) (-0.005) with hs | hs
  · exact add_pos_of_pos_of_nonneg (h.slope_head hf hs)
      (mul_nonneg (mul_nonneg (h.nonneg hf) (by price [P.C_gt])) ht)
  have hr := h.stage hs
  have hv := s_velocity hp
  have e : P.depth =ᶠ[𝓝 z] fun y => 1.25 - (2 * Fold.t y - 0.47 - Fold.s y) := by
    filter_upwards [h.near, (Fold.r_reg hp).continuousAt.eventually (gt_mem_nhds hr)]
      with y hy hry
    rw [(hy.rim hry.le).1, round_r]
  have hd : 0.24 ≤ P.depth z := by price [(h.rim hr.le).2, P.cuts]
  have hk : 2 ≤ P.depth z * P.C := by price only [hd, P.C_gt]
  have d := variation_eq e (ang z)
  rw [d]
  price +defeq only [mul_le_mul_of_nonneg_right hk ht]

end Link

/-- Initial marking, by solving for radius in the plain station chart. -/
def first (z : X 3) := 1 + P.depth z / P.plain (P.aimZ z)

/-- Properties to maintain while continuing the marking. -/
structure Increases (f : X 3 → ℝ) (z : X 3) : Prop where
  reg : CAt 3000 f z
  ge : 1 ≤ f z
  slope : 0 < fderiv ℝ f z (ang z)

lemma Link.first {P} (h : Link P z) (hf : z ∈ P.E.face) : Increases P.first z := by
  have hp : 0 < len z := h.pos
  have hh := P.plain_pos (P.aimZ z)
  constructor
  · unfold Story.first; est; exact hh.ne'
  · exact le_add_of_nonneg_right (div_nonneg (h.nonneg hf) hh.le)
  · unfold Story.first aimZ
    rw [(variation _ z (ang z) (by est; exact hh.ne')).velocity, zero_add, sub_zero]
    refine div_pos ?_ (sq_pos_of_pos hh)
    unfold aimZ at hh
    price +defeq only [hh, h.speed hf]

def pivot := (P.limit + 1)/2
def finish := (P.limit + P.pivot)/2

lemma pivot_range : 1 < P.pivot ∧ P.pivot < P.finish ∧ P.finish < P.limit := by
  unfold finish pivot; price [P.limit_range]

lemma Link.first_le {P} (h : Link P z) : P.first z ≤ 2 := by
  have hl := P.plain_large (show P.aimZ z ≤ 1 by price [h.height])
  rw [Story.first, ← le_sub_iff_add_le', div_le_iff₀ (P.plain_pos _)]
  price only [P.pos, P.small, hl, h.thin]

/-- Read the tail marking early by lofting. This one is much
larger in the transition, so can blend in while preserving monotonicity. -/
def distant (z : X 3) := P.e.T (P.loft (R z))

/-- Marking radius on the whole fold. -/
def W (z : X 3) := P.first z + step P.pivot P.finish (R z) * (P.distant z - P.first z)

lemma distant_inc (hp : 0 < len z) : Increases P.distant z ∧ 2 ≤ P.distant z := by
  have hl := P.loft_large (R := R z) (by unfold R Fold.s; price)
  have hb : 2 ≤ P.distant z := (le_trans (by price [P.big]) (P.tail hl).T_bound)
  have ht := (P.tail hl).T_reg
  refine ⟨⟨?_, one_le_two.trans hb, ?_⟩, hb⟩
  · unfold distant; est
  · have hv := R_velocity hp
    unfold distant
    rw [(variation _ z (ang z)).velocity, fderiv_eq_smul_deriv, smul_eq_mul]
    exact mul_pos (P.loft_deriv _) (P.tail hl).T_deriv

lemma W_first (h : R z ≤ P.pivot) : P.W z = P.first z := by
  rw [W, step_zero P.pivot_range.2.1 h, zero_mul, add_zero]

lemma W_distant (h : P.finish ≤ R z) : P.W z = P.distant z := by
  rw [W, step_one P.pivot_range.2.1 h, one_mul, add_sub_cancel]

lemma W_tail (h : 4*P.L ≤ R z) : P.W z = P.e.T (R z) := by
  rw [P.W_distant (by price [P.limit_range, P.pivot_range, P.big]), distant, P.loft_far h]

lemma link (hf : z ∈ P.E.face) (hr : R z ≤ P.finish) : P.Link z :=
  ⟨P.face_lower hf, hr.trans_lt P.pivot_range.2.2⟩

lemma W_edge (hf : z ∈ P.E.face) (he : P.E.sEdge (ang z) = Fold.s z) :
    P.W z = 1 := by
  have h := P.pivot_range
  have hr : R z ≤ P.pivot := by unfold R; price [P.edge_range (ang z)]
  rw [P.W_first hr, first, (P.link hf (hr.trans h.2.1.le)).edge he, zero_div, add_zero]

lemma W_inc (hf : z ∈ P.E.face) : Increases P.W z := by
  have hp : 0 < len z := P.face_pos hf
  have hv := R_velocity hp
  obtain ⟨⟨hd, h1, h2⟩, hm⟩ := P.distant_inc hp
  rcases lt_or_ge P.finish (R z) with h | h
  · have e : P.W =ᶠ[𝓝 z] P.distant :=
      ((near R z).eventually (lt_mem_nhds h)).mono (fun _ h => P.W_distant h.le)
    exact ⟨hd.congr_of_eventuallyEq e, e.self_of_nhds.symm ▸ h1, by rwa [e.fderiv_eq]⟩
  have ha := P.link hf h
  obtain ⟨hg, hg1, hg2⟩ := ha.first hf
  have hz := sub_nonneg.mpr (ha.first_le.trans hm)
  have hs := step_nonneg P.pivot P.finish (R z)
  constructor
  · unfold W; est
  · exact hg1.trans (le_add_of_nonneg_right (mul_nonneg hs hz))
  · unfold W
    rw [(variation _ z (ang z)).velocity, one_mul, ← add_assoc]
    apply add_pos_of_pos_of_nonneg _ (mul_nonneg (step_deriv P.pivot_range.2.1 _) hz)
    rcases hs.eq_or_lt with h | h <;>
      price +defeq only [h, hg2, h2, step_le P.pivot P.finish (R z)]

lemma goodMark : RefBox.GoodMark P.E P.W := by
  refine ⟨fun z hf => (P.W_inc hf).reg.lower (by enat_omega), fun _ => P.W_edge,
    fun z hf => (P.W_inc hf).slope, ?_⟩
  intro D hd z p hx hp
  have hj : CvJet 3000 (fun y => len y - 1.53 / D) z len p := by
    have hr : CAt 3000 len p := contDiffAt_len (len_pos.mp hp)
    simpa only [sub_zero] using
      (CvJet.fixed hr hx).sub (.const (hd.const_div_atTop 1.53))
  have hb := (P.ready.coords hd hj.val hp).2.comp (f := fun y => len y - 1.53/D) hj
  refine (hb.lower (by enat_omega)).congr ?_ EventuallyEq.rfl
  evt [Follows.ev hd (eventually_gt_atTop 0), Follows.ev (hd.atTop_mul_pos hp hj.val)
    (eventually_gt_atTop (4*P.L))] with hd hr
  filter_upwards [(continuousAt_const.mul
    (continuous_len.continuousAt.sub continuousAt_const)).eventually
      (lt_mem_nhds hr)] with y hy
  have e : R (D • y) = D * (len y - 1.53 / D) := by
    rw [R, Fold.s, len_smul, abs_of_pos hd, mul_sub, mul_div_cancel₀ _ hd.ne']; price only
  rw [P.W_tail (e.symm ▸ hy.le), e]; rfl

/-! ### Hitting the graph -/

/-- Parametrization into the initial box surface. -/
def seed := RefBox.seed P.W

lemma seed_rad (hf : z ∈ P.E.face) : rad (P.seed z) = P.W z :=
  rad_pt (zero_le_one.trans (P.W_inc hf).ge) (len_ang (len_pos.mp (P.face_pos hf)))

lemma zero_win : 0 ∈ P.window := by unfold Scene.window; price [P.ε_bounds]

lemma seed_pre (hf : z ∈ P.E.face) : P.Pre (P.seed z) :=
  ⟨P.zero_win, by rw [w, P.seed_rad hf]; exact sub_nonneg.mpr (P.W_inc hf).ge⟩

lemma mark_reg (hf : z ∈ P.E.face) : CAt 3000 (RefBox.mark P.W) z := by
  unfold RefBox.mark; est [(P.W_inc hf).reg]
  exact len_pos.mp (P.face_pos hf)

@[scoped est] lemma seed_C (hf : z ∈ P.E.face) : CAt 3000 P.seed z := by
  unfold seed RefBox.seed; est [P.mark_reg hf]

def aim (z : X 3) := X.cons (P.aimZ z) (X.tail (P.seed z))

lemma aim_eq (z : X 3) : P.aim z = pt (P.aimZ z) (P.W z) (ang z) := by
  rw [aim, seed, RefBox.seed, X.tail_cons]; rfl

lemma Link.aim_hits {P} (h : Link P z) (hr : R z ≤ P.pivot) (hw : 0.5 ≤ P.W z) :
    P.F (P.seed z, P.aimZ z) = 0 ∧
    P.chart (P.aim z) = P.point (P.old z 0, P.q (P.old z), Opt.dir (P.old z)) := by
  have hp : 0 < P.W z := by price
  have rad_eq : rad (P.aim z) = P.W z := by rw [P.aim_eq, rad_pt hp.le h.unit]
  have low : P.aim z 0 ≤ -1 := by rw [aim, X.cons_zero]; price only [h.height]
  have plain := P.plain_back low
  have ht : P.T (P.aim z) = Fold.t z - P.N := by
    rw [plain.time, aim, X.cons_zero, aimZ]; price only
  have hv : P.Rho (P.aim z) = P.depth z := by
    rw [Port.Rho, plain.amplitude, w, rad_eq, P.W_first hr, Story.first,
      add_sub_cancel_left, aim, X.cons_zero, div_mul_cancel₀ _ (P.plain_pos _).ne']
  constructor
  · change P.H (0, P.aim z) = 0
    have hd := P.D_low P.zero_win (hw.trans_eq rad_eq.symm)
      (by price +defeq only [low, P.small])
    rw [Scene.H, Scene.S, Port.clock, hv, ht, sub_add_cancel, h.clock, squeeze_zero,
      sub_zero, Fillet.blend_left P.ε_bounds.1 (by rw [sub_zero]; exact hd.le)]
  · rw [Port.chart, ht, hv, plain.angle (rad_eq.symm ▸ hp), P.aim_eq, dir_pt hp h.unit, h.dir_old]
    rfl

/-- On the first part of the marking, even as a germ, st takes the
seed to the prescribed fold in station coordinates. -/
lemma hits (hf : z ∈ P.E.face) (hr : R z < P.pivot) :
    P.st ∘ P.seed =ᶠ[𝓝 z] P.old ∧ P.lift (P.seed z) 0 ≤ -4*P.d := by
  have h := P.link hf (hr.trans P.pivot_range.2.1).le
  have hp := h.pos
  have hw : 0.5 < P.W z := lt_of_lt_of_le (by price) (P.W_inc hf).ge
  have hz := (h.aim_hits hr.le hw.le).1
  have cap := (P.seed_pre hf).solved.captures _ h.height.1.le hz
  constructor
  · filter_upwards [(near (fun u => (P.seed u, P.aimZ u)) z).eventually cap,
      (near P.old z).eventually (P.point_near (h.nonneg hf)),
      h.near, (near R z).eventually (gt_mem_nhds hr),
      (P.W_inc hf).reg.continuousAt.eventually (lt_mem_nhds hw)]
      with u ec ep h hr hw
    obtain ⟨hs, he⟩ := h.aim_hits hr.le hw.le
    have hu : P.lift (P.seed u) = P.aim u := by
      rw [aim, Scene.lift, show P.solve (P.seed u) = P.aimZ u from ec hs]
    rw [Function.comp_apply, Scene.st, Function.comp_apply, hu, he, ep]
  · rw [Scene.lift, X.cons_zero, show P.solve (P.seed z) = P.aimZ z from cap.self_of_nhds hz]
    price only [h.height, P.small]

end Story
end

/-!
## Reference data

The short launch in the early metric and long launch in the box.
They agree on a collar since both see the same station. Likewise
the data through the whole early arc of the fold. The long launch
identifies with the AF slice in the tail.
-/

open Set Filter Topology Cyl

open scoped Station Port Canvas Scene Story

variable {x : X 3} {p : X 4}

/-! ### Slice calculus -/

variable {k l : ℕ∞}

/-- A good spacelike slice in a vacuum metric, with k derivatives
in reserve above C² for the latter. -/
structure Slice (k : ℕ∞) (g : GField) (f : X 3 → X 4) (x : X 3) : Prop where
  reg : CAt (k+2+1) f x
  good : TemporalAt (k+2) g (f x)
  vac : ric g (f x) = 0
  pos : (pullMetric f g x).PosDef

structure DataAt (k : ℕ∞) (d : CData (X 3)) (x : X 3) : Prop where
  reg : CAt k d.eval x
  pos : (d.1 x).PosDef
  symm : (d.2 x).Symm
  constraints : ConstraintsAt 0 d.1 d.2 x

variable {g : GField} {f : X 3 → X 4}

lemma DataAt.lower {d : CData (X 3)} (h : DataAt k d x) (hle : l ≤ k) : DataAt l d x :=
  ⟨h.reg.lower hle, h.pos, h.symm, h.constraints⟩

lemma DataAt.congr {d d' : CData (X 3)} (h : DataAt k d x)
    (e : d'.eval =ᶠ[𝓝 x] d.eval) : DataAt k d' x :=
  ⟨h.reg.congr_of_eventuallyEq e,
    (show d'.1 x = d.1 x from congrArg Prod.fst e.self_of_nhds).symm ▸ h.pos,
    (show d'.2 x = d.2 x from congrArg Prod.snd e.self_of_nhds).symm ▸ h.symm,
    h.constraints.congr (e.mono fun _ => congrArg Prod.fst) (e.mono fun _ => congrArg Prod.snd)⟩

lemma Slice.data (h : Slice k g f x) : DataAt k (induced f g) x := by
  obtain ⟨h1, h2⟩ := induced_reg (τ := fun _ => dtCov) (k := k)
    (by est [h.reg]) (h.good.of_le (by enat_omega)).metricAt h.good.temporal
      continuousAt_const h.pos
  exact ⟨(h1.lower (by enat_omega)).prodMk h2, h.pos,
    induced_symm _ (by est [h.reg]) (h.good.of_le (by enat_omega)).metricAt,
    induced_constraints (by est [h.reg]) (h.good.of_le (by enat_omega)).metricAt
      h.good.temporal continuousAt_const h.pos (by rw [zero_smul, h.vac])⟩

lemma Slice.cons (hg : TemporalAt (k+2) g (X.cons 0 x))
    (hv : ric g (X.cons 0 x) = 0) : Slice k g (X.cons 0) x :=
  ⟨by est, hg, hv, by rw [pullMetric_cons]; exact hg.temporal.slice_posDef⟩

lemma Slice.comp {φ : X 3 → X 3} (h : Slice k g f (φ x)) (hφ : CAt (k+2+1) φ x)
    (hd : (jac φ x).det ≠ 0) : Slice k g (f ∘ φ) x := by
  refine ⟨h.reg.chain hφ, h.good, h.vac, ?_⟩
  rw [pullMetric_comp _ (by est [h.reg]) (by est)]
  exact h.pos.pull hd

/-- A view identifying also the source metric g (even as a germ). -/
structure Shows (k : ℕ∞) (F : X 4 → X 4) (G g : GField) (τ p : X 4) : Prop
    extends View k F G τ p where
  agree : g =ᶠ[𝓝 p] pullMetric F G

namespace Shows

variable {G : GField} {F : X 4 → X 4}

lemma oriented {τ} (h : Shows k F G g τ p) : Oriented (g p) τ := by
  rw [h.agree.self_of_nhds]
  exact h.pull_oriented.oriented h.isTime

lemma pos {τ} (h : Shows k F G g τ (f x)) (hf : CAt 2 f x) :
    (pullMetric f g x).PosDef ↔ (pullMetric (F ∘ f) G x).PosDef := by
  rw [pullMetric_comp _ (by est [h.reg]) (by est), pullMetric, h.agree.self_of_nhds]
  rfl

lemma induced_eq {τ : X 4 → X 4} (h : Shows k F G g (τ (f x)) (f x)) (hf : CAt 2 f x)
    (hp : (pullMetric f g x).PosDef) :
    (induced f g τ).eval x = (induced (F ∘ f) G).eval x := by
  symm
  refine induced_postcomp (by est [h.reg]) hf (h.target.of_le (by enat_omega)).metricAt
    h.oriented h.target.temporal h.agree.symm (fun v => ?_) hp
  rw [h.agree.self_of_nhds]
  exact fun hv => future_pull.mp ((h.pull_oriented.future_iff h.isTime).mpr hv)

/-- Comparing induced data on two slices through their maps to a
common target. It suffices to know one is spacelike. -/
lemma compare {g' : GField} {τ : X 4 → X 4} {f' : X 3 → X 4} {F' : X 4 → X 4}
    (h : Shows k F G g (τ (f x)) (f x)) (hf : CAt 2 f x)
    (h' : Shows l F' G g' dtCov (f' x)) (hs : Slice l g' f' x)
    (he : F ∘ f =ᶠ[𝓝 x] F' ∘ f') :
    (induced f g τ).eval x = (induced f' g').eval x := by
  have eq : (induced (F ∘ f) G).eval x = (induced (F' ∘ f') G).eval x :=
    induced_congr he .rfl rfl
  have hr : CAt 2 f' x := by est [hs.reg]
  have hp := (h'.pos hr).mp hs.pos
  have ep : pullMetric (F ∘ f) G x = _ := congrArg Prod.fst eq
  exact (h.induced_eq hf ((h.pos hf).mpr (ep.symm ▸ hp))).trans
    (eq.trans (induced_eq h' hr hs.pos).symm)

end Shows

/-! ### Early to station -/

namespace Story

variable (P : Story)

/-- From early coordinates (including collar beyond radius 1) to station. -/
def back := echo .outer P.N ∘ cross .inner

lemma back_time (p : X 4) : P.back p 0 = rad p - p 0 - P.N := by
  rw [back, Function.comp_apply, echo_time, cross_time, Side.sign, one_mul]; rfl

lemma back_rad (hr : rad p ∈ Ioo 0 1.5) : rad (P.back p) = 1.5-rad p := by
  rw [back, Function.comp_apply, rad_echo, rad_cross hr]

lemma jac_back : jac P.back p = jac (cross .inner) p := by
  rw [jac_eq, jac_eq]
  unfold back Function.comp echo
  rw [fderiv_add_const]

lemma back_C {k : ℕ∞} (hp : 0 < rad p) : CAt k P.back p :=
  (cross_cAt hp).add contDiffAt_const

lemma pair_echo (s : Side) (p : X 4) : P.m.phys s (echo s P.N p) = P.E.pair s p := P.matchPair s p

lemma back_cross (hr : rad p ∈ Ioo 0 1.5) :
    cross .outer (P.back p) = echo .inner P.N p := by
  rw [back, Function.comp_apply, cross_echo]
  exact congrArg _ (cross_cross (s := .inner) hr)

lemma back_agree (hr : rad p ∈ Ioo 0 1.5) :
    P.E.g p = pullMetric P.back P.G p := by
  have hb := P.back_rad hr
  rw [pullMetric, EarlySlab.g]
  split
  swap
  · rw [P.G_outer (by price), jac_back, back, Function.comp_apply, pair_echo]; rfl
  rw [P.G_inner (by price), pullMetric, P.back_cross hr, pair_echo, ← Mat.pull_mm,
    ← jac_comp ((cross_cAt (by price)).diff1) ((P.back_C hr.1).diff1)]
  have e : cross .outer ∘ P.back =ᶠ[𝓝 p] echo .inner P.N :=
    (continuous_rad.continuousAt.eventually (isOpen_Ioo.eventually_mem hr)).mono
      (fun _ => P.back_cross)
  have eq : jac (cross .outer ∘ P.back) p = jac id p := by
    rw [jac_eq, jac_eq, e.fderiv_eq]
    unfold echo
    rw [fderiv_add_const]; rfl
  rw [eq, jac_id, Mat.pull_one]

/-- The back view of the station, allowing either orientation:
further out use dt-station directly; through the limit, dt-early
is oriented too by the two-clock property. -/
lemma shows_back (hr : rad p ∈ Ico 0.45 1.5) (τ : X 4)
    (ht : τ = jac (cross .inner) p 0 ∨ (rad p ≤ P.limit ∧ τ = dtCov)) :
    Shows P.J P.back P.G P.E.g τ p := by
  have hu : rad p ∈ Ioo 0 1.5 := by price
  have hb := P.back_rad hu
  have hg := P.G_good (show rad (P.back p) ≤ 1.05 by price)
  have hd : (jac P.back p).det ≠ 0 := by rw [P.jac_back]; exact cross_det hu
  refine ⟨⟨P.back_C hu.1, hd, hg.of_le (by enat_omega), ?_⟩,
    (continuous_rad.continuousAt.eventually (isOpen_Ioo.eventually_mem hu)).mono
      (fun _ => P.back_agree)⟩
  intro v hv hn'
  rcases ht with rfl | ⟨hl, rfl⟩
  · rw [← P.jac_back]
    change 0 < (jac P.back p).mv v 0
    rw [jac_mv, ← dtCov_dot (fderiv ℝ P.back p v)]
    exact hg.temporal.dot_pos hv hn'
  have hm : rad (P.back p) ∈ Icc P.lo 1.05 := by
    unfold limit Station.b Station.a at hl; price [P.lo_bounds]
  have hx : 0 < rad (P.back p) := by price
  have hk : CAt 1 P.back p := P.back_C hu.1
  have e : (fun y => 1.5 - rad (P.back y) - P.back y 0 - P.N) =ᶠ[𝓝 p] fun y => y 0 := by
    filter_upwards [continuous_rad.continuousAt.eventually (isOpen_Ioo.eventually_mem hu)] with _ h
    rw [P.back_rad h, P.back_time]; price only
  have d := variation_eq e v
  rw [dtCov_dot, ← d]
  rw [sub_zero, sub_pos, zero_sub, ← (rad_moves hx _).velocity]
  exact P.G_speed hm hv hn'

lemma shows_early (hr : rad p ∈ Ico 0.45 1.5) :
    Shows P.J P.back P.G P.E.g (EarlySlab.orient p) p := by
  apply P.shows_back hr
  unfold EarlySlab.orient
  split
  · exact .inr ⟨by price [P.limit_range], rfl⟩
  · exact .inl rfl

lemma inner_agree (hr : rad p ≤ 1) : P.E.g p = P.E.pair .inner p := by
  unfold EarlySlab.g
  split
  · rfl
  · have ha := P.phys_good.agree_side .inner (show p ∈ over from over_mem.mpr (by price))
    change Mat.pull (P.σ^2 • P.m.phys .outer _) _ = P.σ^2 • P.m.phys .inner p
    rw [Mat.smul_pull, ha]; rfl

lemma inner_near (hr : rad p < 1) : P.E.g =ᶠ[𝓝 p] P.E.pair .inner :=
  (continuous_rad.continuousAt.eventually (gt_mem_nhds hr)).mono (fun _ h => P.inner_agree h.le)

lemma inner_good (hr : rad p ≤ 1) :
    TemporalAt ((P.J:ℕ∞)+2) (P.E.pair .inner) p :=
  ((P.phys_good.good .inner _ hr).of_le (by enat_omega)).smul contDiffAt_const (pow_pos P.σ_pos 2)

lemma inner_vac (hr : rad p ≤ 1) : ric (P.E.pair .inner) p = 0 := by
  change ric (P.σ^2 • P.m.phys .inner) p = 0
  rw [ric_smul (pow_ne_zero _ P.σ_pos.ne')]
  exact P.dss.vacuum .inner _ hr (fun e => by cases e)

lemma short_ok (hr : rad p ≤ P.limit) :
    TemporalAt ((P.J:ℕ∞)+2) P.E.g p ∧ ric P.E.g p = 0 := by
  rcases lt_or_ge (rad p) 1 with hl | hl
  · exact ⟨(P.inner_good hl.le).congr (P.inner_near hl),
      vac_congr (P.inner_near hl) (P.inner_vac hl.le)⟩
  have hs := P.shows_back (p := p) (by price [P.limit_range]) dtCov (.inr ⟨hr, rfl⟩)
  have hb := P.back_rad (p := p) (by price [P.limit_range])
  exact ⟨hs.good.congr hs.agree, vac_congr hs.agree (hs.vac
    (P.G_vac (by price) (by unfold gap; price [P.limit_range, P.H_bounds (P.back p)])))⟩

/-! ### The seed slice -/

variable {z : X 3}

lemma seed_slice (hf : z ∈ P.E.face) : Slice 1998 P.metric P.seed z := by
  have hp := P.seed_pre hf
  have hw := P.W_inc hf
  exact (Slice.cons (k := 1998) hp.good hp.vac).comp
    ((P.mark_reg hf).lower (by enat_omega))
    (Mid.mark_det (hw.reg.lower (by enat_omega)) (zero_lt_one.trans_le hw.ge)
      (len_pos.mp (P.face_pos hf)) hw.slope)

lemma shows_seed (hf : z ∈ P.E.face) (hr : R z < P.pivot) :
    Shows 1998 P.st P.G P.metric dtCov (P.seed z) := by
  have hp := P.seed_pre hf
  have hs := (P.hits hf hr).2
  exact ⟨hp.st_view (hs.trans P.overlap), hp.left hs⟩

lemma back_old (hp : 0 < len z) : P.back (Fold.early z) = P.old z := by
  rw [back, Function.comp_apply, cross,
    show Cyl.r .inner (Fold.early z) - _ = _ from Fold.t_early hp,
    Fold.rad_early hp, Fold.early, X.tail_cons,
    smul_smul, div_mul_cancel₀ _ (Fold.r_pos _).ne']
  rw [echo, ← X.cons_add, add_zero, ← sub_eq_add_neg]
  rfl

lemma fold_hit (hf : z ∈ P.E.face) (hr : R z < P.pivot) :
    P.back ∘ Fold.early =ᶠ[𝓝 z] P.st ∘ P.seed :=
  EventuallyEq.trans ((continuous_len.continuousAt.eventually
    (lt_mem_nhds (P.face_pos hf))).mono (fun _ => P.back_old)) (P.hits hf hr).1.symm

/-- Station and box data match on the initial part of the marking,
through the rounding and onto the launch leg. -/
lemma fold_data (hf : z ∈ P.E.face) (hs : Fold.s z ≤ 0.01) :
    P.E.foldData.eval z = (induced P.seed P.metric).eval z := by
  have hp := P.face_pos hf
  have hr : R z < P.pivot := by unfold R; price [P.pivot_range]
  have h := P.link hf (hr.trans P.pivot_range.2.1).le
  have ha := P.shows_early (p := Fold.early z) (by rw [Fold.rad_early hp]; price [h.range])
  exact Shows.compare (τ := EarlySlab.orient) ha ((Fold.early_reg hp).lower le_top)
    (P.shows_seed hf hr) (P.seed_slice hf) (P.fold_hit hf hr)

/-! ### Launch -/

/-- Placing a launch point in the box via the marking. -/
def deck := P.seed ∘ Fold.fold
def long := induced P.deck P.metric
def short := induced (X.cons 0) P.E.g

lemma R_fold (hp : 0 < len x) : R (Fold.fold x) = len x := by
  rw [R, Fold.s_fold hp, Fold.r0, add_sub_cancel]

lemma face_fold (hp : 0 < len x) : Fold.fold x ∈ P.E.face := by
  apply le_trans (P.edge_range _).2.le
  rw [Fold.s_fold hp, Fold.r0]; price

lemma deck_slice (hp : 0 < len x) : Slice 1998 P.metric P.deck x :=
  (P.seed_slice (P.face_fold hp)).comp ((Fold.fold_reg hp).lower le_top) (Fold.det_fold hp)

lemma short_slice (hr : len x ≤ P.limit) : Slice P.J P.E.g (X.cons 0) x := by
  obtain ⟨hg, hv⟩ := P.short_ok (p := X.cons 0 x) (by rwa [rad, X.tail_cons])
  exact Slice.cons hg hv

/-- Through the collar the deck mapping hits exactly the launch
as seen in the station; use the comparison as before the rounding,
now with early orientation dt. -/
lemma launch_agree (hx : len x ∈ Ioo 0.475 P.pivot) :
    P.short.eval x = P.long.eval x := by
  have hp : 0 < len x := by price
  have hf := P.face_fold hp
  have hr : R (Fold.fold x) < P.pivot := by rw [R_fold hp]; exact hx.2
  have hx' : rad (X.cons 0 x) ∈ Icc 0.45 P.limit := by
    rw [rad, X.tail_cons]; price [P.pivot_range]
  have ha := P.shows_back (p := X.cons 0 x) (by price [P.limit_range]) dtCov (.inr ⟨hx'.2, rfl⟩)
  refine Shows.compare (τ := fun _ => dtCov) ha (by est)
    (P.shows_seed hf hr) (P.deck_slice hp) ?_
  filter_upwards [(Fold.fold_reg hp).continuousAt.eventually (P.fold_hit hf hr),
    continuous_len.continuousAt.eventually (lt_mem_nhds hx.1)] with y e hy
  have h : 0 < len y := by price
  have hs : Fold.width ≤ Fold.s (Fold.fold y) := by
    rw [Fold.s_fold h, Fold.r0, Fold.width]; price
  rw [Function.comp_apply, Fold.early_eq hs, Fold.launch_fold h] at e
  exact e

lemma often_shell {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hp : 0 < len x)
    (hr : len x ∈ Icc a b) : ∃ᶠ y in 𝓝 x, len y ∈ Ioo a b := by
  have hf : ∃ᶠ r in 𝓝 (len x), r ∈ Ioo a b :=
    mem_closure_iff_frequently.mp (by rwa [closure_Ioo hab.ne])
  have hc : Tendsto (fun r : ℝ => r • ang x) (𝓝 (len x)) (𝓝 x) := by
    have he : ContinuousAt (fun r : ℝ => r • ang x) (len x) :=
      continuousAt_id.smul continuousAt_const
    rwa [ContinuousAt, len_smul_ang] at he
  intro hn
  apply hf
  filter_upwards [hc.eventually hn] with r h hr
  apply h
  rwa [Fold.len_radial (ha.trans hr.1.le) hp]

lemma launch_closed (hx : len x ∈ Icc 0.475 P.pivot) :
    P.short.eval x = P.long.eval x := by
  have hp : 0 < len x := by price
  exact tendsto_nhds_unique_of_frequently_eq
    (P.short_slice (x := x) (by price [P.pivot_range])).data.reg.continuousAt
    (P.deck_slice hp).data.reg.continuousAt
    ((often_shell (by price) (by price [P.pivot_range]) hp hx).mono (fun _ => P.launch_agree))

lemma short_inner (hx : len x ≤ 1) : P.short.eval x = P.E.data.eval x := by
  have eq (y : X 3) (hy : len y < 1) : P.short.eval y = P.E.data.eval y :=
    induced_congr .rfl (P.inner_near (by rwa [rad, X.tail_cons])) rfl
  rcases hx.lt_or_eq with h | h
  · exact eq x h
  have hr : rad (X.cons 0 x) ≤ 1 := by rwa [rad, X.tail_cons]
  exact tendsto_nhds_unique_of_frequently_eq
    (P.short_slice (by price [P.limit_range])).data.reg.continuousAt
    (Slice.cons (P.inner_good hr) (P.inner_vac hr)).data.reg.continuousAt
    ((often_shell le_rfl zero_lt_one (by price) (by price)).mono (fun _ h => eq _ h.2))

/-- Physical launch datum. -/
def v : AFData :=
  let f (y : X 3) := if len y < 1 then P.short.eval y else P.long.eval y
  ⟨(fun y => (f y).1, fun y => (f y).2), P.e.mass⟩

lemma v_short (hx : len x ≤ P.pivot) : P.v.data.eval x = P.short.eval x := by
  change (if len x < 1 then _ else _) = _
  split
  · rfl
  · exact (P.launch_closed (by price)).symm

lemma v_long (hx : 0.475 ≤ len x) : P.v.data.eval x = P.long.eval x := by
  change (if len x < 1 then _ else _) = _
  split
  · exact P.launch_closed (by price [P.pivot_range])
  · rfl

lemma v_inner : EqOn P.v.data.eval P.E.data.eval (Cyl.ball 1) := by
  intro x hx
  change len x ≤ 1 at hx
  exact (P.v_short (hx.trans P.pivot_range.1.le)).trans (P.short_inner hx)

lemma marked (a : ℝ) : (RefBox.mk P.metric a).Marked P.E P.v P.W := by
  refine ⟨P.goodMark, fun _ => P.fold_data, ?_⟩
  intro z hf hs
  rw [Fold.width] at hs
  have hl : -Fold.r0 < Fold.s z := by rw [Fold.r0]; price
  have hx := P.deck_slice (Fold.launch_pos hl)
  have h : P.deck ∘ Fold.launch =ᶠ[𝓝 z] P.seed := by
    filter_upwards [Fold.continuous_s.continuousAt.eventually (lt_mem_nhds hl)] with _ hs
    rw [deck, Function.comp_apply, Function.comp_apply, Fold.fold_launch hs]
  have ha := induced_precomp (τ := fun _ => dtCov)
    ((Fold.launch_reg (P.face_pos hf)).lower le_top) (Fold.det_launch hl)
    (hx.reg.lower (by enat_omega)) (hx.good.of_le (by enat_omega)).metricAt
    hx.good.temporal hx.pos
  exact (CData.pull_congr (P.v_long (by rw [Fold.len_launch hl.le, Fold.r0]; price))).trans
    (ha.symm.trans (induced_congr h .rfl rfl))

/-! ### Tail -/

lemma shows_far (hp : P.Pre p) (hr : P.d ≤ w p) :
    Shows 1998 P.far P.g P.metric dtCov p := by
  have hs := hp.tail_pure hr
  exact ⟨hp.far_view (P.overlap.trans (hp.root.pure_z hs).le), hp.pure_dn hs⟩

lemma at_tail (hr : 8*P.L < len x) :
    P.d ≤ w (P.deck x) ∧ P.outer (P.deck x) = P.e.slice x := by
  have hp : 0 < len x := by price [P.big]
  have hb := (P.tail (show P.L ≤ len x by price [P.big])).T_bound
  have e : P.deck x = pt 0 (P.e.T (len x)) (ang x) := by
    rw [deck, Function.comp_apply, seed, RefBox.seed, RefBox.mark, P.W_tail, R_fold hp,
      Fold.fold, ang_smul, ang_of_mem (len_ang (len_pos.mp hp))]
    · rfl
    · rw [Fold.r0]; price
    · rw [R_fold hp]; price [P.big]
  rw [e, w, Scene.outer, rad_pt (by price) (len_ang (len_pos.mp hp)), pt_time,
    tail_pt, P.V_slice (by price [P.big]), Exterior.slice, projectBasic, neg_neg]
  exact ⟨by price [P.big, P.small], rfl⟩

/-- Even data match: in the tail the box sees the end and
the deck maps to prescribed points of the AF slice. -/
lemma v_far (hr : 8*P.L < len x) : P.v.data.eval x = P.e.data.eval x := by
  have hp : 0 < len x := by price [P.big]
  have hm := P.deck_slice hp
  have hs : P.Pre (P.deck x) := P.seed_pre (P.face_fold hp)
  have hb := (P.at_tail hr).1
  have e := (P.shows_far hs hb).induced_eq (τ := fun _ => dtCov)
    (hm.reg.lower (by enat_omega)) hm.pos
  rw [P.v_long (by price [P.big]), long, e]
  apply induced_congr _ .rfl rfl
  filter_upwards [hm.reg.continuousAt.eventually (hs.far_eq (hs.tail_pure hb)),
    continuous_len.continuousAt.eventually (lt_mem_nhds hr)] with y hy hr
  exact hy.trans (P.at_tail hr).2

/-! ### AF estimates -/

lemma v_collar (hx : len x < P.pivot) : DataAt P.J P.v.data x :=
  (P.short_slice (by price [P.pivot_range])).data.congr
    ((continuous_len.continuousAt.eventually (gt_mem_nhds hx)).mono
      (fun _ h => P.v_short h.le))

lemma v_ok (x : X 3) : DataAt 1998 P.v.data x := by
  rcases lt_or_ge (len x) P.pivot with h | h
  · have hi := P.high
    exact (P.v_collar h).lower (by enat_omega)
  · have hx : 0.475 < len x := by price [P.pivot_range]
    exact (P.deck_slice (by price)).data.congr
      ((continuous_len.continuousAt.eventually (lt_mem_nhds hx)).mono
        (fun _ h => P.v_long h.le))

lemma v_valid : P.v.Valid 1200 := by
  refine AFData.valid_of_end ?_ ?_ (fun x => (P.v_ok x).pos) (fun x => (P.v_ok x).symm)
    (fun x => (P.v_ok x).constraints) ?_
  · exact contDiff_iff_contDiffAt.mpr (fun x =>
      ((P.v_ok x).reg.lower (by enat_omega)).fst)
  · exact contDiff_iff_contDiffAt.mpr (fun x =>
      ((P.v_ok x).reg.lower (by enat_omega)).snd)
  intro D hd y hy
  obtain ⟨p, _, hc⟩ := exists_cv_mem (x := y) (isCompact_len_le 3 2) (hy.mono fun h => h.2)
  have hl : 1 / 2 ≤ len p := hc.mem_closed (isClosed_le continuous_const continuous_len)
    (hy.mono fun h => h.1)
  have hp : 0 < len p := by price only [hl]
  have ht : Tendsto @D curU atTop := tendsto_atTop.mpr hd
  have hb := P.ready.af ht hc hp
  simp only [← inv_pow] at hb
  have hd' := Follows.ev ht (eventually_gt_atTop 0)
  have eq : Ev (∀ᶠ z in 𝓝 y, P.v.data.eval (D • z) = P.e.data.eval (D • z)) := by
    have hm := ht.atTop_mul_pos hp (hc.post continuous_len.continuousAt)
    evt [hd', Follows.ev hm (eventually_gt_atTop (8*P.L))] with hD hy
    filter_upwards [(continuousAt_const.mul continuous_len.continuousAt).eventually
      (lt_mem_nhds hy)] with z hz
    exact P.v_far (by rwa [len_smul, abs_of_pos hD])
  constructor
  · refine (hb.fst.lower (by enat_omega)).congr ?_
    evt [eq]
    filter_upwards [eq] with z hz
    exact congrArg (fun d => d.1 - _) hz
  · have hq := (Gauge.Sym.const (Gauge.Dom.refl (a := D⁻¹))).smul hb.snd
    simp only [← pow_succ'] at hq
    refine (hq.lower (by enat_omega)).congr ?_
    evt [hd', eq]
    filter_upwards [eq] with z hz
    change _ = D⁻¹ • D • _
    rw [inv_smul_smul₀ hd'.ne']
    exact congrArg Prod.snd hz

lemma isRef : P.v.IsRef P.J := by
  obtain ⟨a, ha, ha'⟩ := exists_between P.pivot_range.1
  have hk : IsCompact (AFData.ball a) := isCompact_len_le 3 a
  have hr : COn P.J P.v.data.eval (AFData.ball a) := fun _ h =>
    (P.v_collar (lt_of_le_of_lt h ha')).reg
  exact ⟨P.v_valid, P.ready.mass_pos, a, ha,
    COn.hOn (fun x h => (hr x h).fst) hk,
    COn.hOn (fun x h => ((hr x h).lower (by enat_omega)).snd) hk⟩

end Story

/-- Middle reference output of a passage. -/
theorem Passage.output (P : Passage) :
    ∀ᶠ Y in 𝓝[>] 0, ∃ (s : ℝ) (_ : 0 < s) (v : AFData) (B : RefBox) (w : X 3 → ℝ),
      v.IsRef P.J ∧ EqOn v.data.eval (EarlySlab.ofModel P.m s).data.eval (Cyl.ball 1) ∧
        B.Valid ∧ B.Enters Y P.e.h ∧ B.Marked (EarlySlab.ofModel P.m s) v w := by
  obtain ⟨U, rfl⟩ := P.port
  filter_upwards [U.exists_canvas] with Y h
  obtain ⟨C, rfl, rfl⟩ := h
  obtain ⟨S, rfl⟩ := C.exists_story
  obtain ⟨a, hb, he⟩ := S.box
  exact ⟨_, S.σ_pos, _, _, _, S.isRef, S.v_inner, hb, he, S.marked a⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Ref
