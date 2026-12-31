module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Plus.Collar.Angle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoPath
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoReshape
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.LensCore

/-!
# Recognizing the last cut: launching the test rays; endpoint check; assembly

With the parallel-field limit, it suffices to propagate near-generator rays
up to any label < top. This is a compactness argument using the *angle*
observable from Angle.

Suppose launches converge to a pole with vanishing tilt. In a compact
tube around the corresponding pole trajectory (on a short interval in a
single edge chart), the angle stays small by a differential inequality, hence
tilt stays small too. Thus any limit of positions in the tube lies on the
face (height derivative tends to zero), tangent to it (vertical velocity
tends to zero), with the initial speed (speed derivative tends to zero).
The angular coordinates are then constant and Bondi time along this
generator has constant rate—in particular the limit is in the *interior* of
the tube. This yields existence and convergence on that interval via
ordinary continuation: no difficulty at height zero as log-height derivative
is bounded in the tube. We give a direct ultrafilter implementation, working
with variable stopping times and the mean value theorem for the observables
to avoid explicitly constructing a limiting curve.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Plus.Collar

set_option autoImplicit false

@[expose] public section

noncomputable section
section
open scoped VacuumCollapse.Extensions.Matrix RealArith

open Set Filter Asymptotics
open scoped Matrix Matrix.Norms.Elementwise ContDiff Topology
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

variable {N X : Mfd 4}

open Edge

variable {a : Collar N} {M B : Set N} {F : Sky N} {E : Edge a.h}
variable {θ : sph 2} {r u w b t : ℝ} {q p : Tangent N}

/-! ## Geometry on poles -/

/-- Pole as a function of the label. -/
abbrev mark (a : Collar N) (F : Sky N) (θ : sph 2) (b u : ℝ) :=
  a.pole (F.e (u, θ)) b

lemma lapse_base {x : N} (hx : x ∈ E.chart.source) :
    ContinuousAt (fun x => E.f (E.chart x)) x :=
  ((entryL (1 : Fin 4) 0).continuous.continuousAt.comp
    (E.cont.continuousAt (E.chart.open_target.mem_nhds (E.chart.map_source hx)))).comp
    (E.chart.continuousAt hx)

namespace Setting
variable (s : a.Setting M B F)
include s

lemma window (fit : F.Fitted a.g a.P a.D E) : a.Window E where
  toGood := s.good
  omega _ hx := s.omega.symm ▸ fit.Ω _ hx

lemma e_face (hu : u < F.top) : F.e (u, θ) ∈ a.face :=
  s.frame.e_mem (p := (u, θ)) hu

lemma mark_sky (hu : u < F.top) (hb : 0 < b) (θ : sph 2) :
    a.mark F θ b u ∈ a.sky :=
  ⟨(s.e_face hu).1, (s.good.future _ (s.e_face hu)).smul hb⟩

lemma cont_e (hu : u < F.top) (θ : sph 2) :
    ContinuousAt (fun u => F.e (u, θ)) u :=
  (s.frame.cd_e (u, θ) hu).continuousAt.tendsto.comp (tendsto_vertical (u, θ))

lemma cont_mark (hu : u < F.top) (θ : sph 2) (b : ℝ) :
    ContinuousAt (a.mark F θ b) u := by
  obtain ⟨E, hx, _, fit⟩ := s.ok.edge _ (s.e_face (θ := θ) hu)
  have hc := s.cont_e hu θ
  have he := (E.chart.continuousAt hx).tendsto.comp hc
  have hX := (E.cont_X.continuousAt (E.chart.open_target.mem_nhds
    (E.chart.map_source hx))).tendsto.comp he
  have hr := E.rules _ (E.chart.map_source hx)
  have ht := ((tendsto_const_nhds (x := b)).div ((lapse_base hx).tendsto.comp hc) hr.pos.ne').smul hX
  apply (Tangent.tendsto_iff_chart (Optical.one E) hx).mpr
  refine ⟨hc, ?_⟩
  change Tendsto _ _ (𝓝 (v E _))
  rw [mark, (s.window fit).pole_v (s.e_face hu).1 hx]
  refine ht.congr' ?_
  filter_upwards [gt_mem_nhds hu, hc (E.chart.open_source.mem_nhds hx)] with _ hu hx
    using ((s.window fit).pole_v (s.e_face hu).1 hx b).symm

variable (fit : F.Fitted a.g a.P a.D E)
include fit

lemma lapse_eq (hu : u < F.top) (hx : F.e (u, θ) ∈ E.chart.source) :
    F.lapse (u, θ) = E.f (E.chart (F.e (u, θ))) := by
  let q := a.mark F θ (F.lapse (u, θ)) u
  have vel : HasVelAt N (fun t => F.e (t, θ)) q.vec u :=
    (show F.generator (u, θ) = q.vec from s.generator hu) ▸ velocity_column (s.frame.cd_e (u, θ) hu)
  have hd := hasDerivAt_pi.mp (vel.chart (Optical.one E) hx) 0
  have h1 : v E q 0 = 1 := by
    refine hd.unique ((hasDerivAt_id u).congr_of_eventuallyEq ?_)
    filter_upwards [gt_mem_nhds hu, s.cont_e hu θ (E.chart.open_source.mem_nhds hx)] with t ht hx
    exact fit.u (t, θ) ht hx
  have h2 : speed E q = F.lapse (u, θ) := (s.window fit).pole_speed (s.e_face hu).1 hx _
  rw [speed, h1, mul_one] at h2
  exact h2.symm

lemma tendsto_lapse (hu : u < F.top) (hx : F.e (u, θ) ∈ E.chart.source) :
    Tendsto (fun v => F.lapse (v, θ)) (𝓝 u) (𝓝 (E.f (E.chart (F.e (u, θ))))) := by
  refine ((lapse_base hx).tendsto.comp (s.cont_e hu θ)).congr' ?_
  filter_upwards [gt_mem_nhds hu, s.cont_e hu θ (E.chart.open_source.mem_nhds hx)] with _ hv hx
    using (s.lapse_eq fit hv hx).symm

end Setting

lemma Window.polar [EdgeAPI] (e : a.Window E) (hq : q ∈ a.sky)
    (hx : q.base ∈ E.chart.source) (hy : a.y q = 0) (hd : a.dy q = 0)
    (hs : speed E q = b) :
    q = a.pole q.base b ∧ ∀ j ≠ (0 : Fin 4), v E q j = 0 := by
  have hz : z E q ∈ E.chart.target := E.chart.map_source hx
  obtain ⟨_, h⟩ := EdgeAPI.control E _ hz
  have hv1 : v E q 1 = 0 := (e.dy hx hq.1).symm.trans hd
  have hb := (h.self_of_nhds.causal (v := v E q) (hq.2.inChart (Optical.one E) hx).causal).2.2
  rw [screen, hv1, zero_smul, add_zero, neg_zero, mul_zero] at hb
  have hv : v E q = v E q 0 • E.X (z E q) :=
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hb (sq_nonneg _))))
  constructor
  · refine ext_vel (Optical.one E) hx rfl ?_
    rw [← v, e.pole_v hq.1 hx, ← hs, speed, mul_div_cancel_left₀ _ (lapse_pos hx).ne']
    exact hv
  · intro j hj
    rw [hv, (E.rules _ hz).X_zero ((e.y hx).symm.trans hy), Pi.smul_apply, U,
      Pi.single_eq_of_ne hj, smul_zero]

/-! ## Compact tubes -/

abbrev label {h : Lor N} (E : Edge h) (p : Tangent N) := z E p 0

lemma label_cont (hx : p.base ∈ E.chart.source) :
    ContinuousAt (label E) p :=
  tendsto_pi_nhds.mp (continuousAt_loc hx) 0

/-- The full tube also has a tilt bound, ≤1. -/
structure Tube (a : Collar N) (F : Sky N) where
  edge : Edge a.h
  fitted : F.Fitted a.g a.P a.D edge
  K : Set (Tangent N)
  compact : IsCompact K
  sky : K ⊆ a.sky
  source : ∀ ⦃p⦄, p ∈ K → p.base ∈ edge.chart.source
  top : ∀ ⦃p⦄, p ∈ K → label edge p < F.top
  C : ℝ
  bound : ∀ ⦃p⦄, p ∈ K → p ∈ a.rays → |a.tilt p| ≤ 1 → a.angleD edge p ≤ C * a.angle edge p

namespace Tube

variable (d : Tube a F)

def Inside (p) := p ∈ a.sky ∧ d.K ∈ 𝓝[a.sky] p

def Inset (p) := p ∈ d.K ∧ |a.tilt p| ≤ 1

def Safe (p) := d.Inside p ∧ |a.tilt p| < 1

variable {d} {l : Filter ℝ} {P : ℝ → Tangent N}

lemma Inside.mem (h : d.Inside p) : p ∈ d.K := mem_of_mem_nhdsWithin h.1 h.2

lemma Inside.ev (h : d.Inside p) (ht : Tendsto P l (𝓝 p)) (hm : ∀ᶠ i in l, P i ∈ a.sky) :
    ∀ᶠ i in l, d.Inside (P i) :=
  hm.and ((tendsto_nhdsWithin_iff.mpr ⟨ht, hm⟩).eventually (eventually_eventually_nhdsWithin.mpr h.2))

lemma Safe.inset (h : d.Safe p) : d.Inset p := ⟨h.1.mem, h.2.le⟩

lemma Inside.safe (h : d.Inside p) (ht : Tendsto P l (𝓝 p))
    (hm : ∀ᶠ i in l, P i ∈ a.sky) (ht' : Tendsto (a.tilt ∘ P) l (𝓝 t)) (hs : |t| < 1) :
    ∀ᶠ i in l, d.Safe (P i) :=
  (h.ev ht hm).and (ht'.abs.eventually (gt_mem_nhds hs))

end Tube

lemma Window.rate [EdgeAPI] (e : a.Window E) (hx : p.base ∈ E.chart.source) :
    ∃ C, ∀ᶠ q in 𝓝 p, q ∈ a.rays → |a.tilt q| ≤ 1 → a.angleD E q ≤ C * a.angle E q := by
  let l := 𝓝[{q | q ∈ a.rays ∧ |a.tilt q| ≤ 1}] p
  have ht : Tendsto id l (𝓝 p) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hm : ∀ᶠ q in l, q ∈ a.rays ∧ |a.tilt q| ≤ 1 := self_mem_nhdsWithin
  have hb : Est.Bd l a.tilt := by
    refine isBigO_iff.mpr ⟨1, ?_⟩
    simp only [norm_one, one_mul]
    exact hm.mono fun _ h => h.2
  obtain ⟨C, h⟩ := isBigO_iff.mp (e.angle_bound ht (hm.mono fun _ h => h.1) hx hb)
  use C
  filter_upwards [mem_nhdsWithin_iff_eventually.mp h, Tangent.continuous_base.continuousAt
    (E.chart.open_source.mem_nhds hx)] with q h hx hm ht
  have h' : |a.angleD E q| ≤ C * |a.angle E q| := h ⟨hm, ht⟩
  rw [abs_of_nonneg (e.angle_nonneg hm hx)] at h'
  exact (le_abs_self _).trans h'

lemma Setting.tube [EdgeAPI] (s : a.Setting M B F)
    (hu : u < F.top) (hb : 0 < b) (θ : sph 2) :
    ∃ d : Tube a F, ∀ᶠ r in 𝓝 u, d.Inside (a.mark F θ b r) := by
  let p := a.mark F θ b u
  have hp := s.mark_sky hu hb θ
  obtain ⟨E, hx, _, fit⟩ := s.ok.edge p.base (s.e_face hu)
  have ht : label E p < F.top := (fit.u (u, θ) hu hx).trans_lt hu
  obtain ⟨C, h⟩ := (s.window fit).rate hx
  have hev := (h.and ((label_cont hx).tendsto.eventually (gt_mem_nhds ht))).and
    (Tangent.continuous_base.continuousAt.tendsto.eventually (E.chart.open_source.eventually_mem hx))
  have := s.good.locCompact
  obtain ⟨K, hn, hc, hm, hk⟩ := compact_near (s.good.sky_closed_near hp)
    (mem_nhdsWithin_of_mem_nhds hev)
  let d : Tube a F := ⟨E, fit, K, hc, hm, fun _ h => (hk h).2,
    fun _ h => (hk h).1.2, C, fun _ h => (hk h).1.1⟩
  have hi : d.Inside p := ⟨hp, hn⟩
  exact ⟨d, hi.ev (s.cont_mark hu θ b)
    ((gt_mem_nhds hu).mono (fun _ h => s.mark_sky h hb θ))⟩

/-! ## Tube continuation and Gronwall -/

namespace Tube

variable {d : Tube a F}

/-- Life in the tube through time t. -/
structure Leg (d : Tube a F) (p : Tangent N) (t : ℝ) : Prop where
  ray : p ∈ a.rays
  nn : 0 ≤ t
  path : ∀ r ∈ Icc 0 t, a.live p r ∧ d.Inset (a.go p r)

lemma Leg.short (h : d.Leg p t) (hr : r ∈ Icc 0 t) : d.Leg p r :=
  ⟨h.ray, hr.1, fun _ hv => h.path _ ⟨hv.1, hv.2.trans hr.2⟩⟩

lemma Leg.live (h : d.Leg p t) : a.live p t := (h.path _ ⟨h.nn, le_rfl⟩).1
lemma Leg.inset (h : d.Leg p t) : d.Inset (a.go p t) := (h.path _ ⟨h.nn, le_rfl⟩).2

variable [Lor.GeoAPI]

lemma boot (h : a.Good) (ht : 0 ≤ t) (hp : p ∈ a.rays) (hi : d.Inset p)
    (step : ∀ r ≤ t, d.Leg p r → d.Safe (a.go p r)) : d.Leg p t := by
  let S := d.K ×ˢ Icc (-1 : ℝ) 1
  let f v := (a.go p v, a.tilt (a.go p v))
  have eq (v) : f v ∈ S ↔ d.Inset (a.go p v) := and_congr_right' abs_le.symm
  have hc v (hl : a.live p v) : ContinuousAt f v := by
    have he := h.tendsto_go hl tendsto_const_nhds tendsto_id
    exact he.prodMk_nhds ((h.cont_tilt hl.pos_mem).tendsto.comp he)
  have hb := h.bootstrap (K := S) (C := 1) (d.compact.prod isCompact_Icc) Prod.fst
    continuous_fst.continuousOn (fun _ h => (d.sky h.1).1) f hc (fun _ _ => rfl)
    (by
      intro v _ h
      have hv := ((eq _).mp h).2
      rwa [tilt, neg_div, abs_neg] at hv)
    (h.live_zero hp) (by rw [eq, go, Lor.flow_zero]; exact hi) t
  simp only [eq, uIcc_of_le ht] at hb
  refine ⟨hp, ht, hb ?_⟩
  intro r hr leg
  rw [uIcc_of_le hr.1] at leg
  have hs := step r hr.2 ⟨hp, hr.1, leg⟩
  have hl := (leg r ⟨hr.1, le_rfl⟩).1
  exact (hs.1.safe (P := a.go p) (hc r hl).fst
    ((hl.eventually_time h.regular).mono fun _ hl => h.rays_sky (h.go_mem hp hl))
    (hc r hl).snd hs.2).mono fun _ h => h.inset

omit [Lor.GeoAPI] in
private lemma gron {f f' : ℝ → ℝ} {C : ℝ} (ht : 0 ≤ t)
    (hd : ∀ r ∈ Icc 0 t, HasDerivAt f (f' r) r ∧ f' r ≤ C * f r) :
    f t ≤ f 0 * Real.exp (C * t) := by
  let g r := f r * Real.exp (-(C * r))
  let g' r := (f' r - C * f r) * Real.exp (-(C * r))
  obtain ⟨r, hr, he⟩ := mvt_le g g' ht (by
    intro r hr
    have h := (hd r hr).1.mul ((hasDerivAt_id' r).const_mul C).neg.exp
    rw [show g' r = f' r * Real.exp (-(C * r)) +
      f r * (Real.exp (-(C * r)) * -(C * 1)) by dsimp [g']; rarith]
    exact h)
  have hn : g t - g 0 ≤ 0 := by
    rw [he, sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (hd r hr).2) (Real.exp_pos _).le) ht
  simp only [g, mul_zero, Real.exp_zero, div_one, sub_nonpos,
    Real.exp_neg, ← div_eq_mul_inv] at hn
  exact (div_le_iff₀ (Real.exp_pos _)).mp hn

lemma Leg.angle [ConnectAPI] [CurvatureAPI] (h : d.Leg p t) (e : a.Window d.edge) :
    a.angle d.edge (a.go p t) ≤ a.angle d.edge p * Real.exp (d.C * t) := by
  have hd r (hr : r ∈ Icc 0 t) :=
    e.deriv_angle (h.path r hr).1 (d.source (h.path r hr).2.1)
  have hh := gron (f := fun r => a.angle d.edge (a.go p r))
    (f' := fun r => a.angleD d.edge (a.go p r)) h.nn
    (fun r hr => ⟨hd r hr, d.bound (h.path r hr).2.1
      (e.go_mem h.ray (h.path r hr).1) (h.path r hr).2.2⟩)
  rw [go, Lor.flow_zero] at hh
  exact hh

end Tube

/-! ## Tube traversal -/

structure Launch (a : Collar N) (P : ℝ → Tangent N) (l : Filter ℝ) (p : Tangent N) : Prop where
  rays : ∀ᶠ i in l, P i ∈ a.rays
  tendsto : Tendsto P l (𝓝 p)
  tilt : Tendsto (a.tilt ∘ P) l (𝓝 0)

def duration (F : Sky N) (θ : sph 2) (b u w : ℝ) :=
  (F.bondi (w, θ) - F.bondi (u, θ)) / b

lemma Setting.duration_nn (s : a.Setting M B F)
    (hu : u ≤ w) (hw : w < F.top) (hb : 0 < b) (θ : sph 2) :
    0 ≤ duration F θ b u w :=
  div_nonneg (sub_nonneg.mpr (s.frame.bondi_le hu hw θ)) hb.le

structure Run (M B : Set N) (d : Tube a F) (θ : sph 2) (b u w : ℝ)
    (f : Ultrafilter ℝ) (P : ℝ → Tangent N) : Prop where
  setting : a.Setting M B F
  hb : 0 < b
  order : u ≤ w
  hw : w < F.top
  inside : ∀ r ∈ Icc u w, d.Inside (a.mark F θ b r)
  start : a.Launch P f (a.mark F θ b u)

namespace Run
variable {d : Tube a F} {f : Ultrafilter ℝ} {P : ℝ → Tangent N}
variable (R : Run M B d θ b u w f P)
local notation "l" => (f : Filter ℝ)
local notation "E" => d.edge
local notation "T" => duration F θ b u w
local notation "m" => a.mark F θ b
include R

lemma window : a.Window E := R.setting.window d.fitted

lemma hu : u < F.top := R.order.trans_lt R.hw
lemma inside₀ : d.Inside (m u) := R.inside u ⟨le_rfl, R.order⟩
lemma K₀ : m u ∈ d.K := R.inside₀.mem
lemma source₀ : (m u).base ∈ d.edge.chart.source := d.source R.K₀

/-- An endpoint of partial traversal, with limiting time and position. -/
structure End (_R : Run M B d θ b u w f P) (τ : ℝ → ℝ) (t : ℝ) (q : Tangent N) : Prop where
  ev : ∀ᶠ i in l, τ i ≤ T ∧ d.Leg (P i) (τ i)
  time : Tendsto τ l (𝓝 t)
  pos : Tendsto (fun i => a.go (P i) (τ i)) l (𝓝 q)

variable {τ : ℝ → ℝ}

lemma extract (ev : ∀ᶠ i in l, τ i ≤ T ∧ d.Leg (P i) (τ i)) : ∃ t q, R.End τ t q := by
  obtain ⟨t, _, ht⟩ := compact_lim (K := Icc 0 T) isCompact_Icc (x := τ)
    (ev.mono fun _ h => ⟨h.2.nn, h.1⟩)
  obtain ⟨q, _, hq⟩ := compact_lim d.compact (x := fun i => a.go (P i) (τ i))
    (ev.mono fun _ h => h.2.inset.1)
  exact ⟨t, q, ev, ht, hq⟩

namespace End
variable {R}
variable (h : R.End τ t q)
include h

lemma range : t ∈ Icc 0 T :=
  isClosed_Icc.mem_of_tendsto h.time (h.ev.mono fun _ h => ⟨h.2.nn, h.1⟩)

lemma mem : q ∈ d.K :=
  d.compact.isClosed.mem_of_tendsto h.pos (h.ev.mono fun _ h => h.2.inset.1)

lemma source : q.base ∈ d.edge.chart.source := d.source h.mem
lemma sky : q ∈ a.sky := d.sky h.mem
lemma top : label E q < F.top := d.top h.mem

/-- Observable whose derivative has a common limit at arbitrary stopping times. -/
lemma displacement (H D : Tangent N → ℝ) (c : ℝ)
    (hc : ∀ p ∈ d.K, ContinuousAt H p)
    (hd : ∀ p r, d.Leg p r → HasDerivAt (fun s => H (a.go p s)) (D (a.go p r)) r)
    (hlim : ∀ ⦃τ' t' q'⦄, R.End τ' t' q' →
      Tendsto (fun i => D (a.go (P i) (τ' i))) l (𝓝 c)) :
    H q = H (m u) + c * t := by
  obtain ⟨σ, hs⟩ := choose_eventually (show ∀ᶠ i in l, ∃ s,
      (s ≤ T ∧ d.Leg (P i) s) ∧
      H (a.go (P i) (τ i)) = H (P i) + D (a.go (P i) s) * τ i from by
    filter_upwards [h.ev] with i hi
    obtain ⟨s, hs, he⟩ := mvt_le (fun r => H (a.go (P i) r)) (fun r => D (a.go (P i) r))
      hi.2.nn (fun r hr => hd _ _ (hi.2.short hr))
    rw [show a.go (P i) 0 = P i from Lor.flow_zero .., sub_zero] at he
    exact ⟨s, ⟨hs.2.trans hi.1, hi.2.short hs⟩, sub_eq_iff_eq_add'.mp he⟩)
  obtain ⟨_, _, he⟩ := R.extract (τ := σ) (hs.mono fun _ h => h.1)
  exact tendsto_nhds_unique_of_eventuallyEq ((hc _ h.mem).tendsto.comp h.pos)
    (((hc _ R.K₀).tendsto.comp R.start.tendsto).add ((hlim he).mul h.time))
    (hs.mono fun _ h => h.2)

variable [Lor.GeoAPI]

lemma rays : ∀ᶠ i in l, a.go (P i) (τ i) ∈ a.rays :=
  h.ev.mono fun _ h => R.window.go_mem h.2.ray h.2.live

variable [ConnectAPI] [CurvatureAPI] [EdgeAPI]

lemma tilt_limit :
    Tendsto (fun i => a.tilt (a.go (P i) (τ i))) l (𝓝 0) := by
  have hi := (((lapse_cont R.source₀).tendsto.comp R.start.tendsto).mul R.start.tilt).mul
    (h.time.const_mul d.C).rexp
  rw [mul_zero, zero_mul] at hi
  have ha : Tendsto (fun i => a.angle E (a.go (P i) (τ i))) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi ?_
      (h.ev.mono fun _ h => h.2.angle R.window)
    filter_upwards [h.rays, h.ev] with i hp hi using
      R.window.angle_nonneg hp (d.source hi.2.inset.1)
  have ht := ha.div ((lapse_cont h.source).tendsto.comp h.pos) (lapse_pos h.source).ne'
  rw [zero_div] at ht
  exact ht.congr' (h.ev.mono fun _ h => mul_div_cancel_left₀ _ (lapse_pos (d.source h.2.inset.1)).ne')

lemma dy_limit :
    Tendsto (fun i => a.dy (a.go (P i) (τ i))) l (𝓝 0) := by
  have ht := (h.tilt_limit.mul ((R.window.cont_y h.sky.1).tendsto.comp h.pos)).neg
  rw [zero_mul, neg_zero] at ht
  refine ht.congr' ?_
  filter_upwards [h.rays] with i hp
  rw [Function.comp_apply, tilt, div_mul_cancel₀ _ (R.window.y_pos hp.1).ne', neg_neg]

lemma dy_zero : a.dy q = 0 :=
  tendsto_nhds_unique (R.window.tendsto_dy h.sky.1 h.pos
    (h.rays.mono fun _ hp => R.window.toGood.subset hp.1)) h.dy_limit

lemma height : a.y q = 0 := by
  rw [h.displacement _ a.dy 0
    (fun _ hp => R.window.cont_y (d.sky hp).1)
    (fun _ _ h => R.window.deriv_y h.live)
    (fun _ _ _ h => h.dy_limit), zero_mul, add_zero]
  exact R.window.zero (R.setting.e_face R.hu)

lemma speed_eq : speed E q = b := by
  rw [h.displacement _ (a.speedD E) 0
    (fun _ hp => speed_cont (d.source hp))
    (fun _ _ h => R.window.deriv_speed h.ray h.live (d.source h.inset.1))
    (fun _ _ _ h => R.window.speed_limit h.pos h.rays h.source h.tilt_limit), zero_mul, add_zero]
  exact R.window.pole_speed (d.sky R.K₀).1 R.source₀ b

lemma polar : q = a.pole q.base b ∧ ∀ j ≠ (0 : Fin 4), v E q j = 0 :=
  R.window.polar h.sky h.source h.height h.dy_zero h.speed_eq

omit [Lor.GeoAPI] [ConnectAPI] [CurvatureAPI] [EdgeAPI] in
lemma velocity (j) :
    Tendsto (fun i => v E (a.go (P i) (τ i)) j) l (𝓝 (v E q j)) :=
  tendsto_pi_nhds.mp ((continuousAt_vel (Optical.one E) h.source).tendsto.comp h.pos) j

lemma angular (j : Fin 4) (hj : j ≠ 0) : z E q j = z E (m u) j := by
  have hd := h.displacement (fun p => z E p j) (fun p => v E p j) 0
    (fun _ hp => tendsto_pi_nhds.mp (continuousAt_loc (d.source hp)) j)
    (fun _ _ h => hasDerivAt_pi.mp (R.window.deriv_loc (Optical.one E) h.live (d.source h.inset.1)) j)
    (fun _ _ _ h => h.polar.2 j hj ▸ h.velocity j)
  rwa [zero_mul, add_zero] at hd

lemma face : F.e (label E q, θ) = q.base := by
  obtain ⟨⟨r, φ⟩, hr, he⟩ := (show q.base ∈ F.e '' F.dom from R.setting.frame.image.symm ▸
    R.window.face_zero h.sky.1 h.height)
  have hx := he.symm ▸ h.source
  have hang := d.fitted.angle (r, φ) hr hx (u, θ) R.hu R.source₀
  have hr' := d.fitted.u (r, φ) hr hx
  rw [he] at hang hr'
  have hφ : φ = θ := hang.mpr ⟨h.angular 2 (by decide), h.angular 3 (by decide)⟩
  rw [← hφ, show label E q = r from hr', he]

lemma mark : q = m (label E q) :=
  h.polar.1.trans (congrArg (fun x => a.pole x b) h.face.symm)

lemma lapse_limit :
    Tendsto (fun i => F.lapse (label E (a.go (P i) (τ i)), θ)) l (𝓝 (lapse E q)) := by
  have ht := R.setting.tendsto_lapse d.fitted h.top (h.face.symm ▸ h.source)
  rw [h.face] at ht
  exact ht.comp ((label_cont h.source).tendsto.comp h.pos)

lemma bondi : F.bondi (label E q, θ) = F.bondi (u, θ) + b * t := by
  have hd (p) (hp : p ∈ d.K) := R.setting.frame.deriv_bondi (label E p, θ) (d.top hp)
  have he := h.displacement (fun p => F.bondi (label E p, θ))
    (fun p => F.lapse (label E p, θ) * v E p 0) b
    (fun _ hp => (hd _ hp).continuousAt.tendsto.comp (label_cont (d.source hp)))
    (fun p r h => (hd _ h.inset.1).comp r (h := fun s => label E (a.go p s)) (hasDerivAt_pi.mp
      (R.window.deriv_loc (Optical.one E) h.live (d.source h.inset.1)) 0))
    (fun _ _ _ h => by rw [← h.speed_eq]; exact h.lapse_limit.mul (h.velocity 0))
  rwa [show label E (m u) = u from d.fitted.u (u, θ) R.hu R.source₀] at he

lemma interval :
    label E q ∈ Icc u w ∧ (t = T → label E q = w) := by
  have mono : StrictMonoOn (fun r => F.bondi (r, θ)) (Iio F.top) :=
    fun _ _ _ hr huv => R.setting.frame.bondi_lt huv hr θ
  have eq : F.bondi (u, θ) + b * T = F.bondi (w, θ) := by
    rw [duration, mul_div_cancel₀ _ R.hb.ne', add_sub_cancel]
  have hu : F.bondi (u, θ) ≤ F.bondi (label E q, θ) :=
    h.bondi.symm ▸ le_add_of_nonneg_right (mul_nonneg R.hb.le h.range.1)
  have hw : F.bondi (label E q, θ) ≤ F.bondi (w, θ) := by
    rw [h.bondi, ← eq]
    exact add_le_add_right (mul_le_mul_of_nonneg_left h.range.2 R.hb.le) _
  refine ⟨⟨(mono.le_iff_le R.hu h.top).mp hu, (mono.le_iff_le h.top R.hw).mp hw⟩,
    fun ht => mono.injOn h.top R.hw (h.bondi.trans ?_)⟩
  rw [ht, eq]

lemma safe : ∀ᶠ i in l, d.Safe (a.go (P i) (τ i)) := by
  have hi : d.Inside q := h.mark.symm ▸ R.inside _ h.interval.1
  exact hi.safe h.pos (h.rays.mono fun _ hp => R.window.rays_sky hp)
    h.tilt_limit (by rw [abs_zero]; exact zero_lt_one)

end End

variable [Lor.GeoAPI] [ConnectAPI] [CurvatureAPI] [EdgeAPI]

lemma traverse :
    (∀ᶠ i in l, a.live (P i) T) ∧ a.Launch (fun i => a.go (P i) T) l (m w) := by
  have hs := R.inside₀.safe R.start.tendsto (R.start.rays.mono fun _ hp => R.window.rays_sky hp)
    R.start.tilt (by rw [abs_zero]; exact zero_lt_one)
  have step : ∀ᶠ i in l, ∀ r ≤ T, d.Leg (P i) r → d.Safe (a.go (P i) r) := by
    refine ev_all fun σ => Ultrafilter.eventually_imp.mpr fun ht =>
      Ultrafilter.eventually_imp.mpr fun h => ?_
    obtain ⟨_, _, he⟩ := R.extract (ht.and h)
    exact he.safe
  obtain ⟨_, _, he⟩ := R.extract (τ := fun _ => T) (by
    filter_upwards [hs, R.start.rays, step] with i hs hp step
    exact ⟨le_rfl, Tube.boot R.setting.good (R.setting.duration_nn R.order R.hw R.hb θ)
      hp hs.inset step⟩)
  have hw := he.interval.2 (tendsto_nhds_unique he.time tendsto_const_nhds)
  have eq := he.mark.trans (congrArg _ hw)
  exact ⟨he.ev.mono fun _ h => h.2.live, he.rays, eq ▸ he.pos, he.tilt_limit⟩

end Run

/-! ## Propagation up the generator -/

variable {P Q : ℝ → Tangent N} {l : Filter ℝ}

lemma Launch.congr (h : a.Launch P l p) (he : P =ᶠ[l] Q) : a.Launch Q l p :=
  ⟨(h.rays.and he).mono fun _ h => h.2 ▸ h.1, h.tendsto.congr' he,
    h.tilt.congr' (he.fun_comp a.tilt)⟩

lemma duration_add (F : Sky N) (θ : sph 2) (b x y z : ℝ) :
    duration F θ b x z = duration F θ b x y + duration F θ b y z := by
  rw [duration, duration, duration, ← add_div]
  exact congrArg (· / b) (by rarith)

namespace Setting
open Collar.Extensions

variable (s : a.Setting M B F)
include s
variable [Lor.GeoAPI] [ConnectAPI] [CurvatureAPI] [EdgeAPI]

lemma propagate (f : Ultrafilter ℝ) (θ : sph 2) (hb : 0 < b)
    (hu : u < w) (hw : w < F.top) :
    ∀ P, a.Launch P f (a.mark F θ b u) →
      (∀ᶠ i in (f : Filter ℝ), a.live (P i) (duration F θ b u w)) ∧
      a.Launch (fun i => a.go (P i) (duration F θ b u w)) f (a.mark F θ b w) := by
  let Rel x y := ∀ P, a.Launch P f (a.mark F θ b x) →
    (∀ᶠ i in (f : Filter ℝ), a.live (P i) (duration F θ b x y)) ∧
    a.Launch (fun i => a.go (P i) (duration F θ b x y)) f (a.mark F θ b y)
  refine Lor.chain_Icc Rel hu ?_ ?_
  · intro x y z h k P hp
    obtain ⟨hv, h⟩ := h _ hp
    obtain ⟨hr, k⟩ := k _ h
    rw [duration_add F θ b x y z]
    exact ⟨(hv.and hr).mono fun _ h => h.1.add s.good.regular h.2,
      k.congr ((hv.and hr).mono fun _ h => (h.1.flow_add s.good.regular h.2).symm)⟩
  intro t ht
  have htop := ht.2.trans_lt hw
  obtain ⟨d, hi⟩ := s.tube htop hb θ
  obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.mp (hi.and (gt_mem_nhds htop))
  have step {x y} (hx : x ∈ Metric.ball t ε) (hy : y ∈ Metric.ball t ε) (hxy : x < y) :
      Rel x y := by
    intro P hp
    apply Run.traverse (M := M) (B := B) (d := d)
    exact ⟨s, hb, hxy.le, (h hy).2,
      fun _ hr => (h ((convex_ball t ε).ordConnected.out hx hy hr)).1, hp⟩
  have ht := Metric.mem_ball_self (x := t) hε
  exact eventually_nhdsWithin_of_eventually_nhds
    (eventually_of_mem (Metric.ball_mem_nhds t hε) fun _ hs => ⟨step hs ht, step ht hs⟩)

lemma advance (hb : 0 < b) (hu : u < w) (hw : w < F.top)
    (hp : a.Launch P l (a.mark F θ b u)) :
    (∀ᶠ i in l, a.live (P i) (duration F θ b u w)) ∧
      Tendsto (fun i => a.g.pos a.P (P i) (duration F θ b u w)) l (𝓝 (F.e (w, θ))) := by
  have h (f : Ultrafilter ℝ) (hf : (f : Filter ℝ) ≤ l) :=
    s.propagate f θ hb hu hw P ⟨hp.rays.filter_mono hf, hp.tendsto.mono_left hf, hp.tilt.mono_left hf⟩
  exact ⟨mem_iff_ultrafilter.mpr fun _ hf => (h _ hf).1,
    (tendsto_iff_ultrafilter ..).mpr fun _ hf => (h _ hf).2.tendsto.skyBase⟩

/-! ## Squeezing life by the last cut -/

lemma launch_upper (hb : 0 < b) (hu : u < w) (hw : w < F.top)
    (hc : F.cut B θ < w) (hp : a.Launch P l (a.mark F θ b u)) :
    ∀ᶠ i in l, duration F θ b u w ∈ upperBounds (a.g.life M (P i)) := by
  have hn := (s.ending.corner _ hw θ).not.mpr (not_le.mpr hc)
  filter_upwards [(s.advance hb hu hw hp).2.eventually (isClosed_closure.isOpen_compl.eventually_mem hn)]
    with i hi t hl
  by_contra! h
  have hv := Lor.Lives.of_mem hl (Icc_subset_uIcc ⟨s.duration_nn hu.le hw hb θ, h.le⟩)
  exact hi (subset_closure ((hv.pos_mono s.good.regular s.subset).symm ▸ hv.pos_mem))

variable [Lor.PathCalc]

lemma launch_lower (hb : 0 < b) (hu : u < w) (hc : w < F.cut B θ)
    (hp : a.Launch P l (a.mark F θ b u)) :
    ∀ᶠ i in l, duration F θ b u w ∈ a.g.life M (P i) := by
  have hw := hc.trans (s.ending.cut_lt θ)
  have hn := s.duration_nn hu.le hw hb θ
  obtain ⟨hl, ht⟩ := s.advance hb hu hw hp
  have hv := (s.ending.face _ hw θ).mpr hc
  filter_upwards [hl, hp.rays, ht.eventually (s.ordinary_near hv)] with i hl hp hm
  exact hl.restrict s.good.regular (fun r hr =>
    s.past (s.good.regular.causal_pos hp.2.causal (hl.of_mem hr) hl ((uIcc_of_le hn ▸ hr).2))
      (hm.2.mpr hl.pos_mem))

lemma life (hb : 0 < b) (hu : u ≤ F.cut B θ)
    (hp : a.Launch P l (a.mark F θ b u)) (hm : ∀ᶠ i in l, (P i).base ∈ M) :
    (∀ᶠ i in l, BddAbove (a.g.life M (P i))) ∧
      Tendsto (fun i => sSup (a.g.life M (P i))) l (𝓝 (duration F θ b u (F.cut B θ))) := by
  have hc := s.ending.cut_lt θ
  have hbnd : ∀ᶠ i in l, BddAbove (a.g.life M (P i)) := by
    obtain ⟨_, hw, hw'⟩ := exists_between hc
    exact (s.launch_upper hb (hu.trans_lt hw) hw' hw hp).mono fun _ h => ⟨_, h⟩
  have ht : ContinuousAt (duration F θ b u) (F.cut B θ) :=
    ((s.frame.deriv_bondi (F.cut B θ, θ) hc).continuousAt.sub continuousAt_const).div_const b
  have hz : ∀ᶠ i in l, (0:ℝ) ∈ a.g.life M (P i) := hm.mono fun _ hm => s.regular.lives_zero hm
  refine ⟨hbnd, tendsto_order.2 ⟨fun x hx => ?_, fun x hx => ?_⟩⟩
  · rcases hu.eq_or_lt with rfl|hlt
    · rw [duration, sub_self, zero_div] at hx
      exact (hbnd.and hz).mono fun _ h => hx.trans_le (le_csSup h.1 h.2)
    obtain ⟨v, ⟨hu, hv⟩, he⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hlt)).and
      ((ht.tendsto.eventually (lt_mem_nhds hx)).filter_mono nhdsWithin_le_nhds)).exists
    exact (hbnd.and (s.launch_lower hb hu hv hp)).mono fun _ h => he.trans_le (le_csSup h.1 h.2)
  · obtain ⟨v, ⟨hv, hv'⟩, he⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hc)).and
      ((ht.tendsto.eventually (gt_mem_nhds hx)).filter_mono nhdsWithin_le_nhds)).exists
    exact (hz.and (s.launch_upper hb (hu.trans_lt hv) hv' hv hp)).mono
      fun _ h => (csSup_le ⟨0, h.1⟩ h.2).trans_lt he

lemma test : AffineTest a.g M B F := by
  intro p hp hl W hw hn hpar w
  obtain ⟨q, bl⟩ := s.complete hp hl
  obtain ⟨⟨u, θ⟩, hu, eq⟩ := (show q.base ∈ F.e '' F.dom from s.frame.image.symm ▸ bl.target.face)
  obtain ⟨E, hx, _, fit⟩ := s.ok.edge _ bl.target.face
  have f := s.testField bl hl hw hn rfl hpar
  let b := bil (a.g.mat p.base) p.vec (W 0) / a.dy q
  have hb : 0 < b := div_pos_of_neg_of_neg hn bl.target.neg
  have launch : a.Launch w atTop (a.mark F θ b u) := by
    rw [mark, eq]
    refine (show a.Launch (a.field p W) atTop _ from ⟨f.rays,
      f.field_limit (s.window fit) hx, f.tilt_limit (s.window fit) hx⟩).congr ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact Tangent.ext (Lor.Lives.pos_mono (hl ht) s.good.regular s.subset) rfl
  have hm : ∀ᶠ t in atTop, (w t).base ∈ M :=
    (eventually_ge_atTop 0).mono fun _ ht => Lor.Lives.pos_mem (hl ht)
  have hc : u ≤ F.cut B θ := (s.ending.corner _ hu θ).mp
    (isClosed_closure.mem_of_tendsto launch.tendsto.skyBase (hm.mono fun _ h => subset_closure h))
  refine ⟨u, θ, hc, b, hb, ?_, s.life hb hc launch hm⟩
  rw [s.generator hu, smul_smul, div_mul_cancel₀ _ (s.frame.lapse_pos _ hu).ne']
  exact launch.tendsto

end Setting

/-! ## Endpoint criterion and conclusion -/

variable [Lor.GeoAPI] {x : N}

private lemma endpoint_leg (ha : a.Good) (hp : Light a.g p) (hl : Ici 0 ⊆ a.g.life a.P p)
    (ht : Tendsto (a.g.pos a.P p) atTop (𝓝 x)) :
    Obs.Leg a.g a.P x (Ici 0) (a.go p) :=
  { interval := ordConnected_Ici
    start := isLeast_Ici
    half := fun t h => ⟨t + 1, show 0 ≤ t + 1 from add_nonneg h zero_le_one, by rarith⟩
    mem := fun _ h => Lor.Lives.pos_mem (hl h)
    geo := (ha.regular.geoOn_flow p).mono hl
    causal := fun _ h => (hp.flow ha.regular (hl h)).causal
    null := fun _ h => (hp.flow ha.regular (hl h)).null
    nz := fun _ h => (hp.flow ha.regular (hl h)).ne
    finish := by rw [upperEnd_Ici]; exact ht }

omit [Lor.GeoAPI] in
private lemma sync_eq (ha : a.Good) (hp : p.base ∈ a.P) (he : q.base = p.base) {c : ℝ} (hc : 0 < c)
    (hd : ∀ v, Obs.obsFreq a.h v q = c * Obs.obsFreq a.g v p) :
    c⁻¹ • q = a.raise p := by
  refine Tangent.ext he ?_
  apply ext_bil_left (g := a.h.mat p.base) (ha.continuous.good _ (ha.subset hp)).det_ne
  intro v
  have eq := hd v
  rw [Obs.obsFreq, he, Obs.obsFreq, mul_neg, neg_inj] at eq
  rw [raise, Tangent.smul_vec, Tangent.smul_vec, bil_smul_left, eq, inv_mul_cancel_left₀ hc.ne',
    bil_smul_left, ha.conformal _ hp, smul_bil]
  exact (inv_mul_cancel_left₀ (pow_ne_zero _ (ha.Ω_pos hp).ne') _).symm

variable [ConnectAPI] [CurvatureAPI] [EdgeAPI] [Lor.ReshapeAPI]

/-- Blaze just from an endpoint limit, in a fitted-edge completion. This is
where we use the corresponding ray endpoint theorem (velocity limit and
transversality in rough charts). -/
lemma blaze_of_limit (ha : a.Good) (hf : F.Ok a.g a.h a.P a.D)
    (he : a.Ω = F.Ω) (hp : Light a.g p) (hl : Ici 0 ⊆ a.g.life a.P p)
    (hx : x ∈ a.face) (ht : Tendsto (a.g.pos a.P p) atTop (𝓝 x)) :
    ∃ q, a.Blaze p q ∧ q.base = x := by
  have lens : Obs.LensWith a.h a.g a.P a.D a.P a.D a.Ω := by
    rw [he]
    refine ⟨(inter_eq_self_of_subset_right hf.sub).symm, subset_rfl,
      fun _ _ => Eventually.of_forall fun _ => id, hf.sub, hf.local_mem, hf.cd_Ω,
      hf.conformal, hf.same, ha.regular, hf.good, Or.inl ?_⟩
    intro x hx
    obtain ⟨E, hb, _, fit⟩ := hf.edge x hx
    exact ⟨E, hb, fit.Ω⟩
  obtain ⟨r, hr, s, hi, hm, _, c, hc, hs⟩ := lens.covers.of_leg hx.1 (endpoint_leg ha hp hl ht)
  have h1 : (1:ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have light : Light a.h (r 1) := ⟨hr.causal _ h1, hr.null _ h1, hr.nz _ h1⟩
  have hc' := inv_pos.mpr hc
  refine ⟨c⁻¹ • r 1, ⟨⟨Lor.Lives.base_mem (hl self_mem_Ici), hp⟩, fun _ h => hl h,
    ⟨hr.finish.symm ▸ hx, light.smul hc', ?_⟩, ?_⟩, hr.finish⟩
  · rw [dy_smul, dy, hr.finish]
    exact mul_neg_of_pos_of_neg hc' (Obs.Bend.negative lens hx hr)
  have eq := (upperEnd_image hm.monotoneOn).symm
  rw [upperEnd_Ici, hi, upperEnd_Ico zero_lt_one] at eq
  have ts : Tendsto s atTop (𝓝[Icc 0 1] 1) := by
    rw [Tendsto, eq]
    exact le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (Icc_mem_nhdsLT zero_lt_one))
  refine (((hr.cont _ h1).tendsto.comp ts).const_smul c⁻¹).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact sync_eq ha (Lor.Lives.pos_mem (hl ht)) (hs _ ht).1 hc (hs _ ht).2

lemma setting (ha : a.Strong) (hf : F.Ok a.g a.h a.P a.D) (he : a.Ω = F.Ω)
    (hend : F.End a.g a.h M B a.P a.D) (hne : M.Nonempty) (ho : IsOpen M)
    (hpast : a.g.PastSet a.P M) (hex : a.g.Exhausts M a.P a.D) :
    a.Setting M B F := by
  refine ⟨ha, hf, he, hend, hne, ho, hpast, ?_⟩
  intro p hp hl
  obtain ⟨x, hx, ht⟩ := hex p (Lor.Lives.base_mem (hl self_mem_Ici)) hp.causal hp.ne hp.null hl
  have hs : M ⊆ a.P := hend.eq ▸ inter_subset_right
  have ht' : Tendsto (a.g.pos a.P p) atTop (𝓝 x) := ht.congr'
    ((eventually_ge_atTop 0).mono fun _ h => (Lor.Lives.pos_mono (hl h) ha.regular hs).symm)
  obtain ⟨q, hq, _⟩ := blaze_of_limit ha.toGood hf he hp (hl.trans (Lor.life_mono hs)) hx ht'
  exact ⟨q, hq⟩

theorem makeSkyTestAPI [Lor.PathCalc] : SkyTestAPI where
  test ha hf hend hne ho hpast hex :=
    let s := setting ha hf rfl hend hne ho hpast hex
    ⟨s.canonical, s.test⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Cau.Plus.Collar.makeSkyTestAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Plus.Collar
