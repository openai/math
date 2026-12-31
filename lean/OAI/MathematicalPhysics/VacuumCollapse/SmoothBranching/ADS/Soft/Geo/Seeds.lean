module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Geo.Regularity
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Geo.Column
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Geo.Light
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC.LightEuler
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Focus

/-!
# Free lifts

Use canonical lift variations for free waves: the mode basis and
the auxiliary light on the launch slab.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Geo

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix

open Set
open Filter hiding map₂
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open CEFE Action
open scoped FastInstances.Euclidean Real ComplexConjugate
open Years Ultra Wave.WStable WGeo

namespace Skin
variable {s : Skin} {x : V 4}

lemma chart_half (s : Skin) {p} (hp : p ∈ ESU.half) :
    s.ChartAt (s.back p) p := by
  have ho : ESU.z p ≠ -1 := (show -1 < ESU.z p from
    (show (-1:ℝ)<0 by norm_num).trans_le hp).ne'
  have h := s.chartAt (s.back_mem ho)
  rwa [s.showP_back ho] at h

lemma positive_half (s : Skin) {p} (hp : p ∈ ESU.half) : 0 ≤ s.z (s.back p) :=
  (s.chart_half hp).z.symm ▸ (show 0 ≤ ESU.z p from hp)

lemma physical_stripe (hx : x ∈ s.dom) (hz : 0 ≤ s.z x) : x ∈ s.stripe :=
  ⟨hx, (show -(3/5:ℝ) ≤ 0 by norm_num).trans hz⟩

lemma extend_at {E : Type} [TopologicalSpace E] [T2Space E]
    (hx : x ∈ s.dom) (hz : 0 ≤ s.z x)
    {f g : V 4 → E} (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (he : ∀ᶠ y in 𝓝 x, 0 < s.z y → f y = g y) : f x = g x :=
  tendsto_nhds_unique_of_frequently_eq hf hg
    (((s.frequently_pos hx hz).and_eventually he).mono fun _ hy => hy.2 hy.1)

lemma disk_dom (x) : x ∈ disk.dom := trivial

lemma framed_wgeo (g : Rep) {p} (hp : ESU.z p ≠ -1) :
    disk.framed g p = WGeo.framed g p := by
  rw [WGeo.framed, ite_eq_right hp]
  rfl

lemma positive_eventually {x} (hz : 0 < s.z x) : ∀ᶠ y in 𝓝 x, 0 < s.z y :=
  (s.contDiff_z (k := ∞)).continuous.continuousAt.eventually (lt_mem_nhds hz)

lemma pencil_neg (hx : x ∈ s.dom) (hz : s.z x < 0) {g v : Rep}
    (hg : ContDiffAt ℝ ∞ g x) (hv : ContDiffAt ℝ ∞ v x) (hn : s.Near x (g x)) :
    s.Pencil g v 0 x := by
  have h := (s.contDiff_z (k := ∞)).continuous.continuousAt (x := x) |>.eventually (gt_mem_nhds hz)
  refine ⟨hx, hg, hv, contDiffAt_const, hn, h.mono fun _ hy hy' => (hy.not_ge hy').elim, ?_⟩
  filter_upwards [continuousAt_snd.eventually h] with q hq hq'
  exact (hq.not_ge hq'.le).elim

lemma Pencil.cont_lin [Theory] {g v r} (h : s.Pencil g v r x) :
    ContinuousAt (s.lin g v ∘ s.showP) x :=
  h.cmAt_lin.continuousAt.comp (s.cd_showP (k := ∞) x).continuousAt

lemma Pencil.lin_eq_half [Theory] [GeoExterior] {g v r v' r'}
    (h : s.Pencil g v r x) (h' : s.Pencil g v' r' x) (hz : 0 ≤ s.z x)
    (he : ∀ᶠ y in 𝓝 x, 0 ≤ s.z y → v y = v' y) :
    s.lin g v (s.showP x) = s.lin g v' (s.showP x) := by
  refine extend_at h.mem hz h.cont_lin h'.cont_lin ?_
  filter_upwards [he.eventually_nhds, s.nhds_dom h.mem] with y hy hm hzy
  refine s.lin_congr hm (EventuallyEq.refl _ _) ?_
  filter_upwards [hy, positive_eventually hzy] with z he hz
  exact he hz.le

lemma Pencil.resid_zero [Theory] {v r} (h : s.Pencil s.bg v r x) (hz : 0 ≤ s.z x) :
    r 0 x = 0 := by
  have h₀ : s.Seat s.bg (r 0) x := by simpa using h.seat_var.self_of_nhds
  refine extend_at h.mem hz h₀.resid.continuousAt continuousAt_const ?_
  filter_upwards [h₀.euler, (s.fits_bg h.mem).euler] with y hy hy' hzy
  exact smul_right_injective _ (pow_ne_zero _ hzy.ne') ((hy hzy).symm.trans (hy' hzy))

end Skin

/-! ## Free modes -/

lemma writesPencil {g v r x} (h : Writes g v r x) (hn : Skin.disk.Near x (g x)) :
    Skin.disk.Pencil g v r x :=
  ⟨Skin.disk_dom _, h.smooth, h.var.self_of_nhds, h.resid, hn, h.symm, h.euler⟩

lemma linear_castHue (f : Pert) : IsLinearMap ℝ (fun c => castHue c f) := by
  constructor
  · intro a b; ext; simp [castHue, add_mul]
  · intro t c; ext; simp [castHue, mul_assoc]

lemma cast_conjugateM {f g : Pert} {x} (h : f x = conjugateM (g x)) (c) :
    castHue c f x = castHue (conj c) g x := by
  ext; simp [castHue, h, conjugateM]

lemma cast_pull (f : Pert) (x A c) :
    pull (castHue c f x) A = (c • pullBoth (f x) A).map Complex.re := by
  have e : c • pullBoth (f x) A = pullBoth (c • f x) A := by
    simp [pullBoth]
  rw [e, castHue]
  generalize c • f x = v
  ext
  simp [pull, pullBoth, Matrix.mul_apply]

namespace Mode
variable [SecMetric] [References] [Theory]
open Skin hiding bg framed

/-- Admissible free pencil, with defect vanishing to first order. -/
lemma realizes (i : Tone) (c : ℂ) {x} (hz : 0 ≤ defZ x) :
    ∃ r, Skin.disk.Pencil bg (castHue c i.light) r x ∧
      (∀ y, defZ y = 0 → castHue c i.light y = 0) ∧
      HasDerivAt (fun t => r t x) 0 0 ∧
      ∀ᶠ y in 𝓝 x, ∃ r', Skin.disk.Pencil bg (castHue c i.light) r' y := by
  obtain ⟨r, h⟩ := References.free i c
  have hp {y} (hy : 0 ≤ defZ y) := writesPencil (h y hy).1 (Skin.disk.near_bg trivial)
  refine ⟨r, hp hz, fun y hy => (h y hy.ge).1.wall hy, ?_, ?_⟩
  · have d := (((hp hz).resid.comp (f := fun t => (t, x)) 0
      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by decide)).hasDerivAt
    rw [← (h x hz).2]
    exact d
  · filter_upwards [(h x hz).1.var] with y hv
    rcases le_or_gt 0 (defZ y) with hy|hy
    · exact ⟨_, hp hy⟩
    · exact ⟨_, pencil_neg (disk_dom y) hy Skin.disk.contDiff_bg.contDiffAt hv (Skin.disk.near_bg trivial)⟩

lemma pencil (i : Tone) (c : ℂ) {x} (hz : 0 ≤ defZ x) :
    ∃ r, Skin.disk.Pencil bg (castHue c i.light) r x :=
  (realizes i c hz).imp fun _ h => h.1

lemma linear [Quantitative] (i : Tone) {p} (hp : p ∈ ESU.half) :
    IsLinearMap ℝ (fun c => free i c p) := by
  rw [← (Skin.disk.chart_half hp).showP]
  exact Skin.disk.linear (fun c => pencil i c (Skin.disk.positive_half hp)) (linear_castHue _)

lemma weyl (i : Tone) (c : ℂ) {x} (hz : 0 ≤ defZ x) :
    HasDerivAt (fun t : ℝ => Coord.weyl (bg + t • castHue c i.light) x)
      (defZ x • lowerR (Skin.disk.jac x) (pull₂ (Skin.disk.jac x)
        (free i c (Skin.disk.showP x)).F)) 0 := by
  obtain ⟨_, h, _, hd, _⟩ := realizes i c hz
  exact h.derives_weyl hz (h.resid_zero hz) hd

lemma metric (i : Tone) (c : ℂ) {p} (hp : p ∈ ESU.half) :
    solderVar 1 (legPart (free i c p).a) = framed (castHue c i.light) p := by
  have hz := Skin.disk.positive_half hp
  obtain ⟨_, h⟩ := pencil i c hz
  have e := h.solderVar_eq hz
  have he : Skin.disk.rep bg (Skin.disk.showP (Skin.disk.back p)) = 0 :=
    Skin.disk.rep_bg trivial
  have hs : (0 : Phase).solder = 1 := by
    rw [Phase.solder, show Phase.a 0 = 0 from rfl, add_zero]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  dsimp only at e
  rw [he, hs, (Skin.disk.chart_half hp).showP, framed_wgeo _ (Skin.disk.chart_half hp).off] at e
  exact e

lemma flip [GeoExterior] (i : Tone) (c : ℂ) {p} (hp : p ∈ ESU.half) :
    free i.flip c p = free i (conj c) p := by
  have hz := Skin.disk.positive_half hp
  obtain ⟨_, h⟩ := pencil i.flip c hz
  obtain ⟨_, h'⟩ := pencil i (conj c) hz
  rw [← (Skin.disk.chart_half hp).showP]
  exact h.lin_eq_half h' hz (Eventually.of_forall fun y hy =>
    cast_conjugateM (References.conj i y hy) c)

omit [Theory] in
lemma cast_parity (i : Tone) (c : ℂ) (x) (hx : 0 ≤ defZ x) :
    twisted (castHue c i.light) x = castHue (i.parity • c) i.light x := by
  rw [twisted, cast_pull, show twist x = Yard.flip x from rfl,
    References.inv i x hx, smul_comm, ← smul_assoc]
  rfl

lemma parity [Quantitative] [GeoExterior] (i : Tone) (c : ℂ) {p} (hp : p ∈ ESU.half) :
    pullPhase .inversion (free i c) p = i.parity • free i c p := by
  have hz := Skin.disk.positive_half hp
  have ht : 0 ≤ Skin.disk.z (twist (Skin.disk.back p)) := by rwa [Skin.disk.z_twist]
  obtain ⟨_, h⟩ := pencil i c ht
  obtain ⟨_, h'⟩ := pencil i (i.parity • c) hz
  have eb : twisted bg = bg := Skin.disk.twisted_bg_eq
  have hn : Skin.disk.Near (Skin.disk.back p) (twisted bg (Skin.disk.back p)) := by
    rw [eb]
    exact Skin.disk.near_bg trivial
  have j := h.pencil_twisted hn
  have e := h.lin_twisted hn
  rw [eb] at j e
  refine Eq.trans ?_ ((linear i hp).map_smul _ _)
  rw [← (Skin.disk.chart_half hp).showP]
  exact e.symm.trans (j.lin_eq_half h' hz (Eventually.of_forall (cast_parity i c)))

lemma shift [GeoExterior] (i : Tone) (c : ℂ) (t : ℝ) {x} (hz : 0 ≤ defZ x) :
    free i c (Skin.disk.showP (x + tx t 0)) =
    free i (modulation i (-t) * c) (Skin.disk.showP x) := by
  have ht : 0 ≤ Skin.disk.z (x + tx t 0) := by rw [Skin.disk.z_shift]; exact hz
  obtain ⟨_, h⟩ := pencil i c ht
  obtain ⟨_, h'⟩ := pencil i (modulation i (-t) * c) hz
  have hc := h.cont_lin.comp (f := fun y => y + tx t 0) (continuousAt_id.add continuousAt_const)
  refine extend_at (disk_dom x) hz hc h'.cont_lin ?_
  refine Eventually.of_forall fun y hy => ?_
  dsimp only [Function.comp_apply, id]
  rw [Skin.disk.showP_shift, Skin.disk.lin_shift (disk_dom y)]
  refine Skin.disk.lin_congr (disk_dom _) (Eventually.of_forall fun _ => Skin.disk.bg_shift _ _) ?_
  filter_upwards [positive_eventually hy] with z hz
  rw [castHue, castHue, References.shift i z hz.le t, mul_comm, mul_smul]

theorem seeds [Quantitative] [GeoExterior] : FreeLift where
  smooth i c p hp := by
    obtain ⟨_, _, _, _, h⟩ := realizes i c (Skin.disk.positive_half hp)
    rw [← (Skin.disk.chart_half hp).showP]
    exact (Skin.disk.eventually_showP trivial).mpr (h.mono fun _ hy => hy.choose_spec.cmAt_lin)
  linear i _ hp := linear i hp
  variation i c := by
    refine ⟨fun t => Skin.disk.rep (bg + t • castHue c i.light), fun p hp => ?_⟩
    have hz := Skin.disk.positive_half hp
    obtain ⟨_, h, hw, hd, _⟩ := realizes i c hz
    rw [← (Skin.disk.chart_half hp).showP]
    exact h.variation_free hz (Eventually.of_forall hw) (h.resid_zero hz) hd
  metric i c _ hp := metric i c hp
  shift i c p hp t := by
    have e := shift i c t (Skin.disk.positive_half hp)
    rw [Skin.disk.showP_shift, (Skin.disk.chart_half hp).showP] at e
    exact e
  flip i c _ hp := flip i c hp
  parity i c _ hp := parity i c hp
  weyl i c _ hx := weyl i c hx

end Mode

/-! ## Positive slices -/

namespace Skin
variable {s : Skin} {x y : V 4}

lemma checks_half (hx : x ∈ s.dom) (hz : 0 ≤ s.z x) (hy : y ∈ s.checks x) :
    y ∈ s.dom ∧ y 0 = x 0 ∧ 0 ≤ s.z y := by
  rcases hy with rfl|hy
  · exact ⟨hx, rfl, hz⟩
  exact ⟨hy.2.1, hy.2.2.1, (le_min hz le_rfl).trans hy.2.2.2.1⟩

lemma polar_z (x) : polar.z x = Real.cos (rad (sp x)) := by simp [z, Canvas.factor]

lemma polar_half (hx : x ∈ polar.dom) : 0 ≤ polar.z x ↔ rad (sp x) ≤ π/2 := by
  rw [polar_z, ← Real.cos_pi_div_two]
  exact Real.strictAntiOn_cos.le_iff_ge ⟨by positivity, by linarith [Real.pi_pos]⟩
    ⟨rad_nonneg _, le_of_lt hx⟩

lemma polar_wall (hx : x ∈ polar.dom) : polar.z x = 0 ↔ rad (sp x) = π/2 := by
  rw [polar_z, ← Real.cos_pi_div_two]
  exact Real.strictAntiOn_cos.injOn.eq_iff ⟨rad_nonneg _, le_of_lt hx⟩
    ⟨by positivity, by linarith [Real.pi_pos]⟩

lemma checks_bound (s : Skin) {b : Budget} {x : Hy (V 4)} {a v : Hy ℝ}
    (f : Hy (V 4 → ℝ)) {C : ℝ} (hC : 0 < C)
    (hf : ∀ y : Hy (V 4), Ev (y ∈ s.checks x) → f y ≲[b] v)
    (ha : Ev (∀ B, (∀ y ∈ s.checks x, f y ≤ B) → 0 ≤ a ∧ a ≤ C * B)) :
    a ≲[b] v := by
  obtain ⟨D, hD, hp, h⟩ := b.uniform (fun y => y ∈ s.checks x) f (fun _ => v) hf
  have g : Ev (0 ≤ a ∧ a ≤ C * (D * |v|)) := by
    filter_upwards [h, ha] with i hi ha'
    exact ha' _ (fun y hy => (le_abs_self _).trans (hi y hy))
  refine ⟨_, b.mul (b.const C) hD, hp.mono (mul_pos hC), ?_⟩
  filter_upwards [g] with i gi
  rw [abs_of_nonneg gi.1, mul_assoc]
  exact gi.2

end Skin

/-! ## Auxiliary light -/

namespace Auxiliary
open Launch

variable [Request] [Design] [Scene] [Dial] [Motives]

/-- Realizations of auxiliary variations on a slab with margin. -/
lemma realizes [WC.LightWall] [WC.LightEuler] :
    Ev (∀ a x, x ∈ Skin.polar.dom → 0 ≤ Skin.polar.z x → |x 0| ≤ 30*r0 →
      ∃ r, (∀ᶠ y in 𝓝 x, Skin.polar.Pencil Skin.polar.bg (light a) r y) ∧
        (∀ᶠ y in 𝓝 x, Skin.polar.z y = 0 → light a y = 0) ∧
        r 0 x = 0 ∧ HasDerivAt (fun t => r t x) 0 0) := by
  filter_upwards [WC.LightWall.pencil, WC.LightEuler.euler] with i hw he
  intro a x hx hz ht
  obtain ⟨r, hr⟩ := he a
  have h := hr x (by linarith [r0_pos]) ((Skin.polar_half hx).mp hz)
  refine ⟨r, h.1, ?_, h.2⟩
  have hl : ∀ᶠ y in 𝓝 x, |y 0| < 50*r0 :=
    (continuous_apply 0).abs.continuousAt.eventually (gt_mem_nhds (by linarith [r0_pos]))
  filter_upwards [hl, Skin.polar.nhds_dom hx] with y ty hy z
  have e := (Skin.polar_wall hy).mp z
  exact norm_le_zero_iff.mp ((norm_le_jnorm 2 _ _).trans ((hw a y ty.le e.le).wall e).le)

end Auxiliary

theorem Skin.lin_empty_price [Theory] [Quantitative] [Atlas] (s : Skin) (w : List (Fin 4)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x v B}, x ∈ s.dom → 0 ≤ s.z x →
      (∀ y ∈ s.checks x, ∃ r, s.Pencil s.bg v r y) →
      (∀ y ∈ s.checks x, jnorm (w.length+5) v y ≤ B) →
      ‖Ederivs w (s.lin s.bg v) (s.showP x)‖ ≤ C * B := by
  obtain ⟨δ, C, hδ, hC, h⟩ := s.costs w.length
  obtain ⟨D, hD, d⟩ := s.ed_le_jnorm Phase w
  refine ⟨D*C, mul_pos hD hC, ?_⟩
  intro x v B hx hz hv hb
  have self : x ∈ s.checks x := .inl rfl
  have hs := Skin.physical_stripe hx hz
  have hm : s.Small w.length δ s.bg x := by
    intro y hy
    rw [sub_self, jnorm_zero_fun]
    exact ⟨⟨_, s.fits_bg (Skin.checks_half hx hz hy).1⟩, hδ.le⟩
  rw [mul_assoc]
  exact (d hs (hv _ self).choose_spec.cmAt_lin).trans
    (mul_le_mul_of_nonneg_left (h.lin hs hm hv hb) hD.le)

namespace Auxiliary
open Launch

lemma slab [Request] [Design] [Moment] {p} (hp : p ∈ lightSlab) :
    Skin.polar.back p ∈ Skin.polar.dom ∧ 0 ≤ Skin.polar.z (Skin.polar.back p) ∧
      |(Skin.polar.back p) 0| ≤ 30*r0 :=
  ⟨(Skin.polar.chart_half hp.1).mem, Skin.polar.positive_half hp.1, by
    rw [(Skin.polar.chart_half hp.1).time]; exact hp.2⟩

lemma slab_checks [Request] [Design] [Moment] {p y} (hp : p ∈ lightSlab)
    (hy : y ∈ Skin.polar.checks (Skin.polar.back p)) :
    y ∈ Skin.polar.dom ∧ 0 ≤ Skin.polar.z y ∧ |y 0| ≤ 30*r0 := by
  obtain ⟨hm, hz, ht⟩ := slab hp
  obtain ⟨h, e, h'⟩ := Skin.checks_half hm hz hy
  exact ⟨h, h', e.symm ▸ ht⟩

theorem sparks [Request] [Design] [Scene] [Dial] [Motives]
    [WC.LightWall] [WC.LightEuler] [LightBase] [Theory] [Atlas] [Quantitative] :
    LightLift where
  smooth := by
    filter_upwards [realizes] with i h
    intro a p hp
    obtain ⟨hm, hz, ht⟩ := slab hp
    obtain ⟨_, he, _⟩ := h a _ hm hz ht
    rw [← (Skin.polar.chart_half hp.1).showP]
    exact (Skin.polar.eventually_showP hm).mpr (he.mono fun _ hy => hy.cmAt_lin)
  linear := by
    filter_upwards [realizes, LightBase.add, LightBase.smul] with i h ha hs
    intro p hp
    obtain ⟨hm, hz, ht⟩ := slab hp
    rw [← (Skin.polar.chart_half hp.1).showP]
    exact Skin.polar.linear (v := light) (g := Skin.polar.bg)
      (fun a => (h a _ hm hz ht).imp fun _ hr => hr.1.self_of_nhds) ⟨ha, hs⟩
  variation := by
    filter_upwards [realizes] with i h
    intro a
    refine ⟨fun t => Skin.polar.rep (Skin.polar.bg + t • light a), fun p hp => ?_⟩
    obtain ⟨hm, hz, ht⟩ := slab hp
    obtain ⟨_, he, hw, h0, hd⟩ := h a _ hm hz ht
    rw [← (Skin.polar.chart_half hp.1).showP]
    exact he.self_of_nhds.variation_free hz hw h0 hd
  price w a p hp := by
    obtain ⟨C, hC, h⟩ := Skin.polar.lin_empty_price w
    refine Skin.polar.checks_bound (x := Skin.polar.back p)
      (fun y => jnorm (w.length+5) (light a) y) hC (fun y hy => ?_) ?_
    · have hm : Ev (y ∈ lightRegion) := by
        filter_upwards [hp, hy] with i hp hy
        obtain ⟨m, z, t⟩ := slab_checks hp hy
        exact ⟨by linarith [r0_pos], (Skin.polar_half m).mp z⟩
      exact (LightBase.price a hm (w.length+5)).bound
    · filter_upwards [hp, realizes] with i hp g
      intro B hb
      obtain ⟨hm, hz, _⟩ := slab hp
      rw [← (Skin.polar.chart_half hp.1).showP]
      refine ⟨norm_nonneg _, h hm hz (fun y hy => ?_) hb⟩
      obtain ⟨m, z, t⟩ := slab_checks hp hy
      exact (g a _ m z t).imp fun _ hr => hr.1.self_of_nhds

end Auxiliary
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Soft.Geo.Mode.seeds
  SmoothBranching.ADS.Soft.Geo.Auxiliary.sparks

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Geo
