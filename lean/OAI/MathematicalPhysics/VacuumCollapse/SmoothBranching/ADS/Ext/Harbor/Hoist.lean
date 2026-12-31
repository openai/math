module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor.Compass

/-!
# Hoisting the global inputs at startup

Here we verify the regularity schedule, periods, and prices
of the kit primitives, both for the stationary and actual cases.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped ZoomCalc.KGrow KArith
section

open Ultra ZoomCalc AxK
open scoped Matrix Matrix.Norms.Elementwise

open Set Filter G
open scoped FastInstances Gear Stores Quick

variable [Request] [Design] [Block]

set_option genSizeOf false
set_option genInjectivity false

/-- Collecting the block inputs for the optical transplant. -/
class Bridge where
  [_instBell : Bell]
  [_instAlmanacTables : AlmanacTables]
  [_instMorn : Morn]
  [_instShed : Shed]
  [_instTack : Tack]
  [_instWaveSeat : Wave.Seat]
  [_instScreenBeacon : Screen.Beacon]
  [_instOuter : Outer]
  [_instKeel : Keel]
  [_instAurora : Aurora]
  [_instAria : Aria]
  [_instTorActual : Tor.Actual]
  [_instOrbChart : Orb.Chart]
  [_instMarked : Marked]
  [_instDonor : Donor]
  [_instStores : Stores]
  [_instMornReady : Morn.Ready]
  [_instTuned : Tuned]
  [_instOuterBeforeAPI : OuterBeforeAPI]
  [_instTackTied : Tack.Tied]
  [_instAriaSound : Aria.Sound]
  [_instOrbChartOK : Orb.Chart.OK]
  [_instTorActualOK : Tor.Actual.OK]
  [_instOrbClip : Orb.Clip]
  [_instDonorOK : Donor.OK]
  [_instRigged : Rigged]

abbrev takeBridge
    [Bell] [AlmanacTables] [Morn] [Shed] [Tack] [Wave.Seat] [Screen.Beacon] [Outer] [Keel]
    [Aurora] [Aria] [Tor.Actual] [Orb.Chart] [Marked] [Donor] [Stores] [Morn.Ready] [Tuned]
    [OuterBeforeAPI] [Tack.Tied] [Aria.Sound] [Orb.Chart.OK] [Tor.Actual.OK] [Orb.Clip]
    [Donor.OK] [Rigged]
    : Bridge := {}

/- For local use with `[Bridge]`. -/

namespace Bridge
attribute [instance_reducible, scoped instance]
  _instBell _instAlmanacTables _instMorn _instShed _instTack _instWaveSeat _instScreenBeacon
  _instOuter _instKeel _instAurora _instAria _instTorActual _instOrbChart _instMarked
  _instDonor
attribute [scoped instance]
  _instStores _instMornReady _instTuned _instOuterBeforeAPI _instTackTied
  _instAriaSound _instOrbChartOK _instTorActualOK _instOrbClip _instDonorOK
  _instRigged
end Bridge

open scoped Bridge

/-- Two donors (stationary and actual). -/
inductive Trip | day | dawn

variable [Bridge]

namespace Trip
open G.Tor Helm

variable (d : Trip)

def choose {α : Type} (a b : α) := match d with
| day => a
| dawn => b

def b := d.choose Orb.Chart.pact Actual.pact

def k := Voyage.make d.b (d.choose 1 DriftTime.ratio) (d.choose 0 DriftTime.yaw)

def proj := d.choose Orb.Chart.proj Actual.proj
def sky := d.choose Aurora.round Aria.sky
def aperture : K := d.choose (-4) (-3)
def floor : K := d.choose 0.002 0.001

theorem form : Tor.Form d.sky d.aperture d.floor d.b d.proj :=
  by cases d; exact Orb.Chart.OK.form; exact Actual.OK.form

omit [Bridge] in
theorem opening : d.aperture ≤ -3 := by
  cases d
  · change -4 ≤ (-3:K)
    karith
  exact le_rfl

theorem scale : d.b.scale = standard.s := by
  rw [d.form.booth, standard_s]
  exact Aria.Sound.scale_eq

theorem m : d.b.m = Keel.size := by
  rw [d.form.booth]
  exact Aria.Sound.m_eq

theorem boost {y} (hy : |y| ≤ 2) : d.b.boost y = standard.boost y := by
  rw [d.form.booth]
  change Aria.booth.boost y = _
  rw [Aria.Sound.boost_eq y hy, Aurora.boost, Tack.Tied.height,
    Port.boost, standard_height (Shoal.unit_mem ..)]

theorem sound : standard.Sound := persists_sound.early

/-! ## Drawings -/

variable {z : TS K}

omit [Bridge] in
theorem draw_foot (z : TS K) : DrawsAt TS.foot TS.foot z :=
  let i := DrawsAt.id (a:=z)
  let x := i.snd.fst
  let m := i.snd.snd
  i.fst.pair (.pair (.pi (TS.three (x.apply 0) (.const (.ofNat 3)) (x.apply 2)))
    (.pi (TS.three (m.apply 0) (.const .zero) (m.apply 2))))

omit [Bridge] in
theorem draw_rehom {f : TS K → K} {g : Hy (TS ℝ → ℝ)} (h : ∀ x, DrawsAt f g x)
    (hz : z.Crown) : DrawsAt (rehom f) (rehomR g) z :=
  (DrawsAt.id.snd.snd.apply 0).neg.mul
    (DrawsAt.comp (f:=TS.west) (h _) (draw_west hz))

theorem draw_clean {f : TS K → K} {g : Hy (TS ℝ → ℝ)} (h : ∀ x, DrawsAt f g x)
    (hz : z.Crown) : DrawsAt (clean f) (cleanR g) z := by
  have i := draw_foot z
  have r := draw_rehom h hz.foot
  refine ((draw_rehom h hz).sub (DrawsAt.comp (f:=TS.foot) r i)).sub (drawsAt_iff.mpr ?_)
  filter_upwards [i.tendsto.eventually r.eventually] with y g' x hx
  have v := draw_foot y
  have u := DrawsAt.id.sub v
  refine ⟨g'.reads_difZ (v.reads hx) (u.reads hx), ?_⟩
  simpa only [mul_one] using ((v.jet hx).comp_left (g'.jet (v.reads hx)).fderiv).clm_apply (u.jet hx)

theorem renderFace : ∃ g : Hy (TS ℝ → ℝ), ∀ z, DrawsAt day.b.face g z := by
  have h := day.form.cargo.face
  obtain ⟨g, m, t, _⟩ := h.lift.exists_smooth (fun z _ => ⟨subset_univ _, h.hol z⟩)
  exact ⟨g, fun _ => ⟨_, .univ, m, t⟩⟩

theorem renderLoft : ∃ g : Hy (TS ℝ → ℝ), ∀ z, DrawsAt day.b.loft g z := by
  have h := day.form.cargo.loft
  obtain ⟨g, m, t, _⟩ := h.lift.exists_smooth (fun z _ => ⟨subset_univ _, h.hol z⟩)
  exact ⟨g, fun _ => ⟨_, .univ, m, t⟩⟩

theorem renderFreq : ∃ g : Hy (ℝ × ℝ → ℝ), ∀ z, DrawsAt day.b.freq g z := by
  have h := day.form.cargo.freq
  obtain ⟨g, m, t, _⟩ := h.lift.exists_smooth (fun z _ => ⟨subset_univ _, h.hol z⟩)
  exact ⟨g, fun _ => ⟨_, .univ, m, t⟩⟩

def r [UIdx] : Helm ℝ where
  f₀ := d.choose renderFreq.choose Voyage.raw.f₀
  A₀ := d.choose (rehomR renderFace.choose) Voyage.raw.A₀
  Q := d.choose (cleanR renderLoft.choose) Voyage.raw.Q
  a := d.choose 1 Voyage.raw.a
  b := d.choose 0 Voyage.raw.b
  scale := photonWidth
  gap := ADS.d ^ width
  η := Tack.boost
  shift := Tack.wr

omit [Bridge] in
private theorem cone (hz : z.Crown) : NearZ z Donor.cone :=
  ⟨0, fun _ g => (hz.near g).west⟩

theorem drawA (hz : z.Crown) : DrawsAt d.k.A₀ d.r.A₀ z := by
  cases d
  · exact draw_rehom renderFace.choose_spec hz
  exact ⟨_, cone hz, Donor.OK.A, Donor.OK.tame_A⟩

theorem drawQ (hz : z.Crown) : DrawsAt d.k.Q d.r.Q z := by
  cases d
  · exact draw_clean renderLoft.choose_spec hz
  exact ⟨_, cone hz, Donor.OK.Q, Donor.OK.tame_Q⟩

theorem drawF (q) : DrawsAt d.k.f₀ d.r.f₀ q := by
  cases d
  · exact renderFreq.choose_spec q
  exact ⟨_, .univ, Donor.OK.freq.models, Donor.OK.freq.tame⟩

omit [Bridge] in
theorem band {q} (hq : q ∈ standard.shallow) : disc standard.w q ⊆ standard.band :=
  fun y g =>
    have r := Reads.rep y
    have h := Future.band_near standard_scale hq g r
    have z := (r.fst.sub (.ofNat 3)).div standard_scale.reads_s standard_scale.s_pos.ne'
    ⟨r.snd.abs.le (readsScientific ..) h.left,
     (readsScientific ..).le z h.right.left, z.le (readsScientific ..) h.right.right⟩

theorem drawShift {q} (hq : q ∈ standard.shallow) : DrawsAt d.k.shift d.r.shift q :=
  ⟨_, ⟨_, band hq⟩, Tack.Tied.tame.models_shadowZ, Tack.Tied.tame⟩

/-! ## Widths -/

omit [Bridge] in
theorem wait : standard.wait = Tor.longRate := by
  change 1*(s 350:ℝ)-1*s 800 = _
  unfold longRate
  karith

omit [Bridge] in
theorem w : standard.w = width := one_mul _

omit [Bridge] in
private theorem plot {x : K → TS K} (a : standard.Spray x)
    {S} (g : MapsTo x delta S) :
    (slow longRate S).pad.Path x := by
  refine ⟨⟨a.arc, fun t ht => ?_⟩, g⟩
  have h := a.mist ht
  unfold Port.Mist at h
  rw [wait, w, show standard.azimuth = s 271 from one_mul _] at h
  exact h

open Port (Mist Spray)

omit [Bridge] in
private theorem well {y} (hz : z.Well) (m : standard.Mist y z) : y.Well :=
  have k := (quiet_well hz).near (m.hushed.mono standard_scale.w_nn)
  ⟨m.crown standard_scale hz.crown, k.r, k.pr⟩

private theorem holRehom {f : TS K → K} (h : Fringe (slow longRate univ).pad 0 f)
    (hz : z.Well) : Hol (rehom f) (standard.swell z) :=
  fun _ a m =>
    have k := (Spray.swell a m).west standard_scale (well hz (m zero_mem_delta))
    (a.snd.snd.apply 0).neg.mul (h.arc (plot k (mapsTo_univ ..)))

theorem holA (hz : z.Well) : Hol d.k.A₀ (standard.swell z) :=
  holRehom d.form.cargo.face_slow hz

private theorem holLoft (hz : z.Well) : Hol (rehom d.b.loft) (standard.swell z) :=
  holRehom d.form.cargo.loft_slow hz

theorem holQ (hz : z.Well) : Hol d.k.Q (standard.swell z) := by
  intro x a m
  have k := d.holLoft (well hz (m zero_mem_delta)).foot
  have i := (Spray.swell a m).foot
  have w : WideZ (standard.swell (x 0).foot) :=
    ⟨standard.w, fun _ u _ g => (Mist.disc standard_scale g).trans u⟩
  exact ((d.holLoft hz a m).sub (k i.arc (fun _ => i.mist))).sub
    (k.arc_difZ w i.arc (a.sub i.arc) (fun _ => i.mist))

theorem jet (hz : z.Well) (e : z.foot = z) :
    d.k.Q z = 0 ∧ ∀ v, difZ d.k.Q z v = 0 :=
  ⟨(congrArg d.k.Q e.symm).trans (clean_foot d.b.loft z),
    difZ_clean ⟨_, (d.holLoft hz).mono (fun _ => Mist.disc standard_scale)⟩ e⟩

omit [Bridge] in
private theorem thin {r : ℝ} {x : K → K × K} {S}
    {t c : K} (a : Arc x) (m : MapsTo x delta (disc longRate t ×ˢ disc r c))
    (g : MapsTo x delta S) :
    (Tor.thin longRate r S).pad.Path x :=
  ⟨⟨a, fun _ ht => ⟨by
      convert (mem_disc.mp (m ht).1).sub (m zero_mem_delta).1 using 1
      rw [sub_sub_sub_cancel_right],
     by convert (mem_disc.mp (m ht).2).sub (m zero_mem_delta).2 using 1
        rw [sub_sub_sub_cancel_right]⟩⟩, g⟩

open Future (nudge)
theorem holF (t c) (h : c ∈ Icc 0.07 2) :
    Hol d.k.f₀ (disc standard.wait t ×ˢ disc (standard.fee c) c) := by
  rw [wait, Port.fee]
  split
  next k =>
    intro x a m
    refine d.form.freq_open.arc ?_
    rw [w] at m
    refine thin a m (fun y hy => ?_)
    obtain ⟨l, u⟩ := nudge ((mem_disc.mp (m hy).2).mono Crest.width_pos.le)
    exact ⟨by karith [l, h.1], by karith [u, k]⟩
  rw [w]
  exact fun _ a m => (d.form.cargo.freq_slow.arc (thin a m (mapsTo_univ ..)))

private theorem farFoot (h : z.Belt) (lo : 0.2 ≤ z.c) (west : z.2.2 0 = -1)
    {y} (m : standard.Mist y z) : y.foot ∈ d.b.Far d.aperture := by
  obtain ⟨wl, wu⟩ := nudge ((m.p.apply 0).mono standard_scale.w_nn)
  have lat := Future.nudge_abs (m.lat.mono standard_scale.w_nn) h.y
  have c := (nudge ((m.c standard_scale h.crown).mono standard_scale.w_nn)).1
  have o := d.opening
  refine ⟨⟨?_, ?_⟩, lat.trans (by karith [o]), ?_, ?_, ?_⟩
  · change _ ≤ -y.2.2 0
    karith [wu, west, o]
  · change -y.2.2 0 ≤ _
    karith [wl, west, o]
  · change _ ≤ y.c
    karith [c, lo, o]
  · change |(3:K)-3| ≤ _
    rw [sub_self, abs_zero, d.scale]
    exact mul_nonneg (by karith [o]) standard_scale.s_pos.le
  · change |(0:K)| ≤ _
    rw [abs_zero, d.scale]
    exact mul_nonneg (mul_nonneg (by karith [o]) standard_scale.s_pos.le) y.I_nonneg

theorem cap (h : z.Belt) (lo : 0.2 ≤ z.c) (west : z.2.2 0 = -1) :
    Hol (fun y => d.k.f₀ (y.1, y.c)) (standard.swell z) ∧
    Hol (fun y => Wind.turn d.k.f₀ (y.1, y.c)) (standard.swell z) :=
  have P {x} (a : Arc x) (m : MapsTo x delta (standard.swell z)) :=
    plot (Spray.swell a m).foot (fun _ ht => d.farFoot h lo west (m ht))
  ⟨fun _ a m => (d.form.cargo.phase.arc (P a m) :),
   fun _ a m => (d.form.yaw_slow.arc (P a m) :)⟩

/-! ## Symmetries -/

theorem fixedA {t φ} (n : Tor.Fixed d.b t φ) (z) :
    d.k.A₀ (z + TS.slide t φ) = d.k.A₀ z := by
  apply rehom_shift (TS.slide_drift ..)
  have e : TS.slide t φ = TS.of t φ 0 0 0 0 0 :=
    Prod.ext rfl (Prod.ext rfl (funext (TS.three rfl rfl rfl)))
  rw [e]
  exact n.face

theorem fixedF {t φ} (n : Tor.Fixed d.b t φ) (q) :
    d.k.f₀ (q.1+t, q.2) = d.k.f₀ q := by
  simpa only [Prod.mk_add_mk, add_zero] using! n.freq (q.1, q.2)

private theorem fixed {t φ i} (n : Tor.Fixed d.b t φ) (hi : IntK i) :
    d.k.Fixed (TS.slide t (2*K.pi*i + φ)) := by
  refine ⟨fun q _ => d.fixedF n q, fun z _ => ?_⟩
  let e := TS.slide 0 (2*K.pi*i)
  have h (k : K) : Slides k 0 := ⟨_, .zero, (zero_mul _).symm⟩
  have u : Slides d.b.optPer e :=
    ⟨h _, TS.three ⟨_, hi, mul_comm ..⟩ (h _) (h _), fun _ => h _⟩
  have v (x) : d.k.A₀ (x+e) = d.k.A₀ x :=
    rehom_shift (TS.slide_drift ..) (d.form.cargo.face.tile u) x
  have : TS.slide t (2*K.pi*i+φ) = TS.slide t φ + e := by
    refine Prod.ext (add_zero _).symm (Prod.ext (funext (TS.three (add_comm ..)
      (add_zero _).symm (add_zero _).symm)) (add_zero _).symm)
  rw [this, ← add_assoc, v, d.fixedA n]

theorem stationary (t φ) : Tor.Fixed day.b t φ := Orb.Chart.OK.fixed ..

open DriftTime
private theorem period0 (j) (hj : IntK j) :
    Tor.Fixed dawn.b (j*standard.step/ratio) (-(DriftTime.yaw*(j*standard.step))) := by
  rw [mul_left_comm DriftTime.yaw, yaw_step, mul_neg, neg_neg, mul_div_assoc, step_ratio,
    ← Donor.OK.short, ← dawn.m, ← Donor.OK.angle, ← mul_assoc, ← mul_div_assoc]
  exact dawn.form.screw j hj

theorem period {t i} (ht : standard.Time t) (hi : IntK i) :
    d.k.Fixed (d.k.move t (2*K.pi*i)) := by
  rw [Helm.move, sub_eq_add_neg]
  refine d.fixed ?_ hi
  cases d
  · exact stationary ..
  rcases ht with ⟨j, hj, rfl|⟨_, rfl⟩⟩
  · rw [Port.period, ← mul_assoc]
    exact period0 _ (hj.mul floats.multiple_int)
  exact period0 _ hj

theorem kit : Kit standard d.k d.r where
  toSound := sound
  scale := rfl
  gap := rfl
  bump := rfl
  rawBump := rfl

  ra := by cases d; exact .one; exact reads_ratio
  rb := by cases d; exact .zero; exact reads_yaw
  rs := standard_scale.reads_s
  rg := standard_scale.reads_gap
  feeA := by cases d; exact .one; exact ratio_unit
  feeB := by cases d; exact .zero; exact yaw_price.mono (one_mul _).le

  drawShift _ h := d.drawShift h
  drawA _ h := d.drawA h.crown
  drawQ _ h := d.drawQ h.crown
  drawF q _ := d.drawF q

  holShift _ h := by rw [w]; exact Tack.Tied.hol _ (band h mem_disc_self)
  holA _ h := d.holA h.well
  holQ _ h := (d.holQ h.well).mono (fun _ => Mist.disc standard_scale)
  holF := d.holF
  cap _ _ h _ west c := d.cap h.belt c west

  home z _ := mem_nhdsZ.mpr ⟨0, fun _ g => rehom_rise _ z (by karith [(nudge g).1])⟩
  jet _ h := d.jet h.well
  fixed _ _ := d.period
  costShift _ h := (Tack.Tied.small _ (band h mem_disc_self)).mono
    (by rw [w]; unfold width; eprice [])

/-! ## The stationary case -/

theorem day_moves (t φ) : day.k.Fixed (day.k.move t φ) :=
  ⟨fun q _ => day.fixedF (stationary _ 0) q, fun z _ => day.fixedA (stationary ..) z⟩

theorem day_A : day.k.A = day.k.A₀ := by
  funext z
  have e := day.fixedA (stationary z.1 (z.2.1 0)) (quiet z)
  rw [← wake, split_wake] at e
  rw [A, ← e, sub_self, mul_zero, add_zero]

theorem day_clock (t) (q) : day.k.f₀ q = day.k.f₀ (t, q.2) :=
  by rw [← day.fixedF (stationary (t-q.1) 0) q, add_sub_cancel]

theorem day_f : day.k.f = day.k.f₀ :=
  funext fun q => by rw [f, ← day_clock 0 q, sub_self, mul_zero, add_zero]

theorem day_freq : day.k.lens.freq = day.k.f₀ := by
  funext q
  show day.k.f (q.1/1, q.2)/1-0*q.2 = _
  simp [day_f]

theorem day_yaw : day.k.yaw = day.b.yawRate := by
  rw [Helm.yaw, day_f]
  rfl

theorem day_spin (t) (q : K × K) : day.k.yaw q = day.k.yaw (t, q.2) := by
  have e (y) : day.k.f (y+(t-q.1, 0)) = day.k.f y := by
    rcases y with ⟨_, _⟩
    simp only [day_f, Prod.mk_add_mk, add_zero]
    exact day.fixedF (stationary _ 0) (_, _)
  have h := d_translate (x:=q) (.of_forall e) (0, 1)
  rw [show q + (t-q.1, 0) = (t, q.2) from Prod.ext (add_sub_cancel ..) (add_zero _)] at h
  exact congrArg Neg.neg h.symm

/-! ## Frequency prices -/

theorem turn (q : K × K) : Price shiftPrice (d.k.f₀ q - day.k.f₀ q) := by
  cases d
  · rw [sub_self]; exact .zero
  exact Actual.OK.freq _

theorem f_gap (t) (q : K × K) :
    Price shiftPrice (d.k.f q - day.k.f (t, q.2)) := by
  rw [day_f, ← day_clock _ q, f, add_sub_right_comm]
  have h : Price shiftPrice (d.k.f₀ (0, q.2)-d.k.f₀ q) := by
    have i := (d.turn (0, q.2)).sub (d.turn q)
    rwa [← day_clock _ q, sub_sub_sub_cancel_right] at i
  exact (d.turn q).add (((price_mask _).mul h).mono (zero_add _).ge)

theorem whole (q) : Hol d.k.f (disc faceRate q) := by
  intro x a m
  have h := d.form.cargo.freq.hol q a m
  have i := d.form.cargo.freq.hol (0, q.2) ((Arc.const 0).pair a.snd)
    (fun _ ht => (mem_disc.mp mem_disc_self).pair (mem_disc.mp (m ht)).snd)
  have b : 0 ≤ faceRate := by unfold faceRate; eprice []
  exact h.add ((hol_mask _ a.snd (fun _ ht => (mem_disc.mp (m ht)).snd.mono b)).mul (i.sub h))

theorem yaw_gap (t) (q : K × K) :
    Price (1.99*s 800) (d.k.yaw q - day.k.yaw (t, q.2)) := by
  rw [← day_spin t q]
  unfold Helm.yaw Wind.turn
  have a : HolAt d.k.f q := ⟨_, d.whole q⟩
  have b : HolAt day.k.f q := ⟨_, day.whole q⟩
  rw [← neg_sub', ← a.difZ_sub b]
  exact ((( (d.whole q).sub (day.whole q)).price_difZ_disc (fun y _ => d.f_gap y.1 y)
    mem_disc_self (Price.zero.pair Price.one)).mono (by unfold faceRate; eprice [])).neg

omit [Bridge] in
theorem weight_bounds : (weight : K) ∈ Icc 0.18 0.2 :=
  by
    have p : (0:K) ≤ weight := by unfold weight; kgrow []
    have e : (weight:K)^2 = 1/27 := by rw [weight, inv_pow, K.sq_sqrt (by karith), one_div]
    exact ⟨(sq_le_sq₀ (by karith) p).mp (by karith [e]),
      (sq_le_sq₀ p (by karith)).mp (by karith [e])⟩

theorem f_cost (q) : Price T.sVal (d.k.f q-weight) := by
  have f : Price T.sVal (day.k.f q-weight) := by
    rw [day_f, weight, ← one_div]
    exact day.form.freq q
  have h := ((d.f_gap q.1 q).mono (by eprice [] : T.sVal ≤ shiftPrice)).add f
  rwa [Prod.mk.eta, sub_add_sub_cancel] at h

theorem f_price (q) : Price 0 (d.k.f q) := by
  kgrow [d.f_cost q, weight_bounds.1, weight_bounds.2]

theorem yaw_cost (q) : Price (s 295) (d.k.yaw q) := by
  have f : Price (s 295) (day.k.yaw (q.1, q.2)) := by rw [day_yaw]; exact day.form.yaw q
  kgrow [d.yaw_gap q.1 q, f]

theorem stock : Stock standard d.k d.r :=
  ⟨d.kit, fun _ _ _ => d.f_price _, fun _ _ _ => (d.yaw_cost _).mono (by eprice [])⟩

theorem ratio : Price (0.8*s 800) (d.k.a-1) := by
  cases d
  · exact (sub_self (1:K)).symm ▸ Price.zero
  exact ratio_price

theorem fee : Price (s 800) d.k.b := d.kit.feeB.mono (one_mul _).ge

/-- Dividing by ratio scarcely affects the result. -/
theorem divide {y} (h : Price 0 y) :
    Price (0.8*s 800) (y/d.k.a-y) := by
  rw [div_sub' d.kit.feeA.ne_zero, show y - _ = -y*(d.k.a-1) by karith]
  exact ((h.neg.mul d.ratio).div d.kit.feeA.low).mono (by karith)

variable {q : K × K}

theorem freq_gap (h : Price 0 q.2) :
    Price (0.8*s 800) (d.k.lens.freq q - day.k.lens.freq q) := by
  rw [day_freq, ← day_f]
  change Price _ (d.k.f _/d.k.a-d.k.b*q.2 - _)
  rw [sub_right_comm]
  refine Price.sub ?_ ((d.fee.mul h).mono (by eprice []))
  rw [← sub_add_sub_cancel _ (d.k.f (q.1/d.k.a, q.2)) _]
  exact (d.divide (d.f_price _)).add ((d.f_gap q.1 _).mono (by eprice []))

theorem f_variation (t) (q) :
    Price shiftPrice (d.k.f q - d.k.f (t, q.2)) :=
  by simpa only [sub_sub_sub_cancel_right] using
    (d.f_gap t q).sub (d.f_gap t (t, q.2))

theorem variation (t) (q) :
    Price shiftPrice (d.k.lens.freq q - d.k.lens.freq (t, q.2)) := by
  change Price _ (d.k.f _/d.k.a-d.k.b*q.2 - (d.k.f _/d.k.a-d.k.b*q.2))
  rw [sub_sub_sub_cancel_right, ← sub_div]
  exact ((d.f_variation _ _).div d.kit.feeA.low).mono (by karith)

theorem freq_cost (h : Price 0 q.2) : Price T.sVal (d.k.lens.freq q-weight) := by
  have i : Price T.sVal (day.k.lens.freq q-weight) := by
    rw [day_freq, ← day_f]; exact day.f_cost q
  rw [← sub_add_sub_cancel _ (day.k.lens.freq q) _]
  exact ((d.freq_gap h).mono (by eprice [])).add i

theorem speed_cost (h : q.2 ∈ Icc 0.07 2) : Price (s 295) (d.k.lens.speed q) := by
  rw [d.kit.speed h]
  exact (((d.yaw_cost _).div d.kit.feeA.low).mono (by karith)).add (d.fee.mono (by eprice []))

theorem speed (h : q.2 ∈ Icc 0.15 2) :
    d.k.lens.speed q = d.b.yawRate (q.1/d.k.a, q.2) / d.k.a + d.k.b := by
  rw [d.kit.speed ⟨by karith [h.1], h.2⟩, d.k.yaw_high (q:=(q.1/d.k.a, q.2)) h.1]
  rfl

attribute [local irreducible] HasDifZ difZ

theorem twist (h : q.2 ∈ Icc 0.2 0.3) :
    difZ d.k.lens.speed q (0, 1) =
      difZ d.b.yawRate (q.1/d.k.a, q.2) (0, 1) / d.k.a := by
  have hf : HolAt d.b.freq (q.1/d.k.a, q.2) := ⟨_, d.form.cargo.freq.hol _⟩
  have hg : HolAt d.b.yawRate (q.1/d.k.a, q.2) := (hf.holAt_difZ_const _).neg
  have i : HasDifZ (fun y => (y.1/d.k.a, y.2)) q (0, 1) (0, 1) := by
    simp only [div_eq_mul_inv]
    have j := HasDifZ.id (x:=q) (v:=(0, 1))
    exact ((j.fst.mul (.const _)).congr_value (by simp)).pair j.snd
  apply HasDifZ.difZ
  refine ((((i.comp hg).mul (.const d.k.a⁻¹)).add (.const d.k.b)).congr_value
    (by simp [div_eq_mul_inv])).congr (mem_nhdsZ.mpr ⟨0, fun y m => ?_⟩)
  have n := nudge (mem_disc.mp m).snd
  simp only [mem_ofPred]
  rw [d.speed ⟨by karith [n.1, h.1], by karith [n.2, h.2]⟩]
  simp only [div_eq_mul_inv]

private theorem clear {x y z l p} (hy : 0 < y) (low : Low p y)
    (c : l ∈ Icc (0.02:K) 0.3) (h : High p (x-l*y)) (hz : High p z) :
    x/d.k.a + z ∈ Ioo (y/1000) y := by
  have a : d.k.a ∈ Icc 0.9 1.1 :=
    let i := nudge (d.ratio.high (by eprice []))
    ⟨by karith [i.1], by karith [i.2]⟩
  have pos : 0 < d.k.a := by karith [a.1]
  have i : |x-l*y| ≤ y/1000 := by kgrow [h, hy, low]
  have j : |z| ≤ y/1000 := by kgrow [hz, hy, low]
  have e : x/d.k.a ∈ Ioo (y/100) (y/2) :=
    ⟨(lt_div_iff₀ pos).mpr (by karith [(abs_le.mp i).1, c.1*hy, a.2*hy, hy]),
     (div_lt_iff₀ pos).mpr (by karith [(abs_le.mp i).2, c.2*hy, a.1*hy, hy])⟩
  exact ⟨by karith [e.1, (abs_le.mp j).1, hy], by karith [e.2, (abs_le.mp j).2, hy]⟩

theorem fitsFreq (hq : q ∈ standard.freqDom) : FitsFreq standard d.k.lens q := by
  have b := sound.belt hq
  refine ⟨?_, fun h => ?_⟩
  · rw [standard_pow]
    have p : Price 0 q.2 := by kgrow [b.1, b.2]
    kgrow [d.freq_cost p, d.speed_cost b]
  let i := (q.1/d.k.a, q.2)
  have hi : i.2 ∈ Icc 0.07 0.4 := ⟨by karith [h.1], by karith [h.2]⟩

  have u := standard_scale.s_pos
  have l : Low T.sVal standard.s := by rw [standard_s]; kgrow []
  constructor
  · rw [d.speed ⟨by karith [h.1], b.2⟩]
    have a := d.form.precession i hi
    rw [d.scale] at a
    have v : 1 ≤ (3:K).sqrt :=
      (sq_le_sq₀ zero_le_one (K.sqrt_nonneg _)).mp (by rw [K.sq_sqrt (by karith)]; karith)
    have w : (3:K).sqrt ≤ 2 := (K.sqrt_le_left (by karith)).mpr (by karith)
    exact d.clear u l ⟨by karith [v], by karith [w]⟩ (a.high (by eprice []))
      (d.fee.high (by eprice []))
  · rw [d.twist ⟨by karith [h.1], by karith [h.2]⟩, ← neg_div, ← add_zero (- _ / _)]
    have a := d.form.twist i hi
    rw [d.scale, nu, one_div, ← weight] at a
    have l' : Low (2*T.sVal) (standard.s^2) := by kgrow [l]
    exact d.clear (pow_pos u _) l'
      ⟨by karith [weight_bounds.1], by karith [weight_bounds.2]⟩
      (a.high (by eprice [])) .zero

/-! ## Motion off station

Some useful prices already follow for changes from the stationary
mixed generator. We record in particular `compare_grad`, for
use with small displacements modulo longitude and time.
-/

omit [Bridge] in
theorem single (i : Fin 3) : Price 0 (Pi.single i 1 : KV 3) := by
  intro j
  rw [Pi.single_apply]
  split
  · exact Price.one
  · exact Price.zero

theorem grad_cost {f : TS K → K} {r p} (h : Hol f (disc r z))
    (i : ∀ y ∈ disc r z, Price p (f y)) {y} (g : y ∈ disc r z) :
    Price (p-r) (gradTS f y) :=
  have j {v} (b : Price 0 v) := (h.price_difZ_disc i g b).mono
    (show p-r ≤ p+0-r by karith)
  (j (.pair .one .zero)).pair (Price.pair
    (fun i => j (.pair .zero (.pair (single i) .zero)))
    (fun i => j (.pair .zero (.pair .zero (single i)))))

theorem grad_sub {f g : TS K → K} (h : HolAt f z) (i : HolAt g z) :
    gradTS (f-g) z = gradTS f z - gradTS g z :=
  Prod.ext (h.difZ_sub i _) (Prod.ext (funext fun _ => h.difZ_sub i _) (funext fun _ => h.difZ_sub i _))

theorem effort (hz : z.Crown) : Price 0 (d.k.A₀ z) :=
  (hz.unit.price.neg.mul (d.form.cargo.face.price z.west)).mono (by karith)

theorem face_gap (z) : Price shiftPrice (d.b.face z-day.b.face z) := by
  cases d
  · rw [sub_self]; exact Price.zero
  exact Actual.OK.face z

theorem effort_gap (hz : z.Crown) : Price shiftPrice (d.k.A₀ z-day.k.A₀ z) := by
  change Price _ (-z.2.2 0 * d.b.face z.west - -z.2.2 0 * day.b.face z.west)
  rw [← mul_sub]
  exact (hz.unit.price.neg.mul (d.face_gap z.west)).mono (by karith)

theorem mask_gap (hz : z.Crown) : Price shiftPrice (d.k.A z-day.k.A z) := by
  rw [Helm.A, Helm.A, add_sub_add_comm, ← mul_sub, sub_sub_sub_comm]
  exact (d.effort_gap hz).add (((price_mask _).mul
    ((d.effort_gap (quiet_crown hz)).sub (d.effort_gap hz))).mono (by karith))

theorem discA (hz : Chest z) : Hol d.k.A (disc width z) := by
  rw [← w]
  exact (d.kit.hol_A hz).mono (fun _ => Mist.disc standard_scale)

theorem atA (hz : Chest z) : HolAt d.k.A z := ⟨_, d.discA hz⟩

theorem grad_gap (hz : Chest z) :
    Price (shiftPrice-width) (gradTS d.k.A z - gradTS day.k.A z) := by
  rw [← grad_sub (d.atA hz) (day.atA hz)]
  exact grad_cost ((d.discA hz).sub (day.discA hz))
    (fun _ g => d.mask_gap (hz.crown.near ((mem_disc.mp g).mono Crest.width_pos.le))) mem_disc_self

theorem day_shift (z : TS K) (t φ) : day.k.A (z+TS.slide t φ) = day.k.A z := by
  rw [day_A]; exact day.fixedA (stationary ..) _

theorem grad_quiet (z : TS K) : gradTS day.k.A z = gradTS day.k.A (quiet z) :=
  (congrArg (gradTS day.k.A) (split_wake z).symm).trans
    (gradTS_shift (.of_forall fun x => day_shift x _ _))

theorem compare_grad {y} {p : ℝ} (hz : Chest z) (hp : width < p)
    (hp' : p ≤ shiftPrice) (i : Price p (quiet z - quiet y)) :
    Price (p-2*width) (gradTS d.k.A z - gradTS day.k.A y) := by
  rw [← sub_add_sub_cancel _ (gradTS day.k.A z) _]
  refine Price.add ((d.grad_gap hz).mono (by karith [hp', Crest.width_pos])) ?_
  have k := hz.hush
  have h : Hol (gradTS day.k.A) (disc width (quiet z)) := by
    rw [← w]
    exact (day.kit.hol_grad k).mono (fun _ => Mist.disc standard_scale)
  have a (x) (g : x ∈ disc width (quiet z)) : Price 0 (day.k.A x) := by
    rw [day_A]
    exact day.effort (k.crown.near ((mem_disc.mp g).mono Crest.width_pos.le))
  rw [grad_quiet z, grad_quiet y]
  exact (h.price_sub_disc (fun _ => grad_cost (day.discA k) a) mem_disc_self
    (i.high hp).sub_symm i).mono (by karith)

theorem still (hz : Chest z) (t φ) :
    difZ day.k.A z (TS.slide t φ) = 0 := by
  have i (x : K) : day.k.A (z+x • TS.slide t φ) = day.k.A z := by
    rw [show x • TS.slide t φ = TS.slide (x*t) (x*φ) from
      Prod.ext rfl (Prod.ext (funext (TS.three rfl (mul_zero _) (mul_zero _))) (smul_zero _)), day_shift]
  have a : HasDifZ (fun x : K => z+x • TS.slide t φ) 0 1 (TS.slide t φ) :=
    ((HasDifZ.const z).add (HasDifZ.id.smul (.const _))).congr_value (by simp)
  have b := a.comp (g:=day.k.A) (by simp only [zero_smul, add_zero]; exact day.atA hz)
  simpa only [zero_smul, add_zero] using b.uniq ((HasDifZ.const _).congr (.of_forall fun x => (i x).symm))

theorem day_time (hz : Chest z) : (gradTS day.k.A z).1 = 0 := by
  have g := still hz 1 0
  rw [show TS.slide 1 0 = (1, 0, 0) from
    Prod.ext rfl (Prod.ext (funext (TS.three rfl rfl rfl)) rfl)] at g
  exact g

theorem day_phi (hz : Chest z) : (gradTS day.k.A z).2.1 0 = 0 := by
  have e : TS.slide 0 1 = (0, Pi.single 0 1, 0) := by
    refine Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)
    change vec3 1 0 0 i = (Pi.single 0 1 : KV 3) i
    rw [Pi.single_apply]
    fin_cases i <;> rfl
  exact show difZ _ _ _ = 0 from e ▸ still hz 0 1

end Trip

end

/-! ## Real twist and installation -/

open Ultra ZoomCalc G Filter Set
open scoped FastInstances Gear Stores Quick

variable [Request] [Design] [Block]

namespace Voyage

variable [Bell] [AlmanacTables] [Morn] [Tack] [Aurora] [Orb.Chart]
  [Outer] [Donor] [Keel] [Tor.Actual] [Marked]

/-- Raw transplant for actual donor; patch given by table choice;
stationary model by transplant of stationary chart. -/
@[instance_reducible] def install : Legacy where
  lens := raw.lensR
  patch := Marked.raw
  static := classic.lens
  clear := bright

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Harbor.Voyage.install

end Voyage

open Voyage
open scoped Bridge
attribute [local instance] install

namespace Twist
open scoped ContDiff

variable [Bridge]

def rawFreq [UIdx] := Voyage.raw.freqR

def Bounds [UIdx] (f : ℝ → ℝ) (c : ℝ) : Prop :=
  f c ∈ Icc 0.1 0.3 ∧
  -deriv f c ∈ Icc (photonWidth / 1000) photonWidth ∧
  deriv (deriv f) c ∈ Icc (photonWidth ^ 2 / 1000) (photonWidth ^ 2)

section
variable [UIdx]

theorem smooth (h : Future.Radio) : ContDiff ℝ ∞ rawFreq := by
  unfold rawFreq Helm.freqR Helm.fR Helm.maskR
  have a : ContDiff ℝ ∞ Voyage.raw.f₀ := h.freq
  fun_prop

theorem periodic (h : Future.Radio) (t c) :
    rawFreq (t+period, c) = rawFreq (t, c) := by
  have e : period/raw.a = Donor.raw.period / Donor.raw.m := by
    rw [div_eq_iff (by change watch.a ≠ 0; karith [h.a.1]), mul_comm]
    exact h.clock.symm
  have k : raw.f₀ (t/raw.a + Donor.raw.period / Donor.raw.m, c) = raw.f₀ (t/raw.a, c) :=
    h.repeat_freq (_, c)
  simp only [rawFreq, Helm.freqR, Helm.fR, add_div, e, k]

omit [Bridge] [Request] [Design] [Block] [UIdx] in
theorem vertical {f : ℝ × ℝ → ℝ} (h : ContDiff ℝ ∞ f) (t c) :
    deriv (fun y => f (t, y)) c = fderiv ℝ f (t, c) (0, 1) :=
  ((h.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _
    ((hasDerivAt_const c t).prodMk (hasDerivAt_id _))).deriv

def rate (q : ℝ × ℝ) := -fderiv ℝ rawFreq q (0, 1)

theorem second (h : Future.Radio) (t c) :
    deriv (deriv (fun y => rawFreq (t, y))) c = -fderiv ℝ rate (t, c) (0, 1) := by
  have a : ContDiff ℝ ∞ rate :=
    (((smooth h).fderiv_right (by simp)).clm_apply contDiff_const).neg
  rw [show deriv (fun y => rawFreq (t, y)) = fun y => -rate (t, y) by
       funext y; rw [vertical (smooth h), rate, neg_neg],
      deriv.fun_neg, vertical a]

theorem done (h : Future.Radio) (pos : 0 < period)
    (b : ∀ q : ℝ × ℝ, q.1 ∈ Icc 0 period → q.2 ∈ Icc 0.239 0.241 →
      Bounds (fun y => rawFreq (q.1, y)) q.2) : Legacy.RealTwist where
  smooth _ _ _ := (smooth h).contDiffAt
  periodic _ _ _ := periodic h _ _
  bounds c hc t := by
    obtain ⟨j, g, _⟩ := existsUnique_add_zsmul_mem_Ico pos t 0
    rw [zero_add] at g
    change Bounds (fun y => rawFreq (t, y)) c
    have p (y) : Function.Periodic (fun x => rawFreq (x, y)) period :=
      fun _ => periodic h _ y
    rw [show (fun y => rawFreq (t, y)) = _ from (funext fun y => (p y).zsmul j t).symm]
    exact b (_, c) ⟨g.1, g.2.le⟩ hc

end

open Trip

private theorem value {q : K × K} (h : Price 0 q.2) :
    dawn.k.lens.freq q ∈ Ioo 0.1 0.3 :=
  have n := Future.nudge ((dawn.freq_cost h).high (by eprice []))
  ⟨by karith [n.1, weight_bounds.1], by karith [n.2, weight_bounds.2]⟩

private theorem test {q : K × K} {x : Hy (ℝ × ℝ)} (r : Reads q x)
    (h : q.2 ∈ Icc 0.239 0.241) :
    Ev (Bounds (fun y => rawFreq (x.1, y)) x.2) := by
  have g : q ∈ standard.freqDom :=
    ⟨by karith [h.1], by karith [h.2, sq_nonneg standard.gap]⟩
  obtain ⟨⟨l, u⟩, m, v⟩ := (dawn.fitsFreq g).2 h
  obtain ⟨a, b⟩ := value (q:=q) (by kgrow [h.1, h.2])
  have f : DrawsAt dawn.k.lens.freq rawFreq q := dawn.kit.draw_freq (sound.within g)
  have d : DrawsAt dawn.k.lens.speed rate q :=
    (f.difZ (Reads.zero.pair Reads.one)).neg
  have A := f.reads r
  have B := d.reads r
  have C := (d.reads_difZ r (Reads.zero.pair Reads.one)).neg
  have s : Reads standard.s photonWidth := standard_scale.reads_s
  filter_upwards [Future.radio, (readsScientific ..).ev_lt A a, A.ev_lt (readsScientific ..) b,
    (s.div (.ofNat _) (by karith)).ev_lt B l, B.ev_lt s u,
    ((s.pow 2).div (.ofNat _) (by karith)).ev_lt C m, C.ev_lt (s.pow 2) v] with i h a b l u m v
  rw [Bounds, vertical (smooth h), second h]
  exact ⟨⟨a.le, b.le⟩, ⟨l.le, u.le⟩, m.le, v.le⟩

theorem real : Ev Legacy.RealTwist := by
  have b : Ev (∀ x : ℝ × ℝ, x.1 ∈ Icc 0 period → x.2 ∈ Icc 0.239 0.241 →
      Bounds (fun y => rawFreq (x.1, y)) x.2) :=
    ev_forall.mpr fun x => ev_imp.mpr fun t => ev_imp.mpr fun c =>
      have a := (sound.reads_period.moderate.of_bound (.of_le t.left t.right)).reads
      have r := ((Moderate.const 0.241).of_bound (.of_le
        (c.left.mono fun l => le_trans (by karith) l) c.right)).reads
      test (x:=x) (a.pair r) ⟨(readsScientific ..).le r c.left, r.le (readsScientific ..) c.right⟩
  filter_upwards [Future.radio, b] with i h g
  exact done h (by rw [← h.clock]; exact mul_pos (by karith [h.a.1]) h.per_pos) g

end Twist

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor
