module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Force.Radiant
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.CapsAuxDesc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APISymbolSeed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Strip.Parity

/-!
# The drive program (`ok`)

Consequences of localization and the microlocal estimates on each
`Flare`: support of the pre-tapered wave up to negligible tails,
and all `Fuel` estimates on the actual source drives.

Also the comparison of inversion-odd low force with empty-background
auxiliary impulse (`parity_low`), and auxiliary regularity (`rosy`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Force

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open scoped Ultra.Grow
open Ultra Micro RM Years Action MeasureTheory Set Filter Action.Strip Lamp Gauge
open scoped Real Years.TimePrice FastInstances FastInstances.Normed

/-! ## Adding estimates -/

structure Bulk (q : Gauge Wave) : Prop where
  zero : q 0 0
  mono {u r s} : q u r → r ≤ s → q u s
  add {u v r s} : q u r → q v s → q (u+v) (r+s)

lemma accumulate {q : Gauge Wave} (b : Bulk q) (f : ℕ → Wave)
    {s : Finset ℕ} (hs : s.Nonempty) :
    ∃ i ∈ s, ∀ r, q (f i) r → q (∑ j ∈ s, f j) (s.card * r) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simp
  | cons i s hi hs ih =>
    obtain ⟨j, hj, l⟩ := ih
    simp only [Finset.sum_cons, Finset.card_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    by_cases h : ∀ r, q (f i) r → q (f j) r
    · refine ⟨i, by simp, fun r g => ?_⟩
      rw [add_comm _ r]; exact b.add g (l r (h _ g))
    · push Not at h
      obtain ⟨r, hi, hj'⟩ := h
      refine ⟨j, by simp [hj], fun t g => ?_⟩
      have e : r ≤ t := le_of_not_ge fun k => hj' (b.mono g k)
      rw [add_comm _ t]; exact b.add (b.mono hi e) (l t g)

variable [Request] [Design] [Scene] {hot : Bool}

section

variable [Kit] [KitBasic] [KitCost] [JointAPI] [BaseAPI] [RoughAPI] [GlideAPI] [Sparse]

lemma build {q : Hy (Gauge Wave)} (b : ∀ [UIdx], Bulk q) {B : Hy ℝ}
    (seed : ∀ {a} {p : Hy ℝ} {u : Hy Wave}, Flare a hot p u → u ≲g[faint, q] B)
    {x : Hy (CField Ix.State)} (hx : Ember tone (@x)) :
    pre hot x ≲g[faint, q] B := by
  have g {p : Hy ℝ} (hp : Ev (Stair hot p)) : step p x ≲g[faint, q] B := by
    induction hx with
    | gen h k => exact seed (spark insert hp (h.mono Cost.tone_faint) k)
    | zero => exact ⟨0, .of_forall (by intro; simp only [step, map_zero, smul_zero]; exact b.zero), by ugrow []⟩
    | @add x y _ _ a c =>
      obtain ⟨r, h, i⟩ := a
      obtain ⟨s, k, l⟩ := c
      refine ⟨r+s, ?_, by ugrow [i, l]⟩
      filter_upwards [h, k] with _ h k
      rw [step, map_add, map_add, smul_add]
      exact b.add h k
    | congr _ e h => exact h.congr (e.mono fun z => congrArg _ z)
  have t : Ev (∃ i : ℕ, Stair hot (dial i) ∧ ∀ r, q (step (dial i) x) r →
      q (pre hot x) ((bank hot).card * r)) := by
    filter_upwards [levels hot] with _ l
    rw [pre_sum l]
    obtain ⟨i, h, e⟩ := accumulate b (fun j => step (dial j) x)
      (s := bank hot) (Finset.nonempty_Ico.mpr l.order)
    exact ⟨i, .of_rung l h, e⟩
  obtain ⟨_, h⟩ := ev_exists.mp t
  obtain ⟨r, k, u⟩ := g (h.mono And.left)
  exact ⟨_, (h.and k).mono (fun ⟨a, c⟩ => a.2 r c), by ugrow [u, few_rungs hot]⟩

end

/-! ## The final time taper -/

def ash [UIdx] (u : Wave) := u - loop (draw u)

def ashMeasure [UIdx] : Gauge Wave := ⟨fun u => Ball 1 (ash u)⟩

lemma draw_zero [UIdx] (t : ℝ) : draw 0 t = 0 := by simp [draw]

lemma draw_add [UIdx] (t : ℝ) (u v : Wave) :
    draw (u+v) t = draw u t + draw v t := by simp [draw, smul_add]

lemma ash_bulk [UIdx] : Bulk ashMeasure where
  zero := by
    change Ball _ (ash _) _
    simp only [ash, Lamp.loop, draw_zero]
    rw [show (fun _ : ℝ => (0:Record)) = 0 from rfl, map_zero, sub_zero]
    exact .zero
  mono h k := Ball.mono h k
  add {u v} _ _ h k := by
    have e : ash (u+v) = ash u + ash v := by
      unfold ash loop
      rw [show (fun t => draw (u+v) (foldTime t)) =
        (fun t => draw u (foldTime t)) + (fun t => draw v (foldTime t)) by
          funext t; exact draw_add .., map_add]
      abel
    change Ball _ (ash _) _
    rw [e]
    exact Ball.add h k

section
variable [BaseAPI] [JointAPI] [TimeAPI]

lemma ash_rep [UIdx] {p u} (hu : Chime hot p u) (c : Clear) (h : Continuous veil) :
    CRep (ash u) (fun x => (1 - veil x) • toFn u x) := by
  have m := CRep.to_fn (hu.fin.fits _)
  have g := (cm_toFn_fin hu.fin).continuous
  have z : CRep (loop (draw u)) (scale veil (toFn u)) := by
    have l : MemLp (scale veil (toFn u)) 2 cylVol := cyl_mem (h.smul g)
    have y : loop (draw u) = coeff (scale veil (toFn u)) := by
      rw [← byTime_scoeff (l.integrable (by norm_num))]
      apply byTime_congr
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [len_eq] at ht
      rcases c.wrap (show t ∈ _ from ⟨by linarith [ht.1], by linarith [ht.2, c.start]⟩) with e|e
      · rw [e]
        have eq : (fun q => scale veil (toFn u) (t, q)) = fun q => song u (t, q) := by
          change (fun q => veilLine (foldTime t) • _) = _
          rw [e]; rfl
        rw [eq]; exact (song_rep hu t).coeff_eq.symm
      · have k : veilLine (foldTime t) = 0 := veilLine_early (foldTime t, 1) e.2
        change veilLine (foldTime t) • _ = scoeff (fun q => veilLine (foldTime t) • toFn u (t, q))
        simp only [k, zero_smul]
        exact (map_zero scoeff).symm
    exact ⟨fun x => congrArg₂ (· • ·) (wind_per _ x) (m.per x), l, y.symm⟩
  simp only [sub_smul, one_smul]
  exact m.sub z

variable [RoughAPI] [Sparse]

lemma Flare.ash_cost {p : Hy ℝ} {a} {u : Hy Wave} (F : Flare a hot p u)
    (n : ℕ) : u ≲g[faint, ashMeasure] (floorR hot ^ n)⁻¹ := by
  change OBall _ 1 (ash u) _
  refine ((cyl_iff ?_).mp (F.time_tail n)).trans ?_
  · filter_upwards [F.chime, clear_ev, veil_coeff.cont] with _ x c h
    exact ash_rep x c h
  · have k : Ev (floorR hot ≤ p) :=
      F.chime.mono fun c => le_trans (by unfold floorR; linarith only [c.stair.levels.high]) c.stair.lo
    price [floor_one hot, k]

variable [Kit] [KitBasic] [KitCost] [GlideAPI]

lemma ash_moot {x : Hy (CField Ix.State)} (hx : Ember tone x) (hot : Bool) :
    Moot (ash (pre hot x)) :=
  extinguish ((floor_one hot).mono fun k => zero_lt_one.trans_le k) (floor_hi hot)
    (fun n => build ash_bulk (fun F => F.ash_cost n) hx)

end

/-! ## Listening to a family of observables -/

def hear [UIdx] (X : ℝ → Disc) (u : Wave) (t : ℝ) : Record :=
  X t (draw u t)

def ear [UIdx] (X : ℝ → Disc) : Gauge Wave :=
  ⟨fun u r => ∃ g : ESU → Pitch, (∀ t, SRep (hear X u t) (fun q => g (t, q))) ∧ L2 cylVol g r⟩

section

variable [UIdx] [BaseAPI]

lemma ear_bulk (X : ℝ → Disc) : Bulk (ear X) where
  zero := by
    refine ⟨0, fun t => ?_, ball.lzero⟩
    rw [hear, draw_zero, map_zero]
    exact SRep.zero
  mono := fun ⟨g, h, k⟩ l => ⟨g, h, k.lmono l⟩
  add := by
    rintro u v _ _ ⟨g, h, k⟩ ⟨f, i, j⟩
    refine ⟨g+f, fun t => ?_, k.ladd j⟩
    rw [hear, draw_add, map_add]
    exact (h t).add (i t)

lemma ear_bound {X : ℝ → Disc} {u : Wave} {r : ℝ} (c : Clear) (h : ear X u r) :
    timeSize (hear X u) ≤ √(Fintype.card WaveIx) * r := by
  obtain ⟨g, k, w⟩ := h
  obtain ⟨a, b, l⟩ := w.lslice
  have h : L2 timeVol (fun t => wnorm 1 (hear X u t)) (√(Fintype.card WaveIx) * r) := by
    refine b.lscale_ae (by positivity) ?_
    filter_upwards [l] with t i
    rw [Real.norm_of_nonneg (wnorm_nonneg ..), ← (k t).coeff_eq]
    refine (wnorm_scoeff_le (k t).memLp).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [lp_two_eq (k t).memLp.aestronglyMeasurable]
    exact Real.sqrt_le_iff.mpr ⟨norm_nonneg _, by simpa using i.lintegral_sq⟩
  have z : L2 volume (fun t => wnorm 1 (hear X u t)) (√(Fintype.card WaveIx) * r) := by
    refine (h.lindicator measurableSet_Ioc).ldom (fun t => ?_)
    by_cases f : t ∈ Ioc (0:ℝ) Period.len
    · rw [indicator_of_mem f]
    have v : veilLine t = 0 := veilLine_early (t, 1) (fun h => f
      ⟨(c.day h).1, by rw [len_eq]; exact (c.into h).2⟩)
    rw [hear, draw, v, zero_smul, map_zero, wnorm_zero, norm_zero]
    exact norm_nonneg _
  exact Real.sqrt_le_iff.mpr ⟨z.1, by simpa using z.lintegral_sq⟩
end

lemma ear_of {X : Hy (ℝ → Disc)} {u : Hy Wave} {g : Hy (ESU → Pitch)} {B : Hy ℝ}
    (j : Ev (∀ t, SRep (hear X u t) (fun q => g (t, q))))
    (k : g ≲g[faint, L2 cylVol] B) : u ≲g[faint, ear X] B :=
  let ⟨r, i, l⟩ := k
  ⟨r, (j.and i).mono (fun ⟨a, b⟩ => ⟨g, a, b⟩), l⟩

variable [BaseAPI] [JointAPI] [Sparse] [RoughAPI]

section
variable [Kit] [KitBasic] [KitCost] [GlideAPI]

lemma listens {x : Hy (CField Ix.State)} (hx : Ember tone x)
    {X : Hy (ℝ → Disc)} {B : Hy ℝ}
    (seed : ∀ {a} {p : Hy ℝ} {u : Hy Wave}, Flare a hot p u → u ≲g[faint, ear X] B) :
    timeSize (fun t => X t (draw (pre hot x) t)) ≲[faint] B := by
  change timeSize (hear X (pre hot x)) ≲[faint] B
  obtain ⟨r, h, i⟩ := build (ear_bulk X) seed hx
  have k := (clear_ev.and h).mono fun ⟨c, h⟩ => And.intro (Real.sqrt_nonneg
    (∫ t, wnorm 1 (hear X (pre hot x) t) ^2)) (ear_bound c h)
  change Ev (0 ≤ timeSize _ ∧ _) at k
  ugrow [i, k]

end

variable [TimeAPI]

lemma Flare.raw {p : Hy ℝ} {a} {u : Hy Wave} (F : Flare a hot p u) :
    u ≲g[faint, ear 1] 1 := by
  refine ear_of (g := song u) ?_ ?_
  · exact F.chime.mono (fun c t => by rw [hear, Pi.one_apply, MatOp.one_ap]; exact song_rep c t)
  · refine F.size.ldom (fun x => faint.of_bound (.of_le (.of_forall (norm_nonneg _)) (.of_forall ?_)))
    intro
    rw [song, norm_smul, Real.norm_of_nonneg (veilLine_mem _).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (veilLine_mem _).2

variable [Pace] [Timing] [WGeo.Yard] [Optic.Geometry] [KernelAPI]
  [SnapAPI] [SpectralAPI] [Cups] [CupsAPI]

omit [BaseAPI] [JointAPI] [Sparse] [RoughAPI] [TimeAPI] [Pace] [Timing]
  [WGeo.Yard] [Optic.Geometry] [KernelAPI] [SnapAPI] [SpectralAPI] [Cups] [CupsAPI] in
lemma error_pos (hot : Bool) : Ev (0 < launchError hot) := by unfold launchError; price []

variable [Kit] [KitBasic] [KitCost] [GlideAPI]

lemma fuel_of {x : Hy (CField Ix.State)} (hx : Ember tone x)
    (good : Ev (Source hot (draw (pre hot x)))) : Fuel hot (draw (pre hot x)) where
  good := good
  size := by
    simpa only [Pi.one_apply, MatOp.one_ap] using listens (hot := hot) hx (fun F => F.raw)
  caught := by
    have k : timeSize (fun t => Cups.J hot 1 t (draw (pre hot x) t) - draw (pre hot x) t)
        ≲[faint] miss hot := by
      have v : ∀ {a} {p : Hy ℝ} {u : Hy Wave}, Flare a hot p u →
          u ≲g[faint, ear (Cups.J hot 1 - 1)] miss hot := by
        intro a p u F
        refine ear_of ?_ F.caught
        filter_upwards [F.chime, (jView plain F.high hot).reg] with _ c k t
        rw [hear, Pi.sub_apply, Pi.one_apply, MatOp.sub_ap, MatOp.one_ap]
        exact (see_rep c _ _ (k t)).sub (song_rep c t)
      simpa only [Pi.sub_apply, Pi.one_apply, MatOp.sub_ap, MatOp.one_ap] using listens hx v
    price [k, miss_small hot, error_pos hot]
  z b i := by
    have k : timeSize (fun t => Cups.Z hot b i t (draw (pre hot x) t)) ≲[faint] zCost := by
      apply listens hx
      intro a p u F
      refine ear_of ?_ (F.z_cost b i)
      filter_upwards [F.chime, (zView F.high hot b i).reg] with _ c k t
      exact see_rep c _ _ (k t)
    price [k, zCost_small]
  angle f hf hb := by
    have k : timeSize (fun t => Cups.J hot f t (draw (pre hot x) t))
        ≲[faint] √(area f) + miss hot := by
      apply listens hx
      intro a p u F
      refine ear_of ?_ (F.j_cost hf hb)
      filter_upwards [F.chime, (jView hf F.high hot).reg] with _ c l t
      exact see_rep c _ _ (l t)
    have v : 1 ≺[faint] N ^ (10 ^ 12 * Optic.tau) := by unfold Optic.tau; price [Cost.faint_small]
    price [k, error_pos hot, miss_small hot, v]

/-! ## Actual source -/

variable [Dial] [Years.Fleet] [Seed] [Stage] [Voyage] [Shot] [RawKit]
  [Ribbon] [ClipAPI] [MirrorOK] [ErrorAPI] [ExtractionCost] [ReflectionAPI]
  [Span] [GoodShot]

attribute [local instance] program

lemma drive_fuel (hot : Bool) : Fuel hot (drive hot) :=
  let hw : Ev (control ∈ controlSet) := GoodShot.course.mono And.left
  fuel_of (hot_ember hw) (drive_source hw hot)
omit [Timing] [WGeo.Yard] [Optic.Geometry] [MirrorOK] [KernelAPI] [SnapAPI] [Cups] [CupsAPI] in
lemma drive_split [ConAPI] [Leak.BandAPI] [Leak.ZAPI] :
    Moot (injectU† incoming - kindling - m • (loop (drive false) + loop (drive true))) := by
  have hw : Ev (control ∈ controlSet) := GoodShot.course.mono And.left
  have e := hot_ember hw
  have j : m ≲[coarse] 1 := by price []
  refine ((char_split hw).add ((((ash_moot e false).add
    (ash_moot e true)).rsmul j).trans (by price []))).congr (.of_forall ?_)
  intro
  unfold ash incoming kindling
  rw [sub_add_sub_comm, smul_sub, ← add_sub_assoc, sub_add_cancel]
  rfl

end

/-! ## Auxiliary impulse and inversion parity -/

open Ultra Micro RM Years Action MeasureTheory Set Filter Action.Strip Soft
open scoped Real ContDiff Topology Years.TimePrice FastInstances FastInstances.Normed
open CEFE

variable [Request] [Design] [Scene]

section

variable [UIdx]

lemma wet_of {g : ESU → Res} (c : Clear) (e : Early g)
    (s : ∀ p ∈ ESU.half, ∀ᶠ q in 𝓝 p, CmAt ESU ∞ g q) :
    wet g := by
  let a := Icc (0:ℝ) Yperiod ×ˢ ((S3.z) ⁻¹' Ici 0)
  have z : Continuous S3.z :=
    z_cont.comp (continuous_const.prodMk continuous_id' :
      Continuous (fun x : S3 => ((0:ℝ), x)))
  have k : IsCompact a := isCompact_Icc.prod (isClosed_Ici.preimage z).isCompact
  have h : ContinuousOn (wind g) a := fun p hp =>
    ((s p hp.2).self_of_nhds.continuousAt.congr_of_eventuallyEq
      (e.germ c hp.1)).continuousWithinAt
  have b : ∀ᵐ p ∂cylVol.restrict ESU.half, p ∈ a := by
    have j : MeasurableSet ESU.half := z_cont.measurable measurableSet_Ici
    filter_upwards [ae_restrict_mem j, ae_restrict_of_ae body_ae] with p hp q
    exact ⟨by rw [← len_eq]; exact q.1, hp⟩
  obtain ⟨C, v⟩ := k.exists_bound_of_continuousOn h
  refine MemLp.of_bound ?_ C (b.mono fun p hp => v p hp)
  have m := h.aestronglyMeasurable (μ := cylVol.restrict ESU.half) k.measurableSet
  rwa [Measure.restrict_eq_self_of_ae_mem b] at m

lemma flare_early (g : ESU → Phase) : Early (flare g) := by
  intro p hp
  have k : deriv Strip.veil p.1 = 0 := by
    rcases lt_or_ge p.1 (time (-15)) with l|l
    · have h := l.trans (time_mono (show (-15:ℝ) < -8 by norm_num))
      have v : Strip.veil =ᶠ[𝓝 p.1] fun _ => 0 := (gt_mem_nhds h).mono (fun _ k => veil_zero k.le)
      rw [v.deriv_eq, deriv_const]
    · have h := (time_mono (show (-7:ℝ) < 1 by norm_num)).trans (lt_of_not_ge fun j => hp ⟨l, j⟩)
      have v : Strip.veil =ᶠ[𝓝 p.1] fun _ => 1 := (lt_mem_nhds h).mono (fun _ k => veil_one k.le)
      rw [v.deriv_eq, deriv_const]
  rw [flare, k, zero_smul]

lemma flare_reflect [RawKit] [ClipAPI] {g : ESU → Phase}
    (h : pullPhase .inversion g = g) (w : wet (flare g)) :
    reflectState .inversion (clipError (wind (flare g))) = clipError (wind (flare g)) := by
  simpa only [one_smul] using ClipAPI.inversion w 1 (g := wind g)
    (fun t => deriv Strip.veil (foldTime t))
    (fun p _ => by rw [one_smul]; exact congrFun h (winding p)) (fun _ _ => rfl)

end

open Launch (Axle Motives)
open Soft.Geo (linLight)

variable [RawKit] [Dial] [Motives]

def pilot [UIdx] (a : Axle) := flare (linLight a)

def flash [UIdx] (a : Axle) := clipError (wind (pilot a))

variable [Pilot]

omit [RawKit] in
lemma pilot_petal (a : Hy Axle) : Petal strap ‖a‖ (pilot a) :=
  Petal.of_tube (Pilot.smooth.mono fun h => h _) (.of_forall (flare_early _)) (Pilot.price a)

variable [Sparse] [ConAPI] [RoughAPI] [ErrorAPI] [ReflectionAPI] [ExtractionCost]

lemma flash_price (a : Hy Axle) (k : ℝ) : OBall puff (temp k) (flash a) ‖a‖ :=
  (((pilot_petal a).soot.temp k).mono Cost.strap_tone)

section

lemma dust [ClipAPI] [GalaxyAPI] [BrightSky] {a : Hy Axle} (ha : Ev (‖a‖ ≤ m/M)) :
    MusicalDust (flash a) := by
  have b (k : ℝ) : OBall coarse (temp k) (flash a) 1 :=
    ((flash_price a k).mono (Cost.tone_faint.trans Cost.faint_coarse)).trans (by price [ha])
  have p := pilot_petal a
  have w : Ev (wet (pilot a)) :=
    ((clear_ev.and p.early).and p.smooth).mono fun ⟨⟨c, e⟩, s⟩ => wet_of c e s
  exact ⟨w.mono ClipAPI.bar, w.mono ClipAPI.wall,
    clip_near p.early w (by simpa [flash] using b 0), fun k => b k⟩

variable [Vac] [VacCost]

lemma flash_drive (a : Hy Axle) : OBall puff (full 1) (freeU† (flash a)) ‖a‖ :=
  (((VacCost.u.dag.shift.omb (by norm_num)).mono puff.base_le).ap
    (flash_price a 1.5)).trans (by price [])

theorem rosy [Aux] [AuxDesc] [VacBasic] [ClipAPI] [GalaxyAPI] [BrightSky] [BaseAPI]
    [JointAPI] [MirrorOK] : Rosy where
  aux_dyn a h := by
    simp only [AuxDesc.eq]
    have i : Ev (Insert 0.001 freeU) :=
      VacCost.u.dag.shift.omb_one.maps.mono fun v =>
        ⟨VacBasic.u_cone, VacBasic.u_tt, VacBasic.u_bar, VacBasic.u_reflect, v⟩
    have g := (dust h).melody i VacCost.u VacCost.u_deep
    exact ⟨g.score (by norm_num), g.near, flash_drive a⟩

end

/-! ## Parity decomposition -/

section

variable [Years.Fleet] [Seed] [Stage] [Voyage] [Ribbon] [Parity] [ClipAPI]
  [BaseAPI] [SpectralAPI] {w : Hy Control}

def wage [UIdx] (a : Axle) := m + M ^ (0.05 : ℝ) * ‖a‖

lemma parity_force (hw : Ev (w ∈ controlSet)) :
    ∃ y : Hy (CField Ix.State),
      Ev (Fits (temp 0.5) y ∧ reflectState .inversion y = y) ∧
      OBall puff (temp 0.5) (incomingAt w - flash (Launch.amp w) - y) (wage (Launch.amp w)) := by
  let a : Hy Axle := Launch.amp w
  obtain ⟨g, s, b⟩ := Parity.split hw
  have k := sm_petal hw
  have p := pilot_petal a
  have h : Petal strap (wage a) (sm w - pilot a - flare g) := by
    refine Petal.of_tube ?_ ?_ b
    · filter_upwards [k.smooth, p.smooth, s] with _ f l e x hx
      filter_upwards [f x hx, l x hx, e.1 x hx] with _ i j k
      exact (i.sub j).sub k
    · filter_upwards [k.early, p.early] with _ i j x hx
      simp only [Pi.sub_apply, i x hx, j x hx, flare_early _ x hx, sub_zero]
  let y : Hy (CField Ix.State) := clipError (wind (flare g))
  have t : OBall puff (temp 0.5) (incomingAt w - flash a - y) (wage a) := by
    have i : m ≲[puff] wage a := by unfold wage; price []
    refine (((pulse_price hw).trans i).add ((h.soot.temp 0.5).mono Cost.strap_tone)).congr
      (.of_forall ?_)
    intro
    rw [share, clip_sub, clip_sub, calmAt, flash, ← add_sub_assoc, ← add_sub_assoc]
  refine ⟨y, ?_, t⟩
  filter_upwards [t.fits, (wet_price hw).fits, (flash_price a 0.5).fits, s, clear_ev]
    with _ i j k u c
  exact ⟨by simpa using (j.sub k).sub i, flare_reflect u.2 (wet_of c (flare_early _) u.1)⟩

attribute [local instance] program

lemma parity_low [Kit] [Vac] [Aux] [AuxDesc] [KitChange] [KitCost] [VacCost]
    [KitBasic] [MirrorOK] (hw : Ev (w ∈ controlSet)) :
    OBall puff 1 (oddPart (softAt w - aux (Launch.amp w))) (wage (Launch.amp w)) := by
  obtain ⟨y, i, b⟩ := parity_force hw
  let p : Hy ℝ := dial (bottom false)
  let a : Hy Axle := Launch.amp w
  let z : Hy Wave := lo p (injectU† y)
  have kz : Ev (oddPart z = 0) := by
    filter_upwards [i, insert] with _ g j
    unfold z
    rw [oddPart, MatOp.smul_ap, MatOp.sub_ap, MatOp.one_ap, lo, tk_go (MirrorOK.wave.rowFin _),
      j.reflection g.1, g.2, sub_self, smul_zero]
    exact fun _ _ k => (MirrorOK.wave.support _ k).1
  have hp : Ev (1 ≤ p) := .of_forall (by intro; exact one_le_pow₀ (by norm_num))
  have bp : Ev (1.2 * N ^ (zed / 100) ≤ p) := (bottom_bounds false).mono And.left
  have h := lo_bound (p := p) |>.ap ((KitCost.u.dag.shift.omb_one.mono puff.base_le).ap b)
  have g := lo_bound (p := p) |>.ap
    ((KitChange.u.dag.shift.omb_one.mono puff.base_le).ap (flash_price a 0.5))
  have t := (lo_high hp 1).ap (by simpa using flash_drive a)
  have j : OBall puff 1 (softAt w - aux a - z) (wage a) := by
    refine (((h.trans ?_).add (g.trans ?_)).sub (t.trans ?_)).congr (.of_forall ?_)
    · unfold a; price []
    · unfold wage kitSize; price []
    · unfold wage; price [bp]
    · intro
      rw [soft_eq, AuxDesc.eq]
      simp only [MatOp.dag_sub, MatOp.sub_ap, MatOp.one_ap, map_sub]
      unfold z p flash pilot wind Function.comp winding a
      abel
  have o : OMB puff 1 1 oddPart 1 :=
    ⟨_, .of_forall (by intro; exact ((MBd.one.sub (MirrorOK.wave.mbd _)).smul _).bd), by price []⟩
  refine ((o.ap j).trans (by unfold a; price [])).congr ?_
  filter_upwards [kz] with _ e
  rw [map_sub, e, sub_zero]

end

/-! ## Putting together the program -/

attribute [local instance] program

theorem ok [Years.Fleet] [Seed] [Stage] [Ribbon] [Parity] [ClipAPI]
    [BaseAPI] [SpectralAPI] [Kit] [Vac] [Aux] [AuxDesc]
    [KitChange] [KitCost] [VacCost] [KitBasic] [MirrorOK]
    [Pace] [Timing] [RunAPI] [Leak.BandAPI] [Leak.ZAPI] [Lit] [JointAPI] [TimeAPI]
    [GalaxyAPI] [BrightSky] [FlashGate] [GlideAPI] [SnapAPI] [KernelAPI]
    [WGeo.Yard] [Optic.Geometry] [Cups] [CupsAPI] : ProgramOK where
  fuel := drive_fuel
  pieces := by
    intro _ _ _ _ _
    have h := leaves
    have hw := GoodShot.course.mono And.left
    refine ⟨h.score, h.near, h.freq, h.cost, ⟨0.05, by norm_num, parity_low hw⟩,
      .of_forall ?_, drive_split, char hw⟩
    intro _ b t ht
    simp only [drive, drive_eq, veilLine_supp ht, zero_smul]

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Front.Force.rosy SmoothBranching.ADS.Front.Force.ok

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Force
