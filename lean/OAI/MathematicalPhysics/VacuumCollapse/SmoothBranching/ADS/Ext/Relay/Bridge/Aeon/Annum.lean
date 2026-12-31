module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Gallery
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Zones.Wage
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Paying the bridge motion rates

Preparatory lemmas for earning the analytic widths at bridge-tops.
Use year figures in `Season`. Warm poses can access certain profiles
by raising the baseline profiles.

* `Access`: raised from such a base, with `Sharp` condition
  to make sure we can follow paint and grazing data.
* `LitDay.trust`: for a warm slab pose, can move through such
  profiles, pulling back motions even when paying less on clocks
  and angles. We start from qualitative lamp geometry plus
  `AblazeOn`, and can use the unwrapped slab run to check
  the base radial budget.
* `Painted.along`: lens motion through this chart.
* `Season.floorD_moves`: depth in the bridge's top facet only
  moves at the full spatial rate.

We also have some of the basic logistical lemmas here, like
`budget` for using a lit lantern at the campaign's tolls.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Aeon

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

section
open scoped KArith

open Ultra ZoomCalc

open Silo Stage Lantern Room Room.Zones DSL Stave

open Drizzle (Profile)

variable [Request] [Design] [Forecast] [Block] [Zoom]

/-! ## Single-year finances -/

structure Season (dw : ℝ) (μ : K) (b : Brochure) : Prop where
  card : Wage.Card dw b.slip
  coins : b.hall.Coins dw
  fair : Grazing.Fair dw b.hall.d b.hall.m μ (fun v => (b.ledger v).graze)
  pos : 0 < μ
  price : Price 0 μ
  late : dw = 0 → Low 0 μ

variable {dw : ℝ} {μ : K} {b : Brochure}

namespace Season

variable (s₀ : Season dw μ b)
include s₀

lemma dw_nn : 0 ≤ dw := s₀.card.nonneg

lemma dw_cases : dw = 0 ∨ dw = 1 :=
  s₀.card.d_cases.imp And.left And.left

lemma age (h : b.slip.age = 0) : dw = 1 :=
  s₀.card.startup (h.symm ▸ by decide)

lemma spin : Price 0 b.hall.s :=
  s₀.coins.s.price.mono s₀.card.motion.1

lemma angles : 0 ≤ feeAngle dw ∧ feeAngle dw ≤ feeSpace dw := by
  unfold feeAngle feeSpace
  eprice [s₀.dw_nn]

lemma palm : feeAngle dw ≤ Wage.palm dw b.slip := by
  unfold Wage.palm
  split
  · exact le_rfl
  · rename_i h
    unfold feeAngle
    eprice [s₀.card.past_steep (by omega), s₀.card.order, s₀.card.x_base, s₀.dw_nn]

lemma cheap_wide (h : b.slip.age = 0) :
    b.slip.fee.wide ≤ s 292 :=
  s₀.card.wide_mild (h.symm ▸ by decide)

lemma cheap_narrow (h : b.slip.age = 0) :
    b.slip.fee.narrow ≤ s 292 :=
  s₀.card.narrow_mild (h.symm ▸ by decide)

lemma past : dw * s 273 ≤ b.slip.fee.past := s₀.card.past

lemma wide : dw * s 273 < b.slip.fee.wide := by
  eprice [s₀.card.past_wide, s₀.past, s₀.card.order]

lemma narrow : dw * s 273 < b.slip.fee.narrow := by
  eprice [s₀.wide, s₀.card.order]

end Season

section Adapter

variable [Aperture] [Vista] [Bell] [Rider] [AlmanacTables] [Desk] [Calendar]
variable [Forecast.Ready] {p : Province} {a : Stagebill}

lemma season (hp : p.OK) (ha : a.OK p) :
    Season Calendar.dw Calendar.slow a.b := by
  refine ⟨?_, by rw [ha.hall]; exact hp.conditions.coins, ?_, Calendar.tag_slow.pos, ?_, ?_⟩
  · have := hp.compact
    rw [ha.edition.slip]
    exact Wage.card hp.main (Calendar.today.mono (by have := ha.index; omega))
  · rw [ha.hall]
    exact ha.fair
  · exact Calendar.tag_slow.price.mono (by eprice [Calendar.dw_nonneg])
  · intro h
    simpa [Calendar.mw, h] using Calendar.tag_slow.low

lemma lace {g : Ensemble} (hp : p.OK) (hg : g.OK p) (e : g.pair) :
    g.coupon.y.slip.Interlace g.coupon.z.slip := by
  have := hp.compact
  change g.y.b.slip.Interlace g.z.b.slip
  rw [hg.y.edition.slip, hg.z.edition.slip, (hg.pair e).1, (hg.pair e).2.1]
  exact Calendar.interlace hp.main Calendar.today

/-- The lantern toll for an actual firing. -/
lemma budget {t : Toll} {crop r} (hp : p.OK) (ha : a.OK p)
    (room : Roomy t a.i a.b.slip a.w crop r) :
    Lantern.Budget a t := by
  have sd := season hp ha
  obtain ⟨o, _, _, e⟩ := room.rate
  have ht : 0 ≤ (Calendar.slip o).year.η := by eprice [(Calendar.slip o).pos]
  refine ⟨?_, ?_⟩
  · unfold Lantern.cost
    eprice [room.charge, ha.nonneg, sd.dw_nn, sd.card.finer_pos, a.b.slip.pos]
  · rcases e with e|⟨_, e⟩ <;> rw [← e]
    · exact ⟨ht, ht⟩
    · exact ⟨le_rfl, ht⟩
end Adapter

lemma exists_budget [Desk] [Calendar] (a : Stagebill) : ∃ t, Lantern.Budget a t :=
  ⟨⟨_, 0, 0, 0⟩, le_rfl, le_rfl, le_rfl⟩

/-! ## Buying profiles -/

structure Basic (dw : ℝ) (b : Brochure) (p : Profile) : Prop where
  valid : p.Valid
  scale : p.σ = b.hall.s
  cost : p.T ≤ dw * s 500
  late : dw = 0 → Low 0 p.μ

/-- At the raised profile we will pay the hinge fee and follow
grazing edits. -/
structure Sharp (dw : ℝ) (μ : K) (b : Brochure) (P : Profile) : Prop where
  valid : P.Valid
  scale : P.σ = b.hall.s
  dial : dw * s 270.5 ≤ P.T
  clock {t j} : High j (P.μ * t) → High j (μ * t)
  angular : P.T ≤ dw * s 800 + P.J
  either :
    (feeAngle dw ≤ P.J ∧ feeSpace dw ≤ P.T) ∨
      (∀ v, (b.ledger v).graze = .blank)

/-- Baseline and raise together. -/
structure Access [Tube] (i : Stick) (dw : ℝ) (μ : K) (b : Brochure)
    (P : Profile) : Prop where
  base : ∃ p, Basic dw b p ∧ AblazeOn i b p ∧ P.Raises p
  sharp : Sharp dw μ b P

variable {p P : Profile}

lemma Basic.dusk (h : Basic dw b p) (w : dw = 0) : p.T = 0 :=
  le_antisymm (by simpa [w] using h.cost) h.valid.t

omit [Request] [Design] [Forecast] [Block] in
lemma raises_trans {q : Profile} (h : P.Raises p) (k : p.Raises q) : P.Raises q where
  scale := h.scale.trans k.scale
  le := k.le.trans h.le
  gain := by linarith only [k.gain, h.gain]
  wind a := ⟨(k.wind (h.wind a).1).1, (h.wind a).2.trans (k.wind (h.wind a).1).2⟩

lemma Sharp.raise (h : Sharp dw μ b p) (sd : Season dw μ b) (w : P.Raises p) :
    Sharp dw μ b P where
  valid := w.valid h.valid
  scale := w.scale.trans h.scale
  dial := h.dial.trans w.le
  clock := by
    cases P with
    | pace F =>
      intro t j ht
      rw [Profile.μ, one_mul] at ht
      simpa only [zero_add] using sd.price.mul_high ht
    | wind F u =>
      rw [(w.wind trivial).2]
      exact h.clock
  angular := by linarith only [h.angular, w.gain]
  either := h.either.imp (fun e => ⟨e.1.trans w.J_le, e.2.trans w.le⟩) id

lemma Access.raise [Tube] {i : Stick} (h : Access i dw μ b p)
    (sd : Season dw μ b) (w : P.Raises p) : Access i dw μ b P where
  base := h.base.imp fun _ ⟨l, k, j⟩ => ⟨l, k, raises_trans w j⟩
  sharp := h.sharp.raise sd w

namespace Season

variable (sd : Season dw μ b)
include sd

lemma sun_T : (sunbeam dw b.hall.s μ).T = feeSpace dw :=
  max_eq_left sd.angles.2

lemma sun : Basic dw b (sunbeam dw b.hall.s μ) where
  valid := ⟨sd.angles.1, sd.spin, sd.coins.s.ne_zero, sd.price⟩
  scale := rfl
  late := sd.late
  cost := by
    rw [sd.sun_T]
    unfold feeSpace
    eprice [sd.dw_nn]

lemma access_sun [Tube] {i : Stick} (k : AblazeOn i b (sunbeam dw b.hall.s μ)) :
    Access i dw μ b (sunbeam dw b.hall.s μ) where
  base := ⟨_, sd.sun, k, .refl _⟩
  sharp := {
    valid := sd.sun.valid
    scale := rfl
    dial := by rw [sd.sun_T]; unfold feeSpace; eprice [sd.dw_nn]
    clock := id
    angular := by
      rw [sd.sun_T]
      exact le_add_of_le_of_nonneg (by unfold feeSpace; eprice [sd.dw_nn]) sd.angles.1
    either := Or.inl ⟨le_rfl, sd.sun_T.ge⟩ }

lemma raises_pace {t} (h : feeSpace dw ≤ t) :
    (Profile.pace ⟨b.hall.s, t⟩).Raises (sunbeam dw b.hall.s μ) where
  scale := rfl
  le := sd.sun_T.le.trans h
  gain := sub_le_sub le_rfl (sd.angles.2.trans sd.sun_T.ge)
  wind := False.elim

lemma raises_wind {j} (h : feeAngle dw ≤ j) :
    (Profile.wind ⟨b.hall.s, feeSpace dw⟩ ⟨j, μ⟩).Raises (sunbeam dw b.hall.s μ) where
  scale := rfl
  le := sd.sun_T.le.trans (le_max_left _ j)
  gain := by
    rw [sd.sun_T]
    change max (feeSpace dw) j - _ ≤ j - feeAngle dw
    rw [sub_le_iff_le_add, max_le_iff]
    exact ⟨le_add_of_nonneg_left (sub_nonneg.mpr h),
      (sub_add_cancel j (feeAngle dw)).ge.trans (add_le_add le_rfl sd.angles.2)⟩
  wind _ := ⟨trivial, rfl⟩

lemma access_day [Tube] {i : Stick} (k : AblazeOn i b (daybreak b.hall.s))
    (a : b.slip.age = 0) (blank : ∀ v, (b.ledger v).graze = .blank) :
    Access i dw μ b (daybreak b.hall.s) := by
  have v : (daybreak b.hall.s).Valid := ⟨show 0 ≤ Wage.dome from by eprice [],
    sd.spin, sd.coins.s.ne_zero, Price.one⟩
  refine ⟨⟨_, ⟨v, rfl, show Wage.dome ≤ _ from ?_,
    fun _ => ExactPrice.one.low⟩, k, .refl _⟩,
    v, rfl, show _ ≤ Wage.dome from ?_, ?_,
    le_add_of_nonneg_left (by eprice [sd.dw_nn]), Or.inr blank⟩
  · eprice [sd.age a]
  · eprice [sd.age a]
  intro t j ht
  have ht' : High j t := by rwa [daybreak, Profile.μ, one_mul] at ht
  simpa only [zero_add] using sd.price.mul_high ht'

end Season

/-- Even with bid offsets in labels, inside this profile. -/
lemma Basic.enough (lo : Basic dw b p) (sd : Season dw μ b)
    (r : Gear) (charge : 10^99 * (dw * s 650) ≤ r.b) (e : Bool) :
    p.Enough (ruler b.hall.s e) (bid r) := by
  apply Lantern.enough _ _ sd.coins.s.low sd.card.motion.1
  unfold bid
  eprice [charge, lo.cost, sd.dw_nn]

/-! ## Lit days

Knowing a stick is lit with the right finances. In addition we take
two elementary consequences of the geometry as input: that we stay
in good polar coordinates, and preserve proximity scales.
-/

variable [Tube]

structure Location (b : Brochure) (x : KV 4) : Prop where
  R : b.hall.R (cart b.hall.s x) = x 2
  rad : ExactPrice 0 (radius (cart b.hall.s x))
  off : Low 0 (AxK.cylrad (cart b.hall.s x))

abbrev bare (i : Stick) (b : Brochure) (e : Bool) (v : K) :=
  (bulb i b e v).half.bare

abbrev pose (i : Stick) (b : Brochure) (e : Bool) :=
  Drizzle.pose (fun v => (bare i b e v).guide)

abbrev decode (b : Brochure) (e : Bool) (a : Heel.Step) :=
  dec b.hall.s e a.2

variable [Grain]

structure LitDay (i : Stick) (dw : ℝ) (μ : K) (b : Brochure) : Prop
    extends Season dw μ b where
  glow : ∃ w, Glows i b w
  lit : ∃ t, Lit i b t
  place {e v q} : q ∈ i.plate.slab 0 → Location b ((bulb i b e v).run q)
  nearby (e v) {q r} : q ∈ i.plate.slab 0 → r ∈ i.plate.slab 0 →
    ∀ l, High l (q - r) ↔ High l ((bulb i b e v).run q - (bulb i b e v).run r)

namespace LitDay
variable {i : Stick} {e : Bool} {v w t z : K} {q r : KV 4} {a a' : Heel.Step}
variable (day : LitDay i dw μ b)
include day

open ZoomCalc.Cart

/-- Small shifts at baseline resolutions are faithfully reproduced.
When the calendar weight is one we even allow large shifts. -/
lemma drift [GenericTheory] {l}
    (hl : l ≤ dw * s 500)
    (late : dw = 0 → High 0 (w-v) ∧ High 0 t ∧ High 0 z)
    (hq : q ∈ i.plate.slab 0) :
    High l ((bulb i b e w).run (shift t z q) - shift t z ((bulb i b e v).run q)) := by
  rw [← high_size]
  obtain ⟨_, g⟩ := day.glow
  have k := (day.coins.d.pow (s 640)).price
  suffices ∃ δ : K, High l (δ * b.hall.d ^ s 640) ∧
      (δ = 1 ∨ (|w-v| ≤ δ ∧ |t| ≤ δ ∧ |z| ≤ δ ∧ δ ≤ 1)) by
    obtain ⟨δ, h, a⟩ := this
    refine h.of_abs_le ?_
    rw [abs_of_nonneg (size_nonneg _)]
    exact ((g.drift e).le a hq).trans (le_abs_self _)
  rcases day.toSeason.dw_cases with r|r
  · obtain ⟨dv, dt, dz⟩ := late r
    have h := dv.abs.add (dt.abs.add dz.abs)
    refine ⟨_, (h.mul_price k).mono (by simpa [r] using hl), Or.inr ⟨?_,?_,?_,?_⟩⟩
    · exact le_add_of_nonneg_right (add_nonneg (abs_nonneg _) (abs_nonneg _))
    · exact (le_add_of_nonneg_right (abs_nonneg _)).trans (le_add_of_nonneg_left (abs_nonneg _))
    · exact (le_add_of_nonneg_left (abs_nonneg _)).trans (le_add_of_nonneg_left (abs_nonneg _))
    · exact (le_abs_self _).trans (by simpa using (h.abs_lt ExactPrice.one.low).le)
  · refine ⟨1, ?_, Or.inl rfl⟩
    rw [one_mul]
    exact k.high (by eprice [r, hl])

lemma drift_iff [GenericTheory] {l}
    (hl : l ≤ dw * s 500)
    (late : dw = 0 → High 0 (w-v) ∧ High 0 t ∧ High 0 z)
    (hq : q ∈ i.plate.slab 0) (hr : r ∈ i.plate.slab 0) :
    High l (r - shift t z q) ↔
    High l ((bulb i b e w).run r - shift t z ((bulb i b e v).run q)) := by
  rw [day.nearby e w hr (show shift t z q ∈ i.plate.slab 0 from hq)]
  have h := day.drift (e:=e) hl late hq
  exact ⟨fun k => k.sub_trans h, fun k => k.sub_trans h.sub_symm⟩

lemma drive [GenericTheory] (lo : Basic dw b p)
    (mv : Moves p v q w r)
    (hq : q ∈ i.plate.slab 0) (hr : r ∈ i.plate.slab 0) :
    High p.T ((bulb i b e w).run r -
      shift (r 0 - q 0) (r 1 - q 1) ((bulb i b e v).run q)) := by
  rw [← day.drift_iff lo.cost _ hq hr, high_pi_iff]
  · intro j
    fin_cases j
    · simp [shift]
    · simp [shift]
    · exact mv.start
    · exact mv.aff
  · intro l
    refine ⟨mv.spectator.mono lo.valid.j, ?_, mv.turn.mono lo.valid.j⟩
    have h := (mv.time.mono lo.valid.j).div (lo.late l)
    rwa [sub_zero, mul_div_cancel_left₀ _ (lo.late l).ne_zero] at h

end LitDay

/-! ## Warm pose geometry -/

variable {i : Stick} {e : Bool} {a : Heel.Step}

abbrev Heated (i : Stick) (b : Brochure) (e : Bool) (a : Heel.Step) :=
  warm i b e a.1 (decode b e a)

abbrev Within (i : Stick) (b : Brochure) (e : Bool) (a : Heel.Step) :=
  decode b e a ∈ i.plate.slab 0

omit [Request] [Design] [Forecast] [Block] [Tube] [Grain] in
lemma tiny {x : K} (h : High 0 x) {r : ℝ} (hr : 0 < r) : |x| < K.real r := by
  have t := h.abs_lt (ExactPrice.real hr.ne').low
  rwa [abs_of_pos (show 0 < K.real r from by simpa using K.real_strictMono hr)] at t

omit [Grain] [Block] in
lemma Heated.box {a'} (h : Heated i b e a) (ne : b.hall.s ≠ 0) (v : p.Valid)
    (mv : p.run (ruler b.hall.s e) a a') : Within i b e a' := by
  have k := (run_iff ne).mp mv
  have sm {x : K} (t : High p.T x) : |x| < 0.0001 := by
    have q := tiny (t.mono v.t) (show (0:ℝ) < 1/10000 by norm_num)
    rw [map_div₀, map_one, map_ofNat] at q
    karith [q]
  have g : dec b.hall.s e a.2 ∈ i.plate.slab 0.0001 := h.1
  unfold Within decode
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · karith [g.1.1, abs_lt.mp (sm k.start)]
  · karith [g.1.2, abs_lt.mp (sm k.start)]
  · apply abs_le.mpr; constructor <;> karith [abs_le.mp g.2, abs_lt.mp (sm k.aff)]

omit [Tube] [Grain] in
lemma Season.enc (sd : Season dw μ b) (e : Bool) (a : Heel.Step) :
    enc b.hall.s e (decode b e a) = a.2 :=
  enc_dec sd.coins.s.ne_zero _ _

omit [Tube] [Grain] in
lemma Season.decode (sd : Season dw μ b) (e : Bool) (v : K) (q : KV 4) :
    decode b e (v, Bridge.enc b.hall.s e q) = q :=
  dec_enc sd.coins.s.ne_zero _ _

lemma Within.bright (h : Within i b e a) (sd : Season dw μ b)
    {r} (lit : ReadyHalf i.plate b.hall.s e r (bare i b e)) :
    ∃ c, BrightShot c r (bare i b e) a.1 a.2 := by
  obtain ⟨c, _, k⟩ := lit.bright
  have w := k h a.1
  rw [sd.enc] at w
  exact ⟨_, w⟩

namespace LitDay
variable (day : LitDay i dw μ b)
include day

lemma win (h : Within i b e a) :
    (bare i b e a.1).win.pos a.2 = pose i b e a := by
  obtain ⟨_, lit⟩ := day.lit
  obtain ⟨_, k⟩ := h.bright day.toSeason (lit e)
  exact (mem_of_mem_nhdsZ k.seat.pos : _)

lemma pose_eq (h : Within i b e a) :
    pose i b e a =
      cart b.hall.s ((bulb i b e a.1).run (decode b e a)) := by
  obtain ⟨_, g⟩ := day.glow
  have k := g.pos h e a.1
  rw [day.toSeason.enc] at k
  rw [← day.win h]
  exact k

lemma cortex (h : Within i b e a) (s : p.σ = b.hall.s) :
    Low 0 (p.cortex (ruler b.hall.s e) (pose i b e) a) := by
  obtain ⟨_, lit⟩ := day.lit
  obtain ⟨_, k⟩ := h.bright day.toSeason (lit e)
  rw [Profile.cortex, s, ruler_det day.coins.s.ne_zero]
  exact (k.jac.div (Price.ofNat 9) (by norm_num)).mono (by simp)

lemma ablaze (h : Heated i b e a) (ha : AblazeOn i b p) :
    Ablaze p (ruler b.hall.s e) (bare i b e) a := by
  have k := ha _ _ _ h
  rw [day.toSeason.enc] at k
  exact k

variable [GenericTheory] [Drizzle.Theory]

lemma low_trust (h : Heated i b e a) (lo : Basic dw b p) (ha : AblazeOn i b p) :
    p.Trust (ruler b.hall.s e) (pose i b e) a := by
  have hq := h.box day.coins.s.ne_zero lo.valid (.refl ..)
  have k := day.place (e:=e) (v:=a.1) hq
  refine ⟨(day.ablaze h ha).flies.drift ?_, day.cortex hq lo.scale, ?_⟩
  · change p.Rim _ (pose i b e) a
    refine ⟨?_, ?_⟩
    · rw [day.pose_eq hq]; exact k.rad
    intro a' mv
    have hr := h.box day.coins.s.ne_zero lo.valid mv
    rw [day.pose_eq hq, day.pose_eq hr, lo.scale]
    have n := day.drive lo ((run_iff day.coins.s.ne_zero).mp mv) hq hr (e:=e)
    have k' := day.place (e:=e) (v:=a'.1) hr
    have s (x y : K4) :
        (radius x - radius y) / b.hall.s = b.hall.R x - b.hall.R y := by
      rw [Hall.R, Hall.R, ← sub_div, sub_sub_sub_cancel_right]
      rfl
    rw [s, k.R, k'.R]
    exact n.apply 2
  · intro
    rw [day.pose_eq hq]
    exact k.off

lemma trust (h : Heated i b e a) (k : Access i dw μ b P) :
    P.Trust (ruler b.hall.s e) (pose i b e) a := by
  obtain ⟨_, lo, ha, r⟩ := k.base
  exact (day.low_trust h lo ha).raise r

end LitDay

/-! ## The actual decorated shot

Given a painted half that matches the lantern when unpainted, we
can get lens motion for free. We assume that this shot has been
checked solo, and that we stay in ink. We also address tile, mesh
and the fine phase.
-/

structure Painted (i : Stick) (dw : ℝ) (b : Brochure) (e : Bool)
    (r : Gear) (f : K → Half K) : Prop where
  unpaint : (fun v => (f v).bare) = bare i b e
  ready : ReadyHalf i.plate b.hall.s e r (bare i b e)
  cap : r.cap = 0
  charge : 10^99 * (dw * s 650) ≤ r.b
  solo : ∃ w, ∀ v, Lens.Shot.Solo w r (f v).shot
  net : ∃ n : Net, n.Fits i b

omit [Request] [Design] [Forecast] [Block] [Tube] [Grain] in
private lemma spry {f : K → Half K} {U}
    (h : Drizzle.Spry (fun v => (f v).bare.shot) U) :
    Drizzle.Spry (fun v => (f v).shot) U := by
  obtain ⟨s, i, d, q, p, o, c, g, r, l⟩ := h
  exact ⟨s, i, d, q, p, o, c, g, r, l⟩

omit [Request] [Design] [Forecast] [Block] [Tube] [Grain] in
private lemma pay {r : Gear} (valid : Gear.Valid r) :
    Geod.fee (bid r) ≤ r.pitch / 3 := by
  unfold Geod.fee bid
  linarith only [valid.lt_pitch, valid.η_nonneg.trans valid.η_le]

namespace Painted

variable {r : Gear} {f : K → Half K} (F : Painted i dw b e r f)
include F

lemma win (v) :
    (f v).win.pos = (bare i b e v).win.pos :=
  (congrArg (fun g : Half K => g.win.pos) (congrFun F.unpaint v) : _)

lemma pose_pos (day : LitDay i dw μ b) (h : Within i b e a) :
    (f a.1).win.pos a.2 = pose i b e a := by rw [F.win, day.win h]

lemma rate (v) :
    (f v).shot.rate = (bare i b e v).shot.rate :=
  (congrArg (fun g : Half K => g.shot.rate) (congrFun F.unpaint v) : _)

lemma fast (sd : Season dw μ b) : ∃ c : ℝ, 0 < c ∧
    ∀ {a : Heel.Step}, Within i b e a →
      Price 0 ((f a.1).shot.rate a.2) ∧ K.real c ≤ (f a.1).shot.rate a.2 := by
  obtain ⟨c, pos, k⟩ := F.ready.bright
  refine ⟨_, pos, fun {a} h => ?_⟩
  rw [F.rate]
  have s := k h a.1
  rw [sd.enc] at s
  exact ⟨s.rate.price, s.speed⟩

lemma tile (day : LitDay i dw μ b) (h : Heated i b e a)
    (k : Access i dw μ b P) :
    Hol (fun x : Heel.Step => (f x.1).fringe.tile x.2.1)
      (P.box (ruler b.hall.s e) a) := by
  obtain ⟨_, lo, ha, w⟩ := k.base
  have s := (day.ablaze h ha).silk.tile
  rw [← F.unpaint] at s
  exact s.mono (w.subset_box lo.valid)

lemma along [Drizzle.Theory] (day : LitDay i dw μ b) (h : Heated i b e a)
    (k : Access i dw μ b P)
    {x : K → Heel.Step} (arc : Arc x)
    (in_box : Set.MapsTo x delta (P.box (ruler b.hall.s e) a))
    (ink : ∀ t ∈ delta, 9/10 ≤ (f (x t).1).ink (x t).2) :
    Lens.Shot.Along r (fun t => (f (x t).1).shot) (fun t => (x t).2) := by
  obtain ⟨p, lo, ha, w⟩ := k.base
  let U := p.box (ruler b.hall.s e) a
  have in_low := in_box.mono_right (w.subset_box lo.valid)
  have en := lo.enough day.toSeason r F.charge e
  have ha := day.ablaze h ha
  have seat (z) (hz : z ∈ U) :
      (bare i b e z.1).Seat r z.2 := by
    obtain ⟨_, g⟩ := (h.box day.coins.s.ne_zero lo.valid hz).bright day.toSeason F.ready
    exact g.seat
  obtain ⟨l, solo⟩ := F.solo
  refine ha.flies.along en (U := U) (f := fun v => (bare i b e v).fringe)
    (o := fun v => (f v).shot) ?_ arc in_low in_low ink solo
  have ready := F.ready
  rw [← F.unpaint] at ready
  refine {
    pay := pay (solo 0).valid
    cap := F.cap
    guide z hz := ⟨_, le_rfl, (seat z hz).guide⟩
    fringe z hz := ⟨_, le_rfl, (seat z hz).fringe⟩
    silk := ha.silk.mono (en.apron lo.valid)
    spry := ?_
    overlay v := ?_
    tau := ready.platform.tau
    port v v' := (ready.fit v).port.trans (ready.fit v').port.symm
  }
  · rw [← F.unpaint] at ha
    exact spry ha.spry
  · rw [← F.unpaint]
    exact ⟨rfl,rfl,rfl,(ready.fit v).hit⟩

omit [Request] [Design] [Forecast] [Block] [Tube] [Grain] F in
private lemma flat [ArcTheory] {A : Type} [AddCommGroup A] [Module K A]
    [Prices A] [Arcs A] [Cart A] {g : Launch K → A} (hol : HolAt g 0)
    (add : ∀ x y, g (x+y) = g x + g y) (x t) :
    difZ g x t = difZ g 0 t := by
  apply HasDifZ.difZ
  have h := hol.hasDifZ t
  simpa only [HasDifZ, add, add_sub_cancel_left] using h

lemma mesh [ArcTheory] :
    ∃ M, Matrix.det M ≠ 0 ∧ ∀ v l, (f v).shot.mesh l = M := by
  refine ⟨_, (F.ready.grid 0 0).det.ne_zero, fun v l => ?_⟩
  obtain ⟨n, k⟩ := F.net
  have kn (w) : (bare i b e w).shot.knit = n.knit := k.knit _ _
  have kn' : (f v).shot.knit = n.knit := by
    rw [← kn v, ← F.unpaint]
    rfl
  have joint : HolAt (fun z : K × Launch K => (bare i b e z.1).shot.knit z.2) (0,0) :=
    ⟨_, F.ready.platform.knit.hol _⟩
  have h : HolAt n.knit 0 := by
    rw [← kn 0]
    exact joint.comp (f := fun l => (0,l)) ((HolAt.const _).pair .id)
  unfold Lens.Shot.mesh
  rw [kn, kn']
  simp_rw [flat h k.knit_add l]

lemma fine [ArcTheory] (d) :
    ∃ c, ∀ v l, difZ (f v).shot.fine l d = c := by
  obtain ⟨n, k⟩ := F.net
  have kn (w) : (bare i b e w).shot.fine = n.fine := k.fine _ _
  have joint : HolAt (fun z : K × Launch K => (bare i b e z.1).shot.fine z.2) (0,0) :=
    ⟨_, F.ready.platform.fine.hol _⟩
  have h : HolAt n.fine 0 := by
    rw [← kn 0]
    exact joint.comp (f := fun l => (0,l)) ((HolAt.const _).pair .id)
  rw [← F.unpaint] at kn
  change ∀ w, (f w).shot.fine = n.fine at kn
  exact ⟨difZ n.fine 0 d, fun v l => by rw [kn]; exact flat h k.fine_add ..⟩

end Painted
end

open Ultra ZoomCalc Lantern Grazing

/-! ## Grazing edit motions -/

open ZoomCalc.Cart
open Drizzle (Profile)
variable [Zoom]

private lemma segment [GenericTheory] [ArcTheory] [IntegrationTheory]
    {x y : KV 4} {f : KV 4 → K} (lift : LiftsOn f Set.univ) (hol : ∀ z, HolAt f z)
    {c : K} (df : ∀ z v, size v ≤ 1 → (x 3 = y 3 → v 3 = 0) → |difZ f z v| ≤ c) :
    |f x - f y| ≤ c * size (x - y) := by
  rcases eq_or_ne x y with rfl|ne
  · simp [size_zero]
  let seg (t : K) := y + t • (x-y)
  have h (t : K) :
      HasDifZ (fun t => f (seg t)) t 1 (difZ f (seg t) (x-y)) :=
    ((hol _).hasDifZ _).congr_line
      (Filter.Eventually.of_forall fun s => by simp [seg, add_smul, add_assoc])
  have l := (LiftsOn.const (U := Set.Icc (0:K) 1) y).add
    (LiftsOn.id.smul (.const (x-y)))
  obtain ⟨t, _, e⟩ := mean_valueZ zero_lt_one (lift.comp l (fun _ _ => trivial)) (fun _ _ => h _)
  rw [one_smul, zero_smul, add_zero, add_sub_cancel, sub_zero, mul_one] at e
  have pos := (size_nonneg (x-y)).lt_of_ne' (mt size_eq_zero.mp (sub_ne_zero.mpr ne))
  rw [e, ← inv_mul_le_iff₀' pos]
  have r : size ((size (x-y))⁻¹ • (x-y)) ≤ 1 := by
    rw [size_smul, abs_of_pos (inv_pos.mpr pos), inv_mul_cancel₀ pos.ne']
  have u := df (seg t) _ r (fun h => by simp [h])
  rwa [(hol _).difZ_dir_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr pos)] at u

variable [Request] [Design] [Block]

namespace Edits

variable {dw : ℝ} {d m μ : K} {g : K → Grazing K}
variable (fair : Grazing.Fair dw d m μ g)
include fair

lemma hol (z) : HolAt (edits μ g) z :=
  ⟨max (feeAngle dw) (feeSpace dw), (fair.hol z).mono fun _ h =>
    ⟨(mem_disc.mp h).mono (le_max_left ..), ((mem_disc.mp h).apply 3).mono (le_max_right ..)⟩⟩

variable [GenericTheory] [ArcTheory] [IntegrationTheory]

lemma gap_le (x y) :
    |gap μ g x - gap μ g y| ≤ d ^ s 257 * size (x - y) :=
  segment fair.lifts.fst (fun z => (hol fair z).fst)
    fun z v h _ => fair.gap_slope z v h

lemma gap_angular {x y : KV 4} (e : x 3 = y 3) :
    |gap μ g x - gap μ g y| ≤ m * size (x - y) :=
  segment fair.lifts.fst (fun z => (hol fair z).fst)
    fun z v h k => fair.gap_angular z v h (k e)

lemma bias_le (x y) :
    |bias μ g x - bias μ g y| ≤ m * size (x - y) := by
  apply segment fair.lifts.snd.snd (fun z => (hol fair z).snd.snd)
  intro z v h _
  exact fair.bias_small 1 le_rfl z (fun _ => v)
    (size_le_iff.mpr ⟨zero_le_one, fun i => (abs_coord_le_size v i.2).trans h⟩)

end Edits

open Stage Silo
variable [Forecast]

abbrev offset (b : Brochure) (v : K) (q : KV 4) :=
  (b.ledger v).graze.a (q 0) (q 1)

abbrev floorD (b : Brochure) (v : K) (q : KV 4) :=
  (b.ledger v).graze.x (q 0) (q 2) (q 1) - offset b v q

namespace Season

def query (μ v : K) (q : KV 4) :=
  vec4 v (μ * q 0) (q 1) (q 2)

abbrev graze (b : Brochure) := fun v => (b.ledger v).graze

variable {dw : ℝ} {μ : K} {b : Brochure} {v w : K} {q r : KV 4} {P : Profile}

variable (sd : Season dw μ b)
include sd

lemma bias_query :
    bias μ (graze b) (query μ v q) = offset b v q := by
  change (graze b v).a (μ * q 0 / μ) (q 1) = _
  rw [mul_div_cancel_left₀ _ sd.pos.ne']

lemma floorD_eq (v q) :
    floorD b v q =
      (gap μ (graze b) (query μ v q) + (0.24 - q 2)) - offset b v q := by
  change floorD b v q = ((graze b v).x (μ * q 0 / μ) (q 2) (q 1) -
    (24 / 100 - q 2) + (0.24 - q 2)) - _
  rw [mul_div_cancel_left₀ _ sd.pos.ne', show (24:K)/100 = 0.24 by norm_num, sub_add_cancel]

lemma offset_nonneg (v q) : 0 ≤ offset b v q := by
  rw [←sd.bias_query]; exact sd.fair.bias_nonneg _

lemma offset_le [GenericTheory] (v q) : offset b v q ≤ b.hall.m := by
  rw [← sd.bias_query]
  refine (le_abs_self _).trans ?_
  exact sd.fair.bias_small 0 (by decide) _ 0 (by rw [size_zero]; exact zero_le_one)

lemma offset_price [GenericTheory] (v q) :
    Price (dw * s 800) (offset b v q) :=
  sd.coins.m.price.of_abs_le (by
    rw [abs_of_nonneg (sd.offset_nonneg _ _)]
    exact (sd.offset_le _ _).trans (le_abs_self _))

lemma floorD_approx [GenericTheory] (v q) :
    |floorD b v q - (0.24 - q 2)| ≤ b.hall.d ^ s 288 + b.hall.m := by
  rw [sd.floorD_eq, sub_right_comm, add_sub_cancel_right]
  exact (abs_sub ..).trans (add_le_add (sd.fair.gap_small _)
    ((abs_of_nonneg (sd.offset_nonneg _ _)).le.trans (sd.offset_le _ _)))

section

variable [GenericTheory] [IntegrationTheory] [ArcTheory]

lemma offset_high {j} (k : High j (query μ w r - query μ v q)) :
    High (dw * s 800 + j) (offset b w r - offset b v q) := by
  rw [← sd.bias_query, ← sd.bias_query]
  exact (sd.coins.m.price.mul_high (high_size.mpr k)).of_abs_le
    ((Edits.bias_le sd.fair ..).trans (le_abs_self _))

private lemma gap_high {j t} {x y : KV 4} (k : High j (x-y)) (kx : High t (x 3 - y 3))
    (le : j ≤ t) (ang : t ≤ dw * s 800 + j) :
    High t (gap μ (graze b) x - gap μ (graze b) y) := by
  let z := Function.update x 3 (y 3)
  have zz : z 3 = y 3 := Function.update_self ..
  have h : High t (x - z) := high_pi_iff.mpr (fun i => by
    by_cases e : i = 3
    · rw [e, Pi.sub_apply, zz]; exact kx
    · simp [z, e])
  have u := (h.sub_symm.mono le).sub_trans k
  have ph := (sd.coins.d.pow (s 257)).price.mul_high (high_size.mpr h)
  have pu := sd.coins.m.price.mul_high (high_size.mpr u)
  exact ((ph.mono (le_add_of_nonneg_left (by eprice [sd.dw_nn]))).of_abs_le
    ((Edits.gap_le sd.fair x z).trans (le_abs_self _))).sub_trans
    ((pu.mono ang).of_abs_le ((Edits.gap_angular sd.fair zz).trans (le_abs_self _)))

lemma floorD_high {j t} (k : High j (query μ w r - query μ v q))
    (kx : High t (r 2 - q 2)) (le : j ≤ t) (ang : t ≤ dw * s 800 + j) :
    High t (floorD b w r - floorD b v q) := by
  rw [sd.floorD_eq, sd.floorD_eq, sub_sub_sub_comm, add_sub_add_comm, sub_sub_sub_cancel_left]
  exact ((sd.gap_high k kx le ang).add kx.sub_symm).sub ((sd.offset_high k).mono ang)

lemma shift_high {t} (k : High t (w-v)) (kx : High t (r-q)) :
    High t (floorD b w r - floorD b v q) ∧ High t (offset b w r - offset b v q) := by
  have h : High t (query μ w r - query μ v q) := high_pi_iff.mpr fun i => by
    have l := sd.price.mul_high (kx.apply 0)
    rw [zero_add, Pi.sub_apply, mul_sub] at l
    fin_cases i
    · exact k
    · exact l
    · exact kx.apply 1
    · exact kx.apply 2
  have le : t ≤ dw * s 800 + t :=
    le_add_of_nonneg_left (mul_nonneg sd.dw_nn (by eprice []))
  exact ⟨sd.floorD_high h (kx.apply 2) le_rfl le, (sd.offset_high h).mono le⟩

end

omit sd in
lemma query_moves (h : Sharp dw μ b P) (mv : Moves P v q w r) :
    High P.J (query μ w r - query μ v q) := by
  rw [high_pi_iff]
  intro i
  have k := h.clock mv.time
  rw [mul_sub] at k
  fin_cases i
  · exact mv.spectator
  · exact k
  · exact mv.turn
  · exact mv.start.mono P.J_le_T

lemma floorD_moves [GenericTheory] [IntegrationTheory] [ArcTheory]
    (h : Sharp dw μ b P) (mv : Moves P v q w r) :
    High P.T (floorD b w r - floorD b v q) :=
  sd.floorD_high (query_moves h mv) mv.start P.J_le_T h.angular

omit sd in
private lemma query_box (h : Sharp dw μ b P) (k : feeAngle dw ≤ P.J ∧ feeSpace dw ≤ P.T)
    (mv : Moves P v q w r) :
    query μ w r ∈ box dw (query μ v q) :=
  ⟨(query_moves h mv).mono k.1, mv.start.mono k.2⟩

lemma relative (h : Sharp dw μ b P) (mv : Moves P v q w r) :
    ∃ e : K, High 0 e ∧ offset b w r = offset b v q * (1 + e) := by
  rcases h.either with k|blank
  · rw [← sd.bias_query, ← sd.bias_query]
    exact sd.fair.relative _ _ (query_box h k mv)
  · unfold offset
    rw [blank, blank]
    refine ⟨0, High.zero, ?_⟩
    rw [add_zero, mul_one]
    rfl

lemma arc (h : Sharp dw μ b P) {w : K → K} {r : K → KV 4} (hw : Arc w) (hr : Arc r)
    (mv : ∀ t ∈ delta, Moves P v q (w t) (r t)) :
    Arc (fun t => floorD b (w t) (r t)) ∧ Arc (fun t => offset b (w t) (r t)) := by
  rcases h.either with k|blank
  · have f : Arc (fun t => query μ (w t) (r t)) := by
      intro i
      fin_cases i
      · exact hw
      · exact (Arc.const _).mul (hr.apply 0)
      · exact hr.apply 1
      · exact hr.apply 2
    have g := sd.fair.hol _ f (fun _ ht => query_box h k (mv _ ht))
    simp_rw [sd.floorD_eq, ← sd.bias_query]
    exact ⟨(g.fst.add ((Arc.const _).sub (hr.apply 2))).sub g.snd.snd, g.snd.snd⟩
  · unfold floorD offset
    simp_rw [blank]
    exact ⟨((Arc.const (24/100 : K)).sub (hr.apply 2)).sub (.const 0), .const 0⟩

end Season

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Aeon
