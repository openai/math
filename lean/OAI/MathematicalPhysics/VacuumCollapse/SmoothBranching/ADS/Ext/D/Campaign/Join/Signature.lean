module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Radios
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.PlateWire
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Join.Etude

/-!
# The optical part of tuning the join

We give the calculation in the current step, but independently
of the chamber programs. Their effects are assumed already
evaluated against gauges:

* the cheap-step effective Hamiltonians on the two inputs,
* the idle chamber effective Hamiltonians on our two inputs for
  the splice,
* the side effective Hamiltonian on a shallow axial gauge.

We input price comparisons between them at specific sites.

We issue a tuned density and plate (before the chamber solves get
to the final exit plate).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Join

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Plate Stage Silo Prize

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [T.Glide.Early]
variable [AlmanacTables] [Script] [Zoom] [Desk] [Desk.Compact] [Scenario]

abbrev reward := 10 * aheadDay.year.P 2

open Classical in
/-- Optimal earning here; on the dark side this goes past workstation H. -/
def rate (X : KV 4) :=
  if ap 390 X then reward else 10 * aheadDay.year.P 31

variable {X Y : KV 4} {z : Pt K}

theorem reward_rate (X) : reward ≤ rate X := by
  unfold rate
  split
  · exact le_rfl
  · fare

theorem rate_lit (a : ap 390 X) : rate X = reward := ite_eq_left a

theorem rate_le (X) : rate X ≤ Prism.finish today.year := by
  unfold rate
  split <;> fare

theorem Through.rate (t : PassW X Y) (x : X ∈ zone) : rate Y = rate X := by
  classical
  exact if_congr (t.same x) rfl rfl

abbrev above : Region :=
  Bat.belt plans (2e-6 * dial.W)

theorem above_active : above ⊆ active := fun _ h => by depths [h]

theorem above_domain : above ⊆ domain := above_active.trans active_domain

theorem above_zone : above ⊆ zone := fun _ h => domain_zone (above_domain h)

theorem above_pos (x : X ∈ above) : 0 ≤ level X := by depths [x]

theorem Through.above (h : PassW X Y) (x : X ∈ above) : Y ∈ above :=
  ⟨h.lower (by depths []) x.1, h.upper (by depths []) x.2⟩

theorem wide_above [Warden.Entry] : Wide above :=
  fun _ x _ h => (pass h).coarse.above x

theorem split_domain (x : X ∈ domain) : X ∈ above ∨ X ∈ bay := by
  by_cases e : Fuzzy (level X) (3e-6 * dial.W)
  · exact .inr ⟨x,e⟩
  · left; depths [x,e]

/-! ## Where the tuning can take place -/

def marker := porch * visor 977

abbrev ring : Region :=
  {X | Fuzzy (3.1e-6 * dial.W) (level X) ∧ Fuzzy (level X) (9.9e-6 * dial.W) ∧ ap 977 X}

theorem ring_above : ring ⊆ above := fun _ x => by depths [x.1,x.2.1]

theorem ring_zone : ring ⊆ zone := ring_above.trans above_zone

theorem ring_window : ring ⊆ window := by
  intro X x
  change Fuzzy |level X| _
  rw [abs_of_nonneg (above_pos (ring_above x))]
  depths [x.2.1]

theorem ring_low (x : X ∈ ring) : ¬ Fuzzy (level X) (3e-6 * dial.W) := by depths [x.1]

theorem ring_high (x : X ∈ ring) : ¬ Fuzzy (1e-5 * dial.W) (level X) := by depths [x.2.1]

theorem ring_in (x : X ∈ ring) : ap 970 X := admits x.2.2 (by norm_num)

theorem bay_out (x : X ∈ bay) : X ∉ ring := fun g => ring_low g x.2

theorem ring_not_side (x : X ∈ side) : X ∉ ring :=
  fun g => x.2 (admits (ring_in g) (by norm_num))

theorem Through.ring (h : PassW X Y) (x : X ∈ ring) : Y ∈ ring :=
  ⟨h.lower (by depths []) x.1, h.upper (by depths []) x.2.1,
    (h.same (ring_zone x)).mpr x.2.2⟩

theorem wide_ring [Warden.Entry] : Wide ring :=
  fun _ x _ h => (pass h).coarse.ring x

theorem mark_ring (s : Shutters) (h : marker X ≠ 0) : X ∈ ring := by
  have p : porch X ≠ 0 := left_ne_zero_of_mul h
  simp only [porch, Pi.mul_apply, Pi.sub_apply, Pi.one_apply] at p
  refine ⟨?_, ?_, (s _ (by norm_num)).aperture (right_ne_zero_of_mul h)⟩
  · by_contra e
    apply p
    rw [tap_zero, zero_mul] <;> depths [e]
  · by_contra e
    apply p
    rw [tap_one (α := 8.25e-6 * dial.W), sub_self, mul_zero] <;> depths [e]

theorem mark_one (s : Shutters) (x : X ∈ above) (a : ap 980 X)
    (l : Fuzzy (4e-6*dial.W) (level X)) (r : Fuzzy (level X) (8e-6*dial.W)) :
    marker X = 1 := by
  rw [marker, Pi.mul_apply, porch_one l r, one_mul]
  exact (s _ (by norm_num)).one (above_zone x) (admits a (by norm_num))

theorem marker_tap [Warden.Entry] [Warden.RepairTheory] (s : Shutters) :
    Tap breeze marker :=
  porch_tap.mul (s _ (by norm_num)).toTap

/-! ## Input -/

abbrev soft := today.x * c 165
abbrev cash := today.f * today.page.v 234

def Close (X : KV 4) (q : ℝ) (F G : FullFn K) : Prop :=
  ∀ p, ExactPrice 0 p → Price q (F (X, p) - G (X, p))

variable [Cast] [Hand] [NomNext]

abbrev sound (F : FullFn K) := Prize.read base F

structure Tune where
  /-- Cheap Hamiltonians, before and after activation. -/
  cold : K → FullFn K
  hot : K → FullFn K
  old : Suite K
  /-- Idle chamber Hamiltonians on the axial and activated inputs. -/
  reel : FullFn K
  live : FullFn K
  /-- Side on axial. -/
  flank : FullFn K
  map : KV 4 → KV 4

namespace Tune
variable (t : Tune)

abbrev prior := t.old 0

def stamp : Stamp where
  y := today.year
  k := ground
  warm := t.cold
  hot := t.hot
  old := t.old
  wet := wet
  mark := marker
  zone := zone
  group := group
  map := t.map

/-- Side or idle static graph at shallow depth; `bottom` is
to protect axial symmetry if not reaching all the way down. -/
def foundation : Fn K :=
  stain bottom 0 (stain (visor 580) (sound t.flank) (sound t.reel))

structure Cheap : Prop where
  cold : Reel soft grant ground t.cold
  hot : Reel soft grant ground t.hot
  before {v v' a θ} : group.Jump v v' a θ → Peel.Like4 a θ (t.cold v) (t.cold v')
  after {v v' a θ} : group.Jump v v' a θ → Peel.Like4 a θ (t.hot v) (t.hot v')
  near (v) (X : KV 4) : Close X (Prism.start today.year) (t.hot v) (t.cold v)
  agree {X : KV 4} : X ∈ above → ¬ ap 980 X → Close X (rate X) (t.hot 0) (t.cold 0)

structure Inherited : Prop where
  currency : Currency soft layout today t.old
  tiny (v) {z : Pt K} : z ∈ band → z.1 ∈ zone → Price cash ((t.old v).S z)
  rest {z : Pt K} : z ∈ band → z.1 ∈ above → ¬ ap 980 z.1 → t.prior.S z = 0
  axis : AxisRecord t.prior
  fit {z : Pt K} : Scan z → z.1 ∈ above →
    Price (rate z.1) (t.prior.target z - sound (t.hot 0) z)

/-- Candidate Hamiltonian for use in the static edit. -/
structure Peace (F : FullFn K) : Prop where
  lens : Lens tight grant base F
  paper : Paper (sound F)
  shade : Shade {X | X ∈ zone ∧ Fuzzy (2e-20 * dial.Ldiam) (level X)} (sound F)

structure Fees : Prop where
  reel : Peace t.reel
  live : Lens tight grant base t.live
  flank : Peace t.flank
  rim {X : KV 4} : X ∈ domain → ¬ ap 581 X → Close X reward t.reel t.flank
  reel_fee {X : KV 4} : X ∈ above → Close X reward t.reel (t.cold 0)
  live_fee {X : KV 4} : X ∈ above → Close X reward t.live (t.hot 0)
  flank_fee {X : KV 4} : X ∈ above → ¬ ap 580 X →
    Close X (rate X) t.flank (t.cold 0)

structure Ready : Prop where
  shutters : Shutters
  refine : Cadence.Refine today.time layout.mz .entered .merged
  site : t.stamp.Site
  cheap : t.Cheap
  inherited : t.Inherited
  fees : t.Fees

/-! ## Output -/

structure Score where
  L : Etch.Coeff
  E : K → Family K
  G : K → Family K

variable (s : Score)

abbrev Claim : Prop := t.stamp.stage.Claim s.L s.E s.G

def manuscript : Plate K :=
  ⟨(t.stamp.sheet 0).S, stain wet t.foundation t.prior.H⟩

def patched := t.manuscript.carry (s.G 0) 1 0

abbrev q := Prism.symbol (s.L 0)

def pages := t.stamp.P 0 + q s

/-- Blended with the depth-only switch (without reflection),
then the polynomial adjustment from tuning. -/
def aim : FullFn K :=
  (fun z => dye (rise z.1) (t.reel z) (t.live z)) + q s

structure Good : Prop where
  claim : t.Claim s
  lens : Lens tight grant base (t.aim s)
  stored : Stored (t.patched s)
  rest : Rest bay (t.patched s)
  prior : Stored t.prior
  fixed : Fixed windowᶜ (t.patched s) t.prior
  target {z : Pt K} : Scan z → z.1 ∈ domain →
    Price reward ((t.patched s).target z - sound (t.aim s) z)
  side {z : Pt K} : Scan z → z.1 ∈ side →
    Price (rate z.1) ((t.patched s).target z - sound t.flank z)

theorem area (sh : Shutters) {X : KV 4} (x : X ∈ t.stamp.stage.area 1) : X ∈ ring :=
  mark_ring sh (t.stamp.booked le_rfl x)

theorem Claim.off {t : Tune} {s} (cl : t.Claim s) (sh : Shutters)
    (x : X ∉ ring) (v : K) :
    s.L v X = 0 :=
  cl.off_L fun i => x (t.area sh i)

/-! ## Getting a score -/

namespace Ready
variable {t} (h : t.Ready)
include h

theorem jump {a} (ha : late a) : group.Jump 0 0 (a 0) (a 1) :=
  late_jump h.refine ha 0

variable [Warden.Entry]

theorem prior [Plate.Theory] [T.Fill.Entry] : Stored t.prior where
  valid := (h.inherited.currency.works.valid 0).mono (by fare)
  repeatable _ ha := currency_alike h.inherited.currency (h.jump ha)
  small hz x := (h.inherited.tiny _ hz x).mono (by fare)
  axial hz x := h.inherited.axis.zone hz x

variable [Warden.RepairTheory]

theorem sound_stamp : t.stamp.Sound where
  warm := h.cheap.cold
  hot := h.cheap.hot
  near v _ := h.cheap.near v _ _
  works := h.inherited.currency.works
  tiny hz x v := h.inherited.tiny v hz x
  wide x _ d := zone_wide _ x (d.mono (by fare))
  wet := wet_tap.tint.mono (by fare)
  mark := (marker_tap h.shutters).tint.mono (by fare)
  outside x :=
    ⟨wet_out fun i => x (window_zone i),
     of_not_not fun e => x (ring_zone (mark_ring h.shutters e))⟩

section
variable [TrayBed] [Warden.Next]

theorem repeated : t.stamp.Repeated where
  wet := wet_tap.steady
  mark := (marker_tap h.shutters).steady
  k := ground_deck
  warm := h.cheap.before
  hot := h.cheap.after
  old j := currency_alike h.inherited.currency j

theorem obtain_claim [ArcTheory] [ElemTheory]
    [Theory] [ShellTheory] [Warden.LowTheory] [Foyer.FrameTheory] [Prism] :
    ∃ s, t.Claim s := by
  obtain ⟨L, E, G, k⟩ := Prism.solve (h.sound_stamp.ready h.site
    (h.sound_stamp.rhythmic h.repeated))
  exact ⟨⟨L, E, G⟩, k⟩

end

/-! ## The manuscript -/

omit [Warden.Entry] [Warden.RepairTheory] in
theorem visor_tap : Tap cost (visor 580) :=
  (h.shutters _ (by norm_num)).toTap.mono (by fare)

theorem foundation_paper : Paper t.foundation :=
  Paper.zero.stain (h.fees.flank.paper.stain h.fees.reel.paper h.visor_tap)
    (bottom_tap.mono cost_to_draft)

theorem foundation_shade : Shade zone t.foundation := by
  intro z hz x
  refine (bottom_tap.mono cost_to_draft).axis_stain (fun _ _ => rfl) ?_
  intro ne
  have l : Fuzzy (2e-20 * dial.Ldiam) (level z.1) := by
    by_contra e
    exact ne (bottom_zero (by depths [e]))
  exact (h.fees.flank.shade.stain h.fees.reel.shade h.visor_tap) _ hz ⟨x,l⟩

variable [Theory] [ShellTheory] [Warden.LowTheory] [Foyer.FrameTheory]

theorem sheet_valid : Valid cost (t.stamp.sheet 0) :=
  (h.sound_stamp.sheet.valid 0).mono (by fare)

variable [T.Fill.Entry]

theorem manuscript_stored : Stored t.manuscript := by
  have w := wet_tap.mono (v := cost) (by fare)
  have p := h.prior
  have m := h.foundation_paper.stain p.paper w
  have g := h.foundation_shade.stain p.shade w
  exact {
    valid := ⟨h.sheet_valid.mix, m.regular, h.sheet_valid.safe⟩
    repeatable := fun _ ha =>
      ⟨w.level.mask (p.repeatable _ ha).mix, m.like _ ha⟩
    small := fun hz x => (h.sound_stamp.sheet_tiny hz x 0).mono (by fare)
    axial := fun hz x => g _ hz x }

end Ready

theorem manuscript_mix (z) : t.manuscript.S z = wet z.1 * t.prior.S z := rfl

theorem manuscript_fixed : Fixed windowᶜ t.manuscript t.prior := by
  intro z _ x
  rw [manuscript_mix, wet_out x, one_mul]
  exact ⟨rfl, by change dye _ _ _ = _; rw [wet_out x, dye_one]⟩

omit [Cast] [Hand] [NomNext] in
theorem wet_bay (x : X ∈ bay) : wet X = 0 :=
  (wet_pos (domain_pos x.1).le).trans (rise_zero (by depths [x.2]))

theorem manuscript_rest : Rest bay t.manuscript :=
  fun _ _ x => by rw [manuscript_mix, wet_bay x, zero_mul]

theorem foundation_eq (x : z.1 ∈ domain) :
    t.foundation z =
      dye (visor 580 z.1) (sound t.flank z) (sound t.reel z) := by
  rw [foundation, stain, bottom_one x.1, dye_one]
  rfl

namespace Claim
variable {t s} (c : t.Claim s)
include c

theorem q_off (sh : Shutters) (x : X ∉ ring) (p) : q s (X,p) = 0 := by
  rw [q, Prism.symbol, c.off sh x, Matrix.zero_mulVec, dotProduct_zero]

theorem lens_add {H} (h : Lens tight grant base H) :
    Lens tight grant base (H + q s) := by
  apply Etch.lens_symbol h
  · exact {
      lifts := c.uniform.lifts.comp ((LiftsOn.const 0).pair .id) (Set.mapsTo_univ ..)
      hol := fun X =>
        (c.uniform.hol (0,X)).comp ((Hol.const 0).pair .id)
          (fun _ hy => by
            rw [disc_prod]; exact ⟨mem_disc_self, hy.mono (by fare)⟩) }
  · exact fun _ => (c.price _ _).mono (by fare)

end Claim

namespace Ready
variable {t s} (h : t.Ready)
include h

theorem foundation_side (x : z.1 ∈ side) : t.foundation z = sound t.flank z := by
  have a : visor 580 z.1 = 0 :=
    of_not_not (fun e => x.2 ((h.shutters _ (by norm_num)).aperture e))
  rw [foundation_eq _ x.1, a, dye_zero]

theorem record (c : t.Claim s) : Record (s.G 0) where
  stream := (c.generator.at_v 0).mono (by fare) (by fare)
  equiv _ hr _ ha := c.deck_G (h.jump ha) hr

theorem local_G (c : t.Claim s) : Local (s.G 0) ring :=
  fun _ hr _ hz x => c.off_G hr (band_subset_slit hz) (fun i => x (t.area h.shutters i))

section
variable [Warden.Entry] [Warden.RepairTheory]

theorem lens_pages (c : t.Claim s) : Lens tight grant base (t.pages s) :=
  c.lens_add ((h.sound_stamp.reel.lens 0).mono (by fare) le_rfl (by fare))

theorem lens_aim (c : t.Claim s) : Lens tight grant base (t.aim s) :=
  c.lens_add (h.fees.reel.lens.blend h.fees.live (rise_tap.tint.mono (by fare)))

end

variable [ShellTheory] [Warden.LowTheory] [Foyer.FrameTheory]

theorem foundation_reel (x : z.1 ∈ domain) (hz : z ∈ band) :
    Price reward (t.foundation z - sound t.reel z) := by
  rw [foundation_eq _ x]
  have a := h.shutters 580 (by norm_num)
  by_cases l : ap 581 z.1
  · rw [a.one (domain_zone x) (admits l (by norm_num)), dye_one, sub_self]
    exact Price.zero
  · exact dye_near (a.toTap.price _) (h.fees.reel.lens.compare h.fees.flank.lens hz
      (h.fees.rim x l)).sub_symm (by rw [sub_self]; exact Price.zero)

theorem foundation_cold (x : z.1 ∈ above) (hz : z ∈ band) :
    Price (rate z.1) (t.foundation z - sound (t.cold 0) z) := by
  have d := above_domain x
  have l := h.cheap.cold.lens 0
  by_cases a : ap 390 z.1
  · rw [rate_lit a]
    exact (h.foundation_reel d hz).sub_trans
      (h.fees.reel.lens.compare l hz (h.fees.reel_fee x))
  · have b := excludes a (k := 580) (by norm_num)
    rw [h.foundation_side ⟨d,b⟩]
    exact h.fees.flank.lens.compare l hz (h.fees.flank_fee x b)

/-! ## Density comparisons -/

variable [Warden.Entry] [Warden.RepairTheory]

theorem aim_bay (c : t.Claim s) (x : z.1 ∈ bay) (hz : z ∈ band) :
    Price reward (sound t.reel z - sound (t.aim s) z) := by
  apply h.fees.reel.lens.compare (h.lens_aim c) hz
  intro p _
  simp only [aim, Pi.add_apply]
  rw [c.q_off h.shutters (bay_out x), rise_zero (by depths [x.2]), dye_zero, add_zero, sub_self]
  exact Price.zero

theorem aim_pages (c : t.Claim s) (x : z.1 ∈ above) (hz : z ∈ band) :
    Price reward (sound (t.aim s) z - sound (t.pages s) z) := by
  apply (h.lens_aim c).compare (h.lens_pages c) hz
  intro p hp
  simp only [aim, pages, Stamp.P, stamp, Pi.add_apply]
  rw [add_sub_add_right_eq_sub, wet_pos (above_pos x)]
  exact dye_compare (rise_tap.price _) (h.fees.reel_fee x p hp) (h.fees.live_fee x p hp)

theorem flank_pages (c : t.Claim s) (x : z.1 ∈ above) (y : z.1 ∈ side) (hz : z ∈ band) :
    Price (rate z.1) (sound (t.pages s) z - sound t.flank z) := by
  apply (h.lens_pages c).compare h.fees.flank.lens hz
  intro p hp
  simp only [pages, Stamp.P, stamp, Pi.add_apply]
  rw [c.q_off h.shutters (ring_not_side y), add_zero]
  have g := (h.fees.flank_fee x y.2 p hp).sub_symm
  exact dye_near (wet_tap.price _) g
    ((h.cheap.agree x (excludes y.2 (by norm_num)) p hp).sub_trans g)

/-! ## Endpoint comparison above -/

variable [Theory] [T.Fill.Entry] [ArcTheory]

theorem manuscript_sheet (x : z.1 ∈ above) (hz : z ∈ band) :
    Price (rate z.1) ((t.stamp.sheet 0).target z - t.manuscript.target z) := by
  have p := h.manuscript_stored
  have m := p.moor wide_above above_zone
  let y := t.manuscript.back z
  have hy : y ∈ band := p.valid.read.back_map.band_mem hz
  have k := h.foundation_cold (m.back hz x) hy
  have step := (pass_phase ((m.back_price hz x).high m.gap)).coarse
  rw [m.diff h.sheet_valid (fun _ _ _ => rfl) hz x, ← step.rate (above_zone x)]
  exact dye_compare (wet_tap.price y.1) k.sub_symm (by
    change Price _ (t.prior.H y - t.prior.H y)
    rw [sub_self]; exact Price.zero)

theorem stamp_case (x : z.1 ∈ above) (hz : z ∈ band) :
    t.stamp.Case 0 z (rate z.1) := by
  have hz' := band_subset_slit hz
  have v := h.sheet_valid.read
  by_cases a : ap 980 z.1
  case neg =>
    have e : ∀ᶠ y in nhdsZ z, t.prior.S y = 0 :=
      Filter.mem_of_superset (disc_mem_nhdsZ cost) fun _ hy =>
        let r := (pass_phase hy).coarse
        h.inherited.rest (disc_subset_band hz cost_pos.le hy) (r.above x)
          (mt (r.same (above_zone x)).mp a)
    refine .quiet (v.still hz' ?_).2
      (h.prior.valid.read.still hz' e).2 (h.cheap.agree x a)
    exact e.mono fun y hy => by change wet _ * t.prior.S y = 0; rw [hy, mul_zero]
  by_cases l : Fuzzy (level z.1) (4e-6*dial.W)
  · refine .left ((wet_pos (above_pos x)).trans (rise_zero l)) (v.still hz' ?_).2
    apply Filter.mem_of_superset (disc_mem_nhdsZ cost)
    intro y hy
    have r := (pass_phase hy).coarse
    change wet y.1 * _ = 0
    rw [wet_pos (above_pos (r.above x)), rise_zero (r.upper (by depths []) l), zero_mul]
  by_cases r : Fuzzy (8e-6*dial.W) (level z.1)
  case neg => exact .one (mark_one h.shutters x a (by depths [l]) (by depths [r]))
  let U : Region := {X | X ∈ above ∧ Fuzzy (8e-6*dial.W) (level X)}
  have w : Wide U := fun _ g _ d =>
    let e := (pass d).coarse
    ⟨e.above g.1, e.lower (by depths []) g.2⟩
  have m := h.prior.moor w (fun _ g => above_zone g.1)
  have full {X} (g : X ∈ U) : t.stamp.wet X = 1 :=
    (wet_pos (above_pos g.1)).trans (rise_one g.2)
  refine .right (full ⟨x,r⟩) (m.keep h.sheet_valid ?_ hz ⟨x,r⟩).symm
  intro y _ g
  simp only [Stamp.sheet, full g, dye_one, one_mul]
  exact ⟨rfl,rfl⟩

theorem endpoint [ElemTheory] (c : t.Claim s) (x : z.1 ∈ above) (hz : Scan z) :
    Price (rate z.1) (t.manuscript.target z - s.E 0 1 z) := by
  have k := h.sound_stamp.transfer hz.band (h.inherited.fit hz x) (h.stamp_case x hz.band)
  exact ((h.manuscript_sheet x hz.band).sub_symm.sub_trans k).sub_trans
    ((c.final _ _ hz.unit).mono (rate_le _)).sub_symm

/-! ## The patched plate -/

variable [CarryTheory]

omit [ArcTheory] in
theorem patched_stored (c : t.Claim s) : Stored (t.patched s) :=
  (h.record c).stores h.manuscript_stored Price.zero

theorem fixed (c : t.Claim s) : Fixed ringᶜ (t.patched s) t.manuscript :=
  (h.record c).fixed h.manuscript_stored (h.local_G c) wide_ring ring_zone Price.zero

theorem rest (c : t.Claim s) : Rest bay (t.patched s) :=
  fun z hz x => ((h.fixed c) z (band_subset_slit hz) (bay_out x)).1.trans
    (t.manuscript_rest _ hz x)

theorem patched_bay (c : t.Claim s) (x : z.1 ∈ bay) (hz : z ∈ band) :
    (t.patched s).target z = t.foundation z := by
  rw [(h.patched_stored c).still (h.rest c) wide_bay hz x]
  change dye (wet _) _ _ = _
  rw [wet_bay x, dye_zero]

variable [FrontTheory] [ElemTheory]

theorem patched_pages (c : t.Claim s) (x : z.1 ∈ above) (hz : Scan z) :
    Price (rate z.1) ((t.patched s).target z - sound (t.pages s) z) := by
  have i : s.E 0 0 z = sound (t.pages s) z := c.initial 0 z hz.unit
  rw [← i]
  have r := (h.record c).carried h.manuscript_stored
  refine r.fits_sphere Price.zero hz.unit cost_pos.le (by fare)
    (c.energy.at_v 0)
    (fun _ hs _ hy => (c.error _ _ _ hs hy.1).mono (rate_le _))
    ?_ z ⟨hz.unit, mem_disc_self⟩
  intro y hy
  have m := (pass_phase hy.2).coarse
  rw [← m.rate (above_zone x)]
  exact h.endpoint c (m.above x) (hz.moves (above_zone x) hy)

theorem good (c : t.Claim s) : t.Good s where
  claim := c
  lens := h.lens_aim c
  stored := h.patched_stored c
  rest := h.rest c
  prior := h.prior
  fixed := ((h.fixed c).mono (Set.compl_subset_compl.mpr ring_window)).trans t.manuscript_fixed
  target hz d := by
    rcases split_domain d with x | x
    · exact ((h.patched_pages c x hz).mono (reward_rate _)).sub_trans
        (h.aim_pages c x hz.band).sub_symm
    · rw [h.patched_bay c x hz.band]
      exact (h.foundation_reel d hz.band).sub_trans (h.aim_bay c x hz.band)
  side hz d := by
    rcases split_domain d.1 with x | x
    · exact (h.patched_pages c x hz).sub_trans (h.flank_pages c x d hz.band)
    · rw [h.patched_bay c x hz.band, h.foundation_side d, sub_self]
      exact Price.zero

theorem solve [TrayBed] [Warden.Next] [Prism] : ∃ s, t.Good s :=
  let ⟨s,c⟩ := h.obtain_claim
  ⟨s,h.good c⟩

end Ready
end Tune

/-! ## Sending the optical patch to the chamber

We lift from Cartesian Hamiltonians (at the chosen spectator)
to the angular jet targets with the full weather and spectator
dependence. This is an application of `Etch`.

We ask for pricing along two faces: the effective Hamiltonian on
the spliced input gauge vs that on each of the two inputs (we need
a face only where the corresponding blend coefficient is nonzero).
Both in the pricing and the regularity it is essential to distinguish
the shallow data, the activated data and the resulting splice.
-/

section
omit [Cast] [Hand] [NomNext]

abbrev hold := Bat.hold plans
abbrev track := Bat.track plans

theorem Through.hold (h : PassL X Y) (x : X ∈ hold) : Y ∈ hold :=
  ⟨h.main x.1, x.2.imp (h.lower (by depths []))
    (mt (h.same (domain_zone x.1.1)).mp)⟩

theorem ring_hold (x : X ∈ hold) : X ∉ ring :=
  fun p => x.2.elim (ring_high p) (fun h => h (ring_in p))

variable [Warden.Entry] {u : KV 4}

theorem zone_view (tu : u ∈ track) : view u ∈ zone := by
  change Fuzzy |level _| _
  rw [level_view tu.1]
  exact tu.2

theorem track_of (hu : u ∈ pocket) (x : view u ∈ zone) : u ∈ track :=
  ⟨hu, by change Fuzzy |u 2| _; rw [← level_view hu]; exact x⟩

end

open E G

abbrev roof := Wx.Roof today

abbrev low := today.f * today.page.v 233.995
abbrev high := 9.95 * aheadDay.year.P 2

structure Weather (d : roof) : Prop where
  glass : Etch.Glass plans d
  shine : Etch.Shine plans d

structure Dry (d : roof) (venue h g : Sky → MF) : Prop where
  h_fit : Bat.Fit plans aheadDay venue h
  g_fit : Bat.Fit plans aheadDay venue g
  h_test : Wx.Test ann (Wx.warm today) h
  g_test : Wx.Test ann (Wx.active today d) g
  h_axis {X : KV 4} : X ∈ zone → ∀ t s s' v, h ![t,s,v] X = h ![t,s',v] X
  price (a) : Price cash (g a - h a)
  same {X : KV 4} : Fuzzy (level X) (3e-6 * dial.W) ∨ (X ∈ zone ∧ ¬ ap 900 X) →
    ∀ a, g a X = h a X

structure Mark (d : roof) (F : Sketch) : Prop where
  ink : Etch.Ink plans d F
  vivid : Etch.Vivid plans F

def Axis (F : Sketch) : Prop :=
  ∀ ⦃X : KV 4⦄, X ∈ zone → ∀ t s s' v p, Ark.Plain today p →
    F ![t,s,v] (X, p) = F ![t,s',v] (X, p)

structure Faces (R L A : Sketch) (vac : Sky → MF) (X : KV 4) (q : ℝ) : Prop where
  pay (v : K) : Price q (vac (.rest v) X)
  left : rise X ≠ 1 → ∀ v p, Ark.Plain today p →
    Price q (R (.rest v) (X,p) - A (.rest v) (X,p))
  right : rise X ≠ 0 → ∀ v p, Ark.Plain today p →
    Price q (L (.rest v) (X,p) - A (.rest v) (X,p))

structure Choir where
  t : Tune
  d : roof
  venue : Sky → MF
  h : Sky → MF
  g : Sky → MF
  reel : Sketch
  live : Sketch
  current : Sketch
  vac : Sky → MF
  J : Bat.Goal plans

namespace Choir
variable (c : Choir) (s : Tune.Score)

structure Ready : Prop where
  weather : Weather c.d
  dry : Dry c.d c.venue c.h c.g
  tune : c.t.Ready
  reel_zero : c.reel 0 = c.t.reel
  live_zero : c.live 0 = c.t.live
  reel : Mark c.d c.reel
  live : Mark c.d c.live
  current : Mark c.d c.current
  axis : Axis c.reel
  shift : ∀ r : Sky, r 2 = 0 → ∀ a, c.vac (r+a) = r.turn.pull (c.vac a)
  actual : ∀ a, ∀ u ∈ track, c.J a u = jet (c.current a) u
  main {X : KV 4} : X ∈ main → Faces c.reel c.live c.current c.vac X low
  hold {X : KV 4} : X ∈ hold → Faces c.reel c.live c.current c.vac X high

def goal : Sketch :=
  Etch.blend rise c.reel c.live + Etch.blot s.L

def bat : Bat plans := ⟨c.h, c.g, Etch.jet plans (c.goal s)⟩

def wicket : Wicket := ⟨c.bat s, c.t.patched s, c.t.aim s⟩

structure Good : Prop where
  tune : c.t.Good s
  charged : (c.bat s).Charged aheadDay c.venue c.d
  light : (c.bat s).Light aheadDay c.vac c.J
  wicket : (c.wicket s).Clear

namespace Ready
variable {c s} (h : c.Ready) (p : c.t.Good s)
include h

theorem zero : c.goal s 0 = c.t.aim s := by
  funext z
  rw [goal, Pi.add_apply, Pi.add_apply, Etch.blend, h.reel_zero, h.live_zero,
    show Etch.blot s.L 0 = Prism.symbol (s.L 0) from ?_]
  · rfl
  · simpa using Etch.blot_rest s.L 0

include p

theorem ink : Etch.Ink plans c.d (Etch.blot s.L) := by
  refine h.weather.shine.ink p.claim.uniform ?_
  intro r hr v
  exact p.claim.deck_L (early_jump hr (.rest v))

theorem blot_price (a X q) (hq : Ark.Plain today q) :
    Price low (Etch.blot s.L a (X,q)) :=
  (h.weather.shine.price_blot p.claim.price _ _ _ hq).mono (by fare)

theorem blot_zero (x : X ∉ ring) (v q) :
    Etch.blot s.L (.rest v) (X,q) = 0 := by
  rw [Etch.blot_rest, Prism.symbol, p.claim.off h.tune.shutters x,
    Matrix.zero_mulVec, dotProduct_zero]

variable [Warden.Entry]

theorem in_tail (l : Fuzzy (level X) (3e-6 * dial.W)) (a q) :
    c.goal s a (X,q) = c.reel a (X,q) := by
  have e : a.turn.pos X ∉ ring := fun x =>
    ring_low x (by change Fuzzy (level (turn _ _ X)) _; rwa [level_turn])
  simp only [goal, Pi.add_apply, Etch.blend, Etch.blot, Prism.symbol]
  rw [rise_zero (by depths [l]), dye_zero, p.claim.off h.tune.shutters e,
    Matrix.zero_mulVec, dotProduct_zero, add_zero]

variable [Warden.RepairTheory]

theorem mark : Mark c.d (c.goal s) where
  ink := (h.reel.ink.blend h.weather.glass h.live.ink
    (rise_tap.tint.mono (by fare)) (fun _ => rise_tap.steady _ _)).add (h.ink p)
  vivid := (h.reel.vivid.blend h.live.vivid rise_tap.price).add fun a X q hq =>
    (h.blot_price p a X q hq).mono (by fare)

theorem fee {r} (f : Faces c.reel c.live c.current c.vac X r)
    (or : r = low ∨ X ∉ ring) (v q) (hq : Ark.Plain today q) :
    Price r (c.current (.rest v) (X,q) - c.goal s (.rest v) (X,q)) := by
  apply Price.sub_symm
  rw [goal, Pi.add_apply, Pi.add_apply, add_sub_right_comm, Etch.blend]
  apply Price.add
  · by_cases e : rise X = 0
    · rw [e, dye_zero]
      exact f.left (by rw [e]; exact zero_ne_one) _ _ hq
    by_cases e' : rise X = 1
    · rw [e', dye_one]
      exact f.right e _ _ hq
    exact dye_near (rise_tap.price _) (f.left e' _ _ hq) (f.right e _ _ hq)
  · rcases or with rfl | off
    · exact h.blot_price p _ _ _ hq
    rw [h.blot_zero p off]
    exact Price.zero

section
variable [Ark.RootTheorem]

theorem dim {U : Region} {q r}
    (sub : U ⊆ domain) (stable : ∀ X Y, PassL X Y → X ∈ U → Y ∈ U)
    (gap : q ≤ r ∧ q ≤ r - Ark.cut today)
    (bill : ∀ X ∈ U, Faces c.reel c.live c.current c.vac X r)
    (or : ∀ X ∈ U, r = low ∨ X ∉ ring) :
    (c.bat s).Dim c.vac c.J U q :=
  Etch.dim h.weather.glass h.weather.shine h.current.ink (h.mark p).ink
    h.current.vivid (h.mark p).vivid h.actual (fun _ _ _ => rfl) h.shift
    (fun _ _ => stable _ _ (through_turn _ _ _))
    (fun _ hu x => track_of hu (domain_zone (sub x))) gap.2 fun v X x =>
      ⟨((bill X x).pay v).mono gap.1, h.fee p (bill X x) (or X x) v⟩

theorem light : (c.bat s).Light aheadDay c.vac c.J where
  main := h.dim p (fun _ x => x.1) (fun _ _ b => b.main)
    (by fare) (fun _ => h.main) (fun _ _ => .inl rfl)
  hold := h.dim p (fun _ x => x.1.1) (fun _ _ b => b.hold)
    (by fare) (fun _ => h.hold) (fun _ x => .inr (ring_hold x))

variable [ArcTheory]

theorem charged : (c.bat s).Charged aheadDay c.venue c.d where
  h_fit := h.dry.h_fit
  g_fit := h.dry.g_fit
  h_test := h.dry.h_test
  g_test := h.dry.g_test
  h_axis := h.dry.h_axis
  price := h.dry.price
  same := h.dry.same
  j_real := Etch.jet_real h.weather.glass _
  j_beat := by intros u r; exact Etch.jet_beat h.weather.glass (h.mark p).ink
  j_shift := Etch.jet_shift h.weather.glass (h.mark p).ink
  j_axis {u} hu l t a b v := by
    refine Etch.jet_congr h.weather.glass hu (fun q hq => ?_)
    have e : Fuzzy (level (view u)) (3e-6 * dial.W) := by rwa [level_view hu.1]
    change c.goal s _ (view u,q) = _
    rw [h.in_tail p e, h.in_tail p e]
    exact h.axis (zone_view hu) _ _ _ _ _ hq
  j_lifts := Etch.jet_lifts h.weather.glass (h.mark p).ink
  j_arc hs _ _ hp m := Etch.jet_arc h.weather.glass (h.mark p).ink ⟨m, _, hs, hp⟩

theorem good : c.Good s where
  tune := p
  charged := h.charged p
  light := h.light p
  wicket := {
    stored := p.stored
    rest := p.rest
    lens := p.lens
    tilt := by
      intro u hu x
      change Ark.Tilt _ _ _ (atPoint (c.t.aim s) _)
      rw [← h.zero]
      exact Etch.tilt h.weather.glass (h.mark p).ink (h.mark p).vivid
        (track_of hu (court_zone x)) 0
    jet := fun _ _ => congrArg (fun F => jet F _) h.zero
    target := fun x hz => (p.target hz (court_main x).1).mono (by fare) }

end

end Ready
end Choir

/-! ## Signature used to link optical calculation to final earnings

Here and above, times and currency of the present step.
`ReadyG` refers to our spliced gauge, `Hem` to the optical
patch (or an eventual revision), and `FitShell` to what should
hold upon completing the optical revision after chamber solutions.

The ideal axial anchor is a parameter.
-/

abbrev face (g : Sky → MF) : Cloth K := fun X => (g 0 X).map KC.re

variable [Radios] [LastBed] [LastPlate]

abbrev Lside (g : Sky → MF) : FullFn K :=
  fun z => (Radios.dawn 0 (g 0) z).re
abbrev Lmain (k : Sky → MF) : FullFn K :=
  fun z => (Radios.main.light .full 0 (k 0) z).re

structure ReadyG (ga : Cloth K) (g : Sky → MF) : Prop where
  fit : Bat.Fit plans aheadDay Radios.main.venue g
  ready (a) : Radios.main.Ready .full a (g a)
  near (v X) : Fuzzy |level X| (10 * dial.Ldiam) →
    Price (today.f * today.page.v 233.44) (g (.rest v) X - (ga X).map KC.ofK)
  fake (v X) : 5 - today.X⁻¹ ≤ Hall.radius X →
    g (.rest v) X = (Scenario.venue X).map KC.ofK
  far (v X) : Fuzzy (1e-5 * dial.W) (level X) →
    g (.rest v) X = (LastBed.g v X).map KC.ofK
  lens : Lens tight grant base (Lside g)
  vac (v X) : X ∈ side → Price (0.999 * rate X) (Radios.setback (Sky.rest v) (g (.rest v)) X)

structure Hem (g : Sky → MF) (P : Plate K) : Prop where
  stored : Stored P
  prior : Stored (LastPlate.p 0)
  fixed : Fixed windowᶜ P (LastPlate.p 0)
  aim {z : Pt K} : z.1 ∈ side → Scan z → Price (rate z.1) (P.target z - sound (Lside g) z)

structure FitShell (g k : Sky → MF) (P : Plate K) : Prop extends Hem g P where
  lens : Lens tight grant base (Lmain k)
  through {z : Pt K} : z.1 ∈ court → Scan z →
    Price (fit z.1) (P.target z - sound (Lmain k) z)

omit [LastBed]

theorem Etude.Ready.shell [Warden.Entry] [TrayBed] [Warden.Next]
    [Theory] [ArcTheory] [ShellTheory] [Warden.LowTheory] [Foyer.FrameTheory]
    {s : Etude} (h : s.Ready) (r : s.Complete)
    {g k : Sky → MF} (l : s.L = Lmain k) (m : Hem g s.w.P) :
    FitShell g k s.stop := by
  have j : Lens tight grant s.k s.L := by
    refine (show Lens s.play.w s.play.cash s.play.k s.play.L from
      ⟨h.good.frame, ?_⟩).mono (by fare) (by fare) (by fare)
    intro z hz c hc
    have ic : ExactPrice 0 c := by
      simpa using ExactPrice.one.add hc
    rw [← h.good.start hz, ← h.good.start]
    · exact h.good.H_dil 0 Price.zero z hz c hc
    · exact show ExactPrice 0 (c • z.2) from zero_add (0 : ℝ) ▸ ic.smul hz
  have j' := j.replace base_healthy (base_width (by fare)) h.near
  exact {
    stored := r.stored
    prior := m.prior
    fixed := (r.fixed.mono (Set.compl_subset_compl.mpr wing_window)).trans m.fixed
    aim := fun x hz => by
      rw [r.fixed.off r.stored m.stored wide_wing wing_zone hz.band (side_out x)]
      exact m.aim x hz
    lens := l ▸ j'
    through := fun x hz => by
      rw [← l, sound, ← j.eq_read j' hz.band ((h.near _).high (by fare))]
      exact r.aim x hz }

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Join
