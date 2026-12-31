module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Gang.Pitch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Lining
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastCash
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Ending
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.FilmTap
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericAPI

/-!
# Playback and reprises for the glider layer

Combine the exact launch symmetries, viewing results and
crop-independent data on each strip with the paint-pot
and accounting contracts.

In particular, visible markers carry a definite strip. We
work in a year; even if we want a comparison independent
of repricing, we can pay at least base rate.

For manuscript pointers see `Pitch` and `Glide.Cellar`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Gang

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
section
open scoped KArith
open Ultra ZoomCalc DSL Geod Stage Rotate T.Glide
open scoped Matrix

open Silo Strip

variable [Request] [Design] [Forecast] [Block]

/-! ## Crop order -/

section
variable [Zoom]

def co (b : Brochure) : Crop → K :=
  Wheel.cutoff b.hall b.slip.dial

def edge (b : Brochure) : Crop → K :=
  limit b.hall b.slip.dial

def pace (b : Brochure) : ℝ := b.slip.dialPrices.W

/-- The cutoffs are strictly increasing with crop restriction;
also the W price relevant to recutting. -/
structure Cuts (a : Take) (dw : ℝ) : Prop where
  pos (k) : 0 < co a.b k
  lite : co a.b .full < co a.b .lite
  lower : co a.b .lite < co a.b .lower
  price : ExactPrice (pace a.b) (co a.b .lite)
  pitch : pace a.b ≤ a.pitch / 2 - dw * s 602

namespace Cuts
variable {a : Take}

theorem establish [Desk] [Calendar] [Bell] [AlmanacTables]
    {i : ℤ} {w} (hc : Audit ⟨i, a.b, w⟩) (hd : Depths ⟨i, a.b, w⟩) :
    Cuts a Calendar.dw := by
  have cf k : 0 < co a.b k ∧ ExactPrice (pCut Calendar.dw a.b.slip k) (co a.b k) :=
    ⟨(hd.cutoff k).1, (hd.cutoff k).2.2.2⟩
  have lt {j k} (h : pCut Calendar.dw a.b.slip k < pCut Calendar.dw a.b.slip j) :
      co a.b j < co a.b k := by
    have hh := ((cf j).2.price.high h).abs_lt (cf k).2.low
    rwa [abs_of_pos (cf j).1, abs_of_pos (cf k).1] at hh
  let y := a.b.slip
  have C : Capital y := hc.capital
  have c₁ : (1 : ℝ) ≤ c 60 := by
    have : c 50 < c 60 :=
      (Slot.lt_step _).trans_le (c_step (by decide) (by decide) (by decide))
    exact_mod_cast (Nat.succ_le_iff.mpr ((Nat.zero_le _).trans_lt this))
  have W : Calendar.dw * s 650 < y.dialPrices.W := by
    have nn := mul_nonneg Calendar.dw_nonneg (Nat.cast_nonneg (α := ℝ) (s 650))
    have pos : 0 < y.year.η := by karith [nn, C.η]
    karith [nn, C.η, pos * c₁, C.Δ, C.W]
  have W₀ : 0 ≤ y.dialPrices.W := (hd.cutoff .lite).2.2.1
  have wd {n} (h : n ≤ s 650) : Calendar.dw * n < y.dialPrices.W :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) Calendar.dw_nonneg).trans_lt W
  refine ⟨fun k => (cf k).1, lt ?_, lt ?_, (cf .lite).2, ?_⟩
  · have l : 10000 * y.dialPrices.W < y.dialPrices.a := hd.W
    change y.dialPrices.W < y.dialPrices.a
    karith [W₀, l]
  · exact wd ((Slot.lt_step _).le.trans (s_step (by decide) (by decide) (by decide)))
  · have w₂ : Calendar.dw * s 602 < y.dialPrices.W :=
      wd ((Slot.lt_step _).le.trans (s_step (by decide) (by decide) (by decide)))
    have j : 10 ^ 100 * y.dialPrices.W < y.year.charge :=
      (hc.means (.inl (hc.base .full 4))).W le_rfl (by decide)
    change y.dialPrices.W ≤ y.year.pen a.cell 20000 / 2 - _
    karith [w₂, W₀, j, C.pitch a.cell]

variable {dw : ℝ} (g : Cuts a dw)
include g

theorem min_cut (k) : co a.b .full ≤ co a.b k := by
  cases k
  · exact le_rfl
  · exact g.lite.le
  · exact (g.lite.trans g.lower).le

theorem max_cut (k) : co a.b k ≤ co a.b .lower := by
  cases k
  · exact (g.lite.trans g.lower).le
  · exact g.lower.le
  · exact le_rfl

theorem eq_edge {k} (hk : k ≠ .full) : co a.b k = edge a.b k := by
  have lt : co a.b .full < co a.b k := by
    cases k
    · exact (hk rfl).elim
    · exact g.lite
    · exact g.lite.trans g.lower
  exact (max_choice _ _).resolve_left
    (lt_of_le_of_lt (le_max_left _ _) lt).ne'

theorem W : co a.b .lite = 1e-11 * a.b.slip.dial.W :=
  g.eq_edge (by decide)

theorem d : co a.b .lower = (a.b.hall.d ^ s 630) / 10 :=
  g.eq_edge (by decide)

theorem cross {j k : Crop} (h : j ≠ k) :
    co a.b k ≤ max (edge a.b j) (edge a.b k) := by
  by_cases full : k = .full
  · subst k
    exact (g.min_cut j).trans ((g.eq_edge h).le.trans (le_max_left ..))
  · exact (g.eq_edge full).le.trans (le_max_right ..)

end Cuts

def Shared (a b : Take) (x : K) : Prop :=
  a.crop = b.crop ∨ 2 * max (edge a.b a.crop) (edge a.b b.crop) ≤ x

theorem move_guard [T.Ridge] [Loop] [Cap] [FlightTheory] [Spindle]
    {a b : Take} (q : Cut a) {dw} (g : Cuts a dw)
    (h : a.Same b) {x c} (hs : Shared a b x) (ha : spindleGuard a 44 x c) :
    spindleGuard b 44 x c := by
  unfold spindleGuard tape at ha ⊢
  rw [← Sync.wheel_eq h, ← h.color]
  by_cases he : a.crop = b.crop
  · rwa [← he]
  have near : x < 2 * c := by
    have t := q.shelves.good a.crop
    karith [t.small * t.post_pos ha.1, t.post_pos ha.1, (abs_lt.mp ha.2.2).2]
  have cut : co a.b b.crop < c := by
    karith [near, g.cross he, hs.resolve_left he]
  refine ⟨?_, q.shelves.duty _ _ _ _ ha.1 ha.2.1 cut, ?_⟩
  · rw [q.shelves.post _ a.crop]; exact ha.1
  · rw [q.shelves.width, ← q.shelves.width a.crop]; exact ha.2.2

end

/-! ## Setting the stage -/

variable [T.Ridge] [Loop] [Cap] [FlightTheory] [Cinema] [PiecerAll] [Spindle] [Show]

section
variable [AlmanacTables] [Zoom] [Desk] [Calendar]

/-- The conditions and bare data at an allowed take. -/
structure Play (a : Take) (P : Paint) : Prop where
  stage : StageReady a.b.hall Calendar.dw
  cuts : Cuts a Calendar.dw
  reel (v) : ∃ w, Reel a.b.hall Calendar.dw w (a.b.nom v)
  cut : Cut a
  priced : Spins a (Toll.base a.b.slip.year)
  solo : a.Solo (Toll.base a.b.slip.year)
  lit : Illuminated a P

end

section
variable [Aperture] [Vista] [Bell] [Rider]
variable [T.Bridge.Outlook] [Geod.RoundTheory] [Margin] [Province.Trust] [Chest]
variable [Fit] [Cash] [Shuttle] [Lining]
variable [AlmanacTables] [Zoom] [Desk] [Calendar]

theorem play {p : Province} (hp : p.OK) {P} (scene : Scene p P) {a : Take}
    (ha : a.Valid p) (e : a.role = .fly) :
    Play a (P a) := by
  obtain ⟨i, w, ev⟩ := ha.event
  let s : Stagebill := ⟨i, a.b, w⟩
  have hs : s.OK p := ev
  have inList : a.color ∈ colors := by
    have list := ha.plays
    rw [Take.plays, e, Fit.eq, Show.colors] at list
    exact list
  have load : Loaded a s := ⟨rfl, e, inList⟩
  have spins := Shuttle.pencils hp hs load
  have cash := Cash.audit hp hs
  have chest := Chest.reserves hp
  exact {
    stage := set_stage hp ev
    cuts := Cuts.establish cash (chest.depths hs)
    reel := fun v => ⟨_, (chest.film hs).reel v (le_max_left ..) (le_max_right ..)⟩
    cut := spins.cut
    priced := spins.spins (cash.base ..)
    solo := Lining.runs hp hs e ⟨ha.plays, rfl, cash.base ..⟩
    lit := scene.lit ha e
  }

theorem some_play {p : Province} (hp : p.OK) {a : Take}
    (ha : a.Valid p) (e : a.role = .fly) :
    ∃ P, Play a P :=
  let ⟨_, scene⟩ := Lining.scene hp
  ⟨_, play hp scene ha e⟩

end

namespace Play
variable [Zoom] [Desk] [Calendar]
variable {a : Take} {P : Paint} (p : Play a P) {e : Bool} {v : K} {z : Coord K}
include p

local notation "H" => a.b.hall
local notation "F" => a.half e v
local notation "V" => frame a e z

theorem groom (e v) : Half.Groom (a.gear (Toll.base a.b.slip.year)) (a.half e v) :=
  (p.solo.fit.broad e).groom v

theorem guide (e v) : (a.half e v).guide = spindleGuide a e v := by
  change (a.half e v).bare.guide = _
  rw [p.lit.bare, p.cut.guide]

theorem metric (e v) : (a.half e v).guide.g = a.b.nom v :=
  p.solo.fit.metric e v

theorem visible (hz : (F).Shows z) : (F).Visible z := by
  rcases hz with h | h
  · exact .inl ⟨false, ((p.groom e v).haze_light false h).symm ▸ zero_lt_one⟩
  · exact .inr h

theorem framed (hz : (F).Visible z) : Framed a e z :=
  p.lit.ink e v (((p.groom e v).check (.inl hz)).symm ▸ zero_lt_one)

theorem marked (hz : (F).Visible z) :
    (∃ c, Post a z.1 c) ∧ |level (H).ann z.1| ≤ 2 * tip H := by
  obtain ⟨hg, c, -, h⟩ := p.framed hz
  exact ⟨⟨c, Tuning.post p.cut h (by norm_num)⟩, hg.1⟩

theorem projected (v) :
    Projects H (a.b.nom v) (Cinema.camera.move H (a.b.nom v)) :=
  let ⟨_, r⟩ := p.reel v
  p.stage.studio.projects r

theorem obs_pos (hz : (F).Visible z) :
    observed H (a.b.nom v) V = (F).win.pos z := by
  have sh : (lamp F).Shows z := .inr (Or.comm.mp hz)
  exact ((p.lit.seen.lights e v).shows sh).2

theorem pos_engaged {c} (he : Engaged a z c) (e v) :
    (a.half e v).guide.Z z =
      ((spindleTable a).unit H e (a.b.nom v)).Z (scaleTime H (spindleGain a) z) := by
  change (a.half e v).bare.guide.Z z = _
  rw [p.lit.bare, ← p.cut.ride he]
  exact (eq_of_eventuallyEq_nhdsZ (p.priced.seat e v he).pos).symm

/-- Along every segment up to a visible tip, the shot runs
through observations of the bent view. -/
theorem segment (hz : (F).Visible z) {s} (hs : s ∈ Set.uIcc 0 z.2) :
    ∃ y ∈ (V).path H,
      let u := (V).bend (H).ann y
      u.Good H ∧ u.x = (V).x ∧ (F).guide.Z (z.1, s) = observed H (a.b.nom v) u := by
  obtain ⟨hg, c, en, -⟩ := p.framed hz
  let τ := scaleTime H (spindleGain a)
  have ht : (τ (z.1, s)).2 ∈ Set.uIcc 0 (τ z).2 := by
    have h := uIcc_mul hs (spindleGain a (level (H).ann z.1))
    rw [mul_zero] at h
    exact h
  have he : Engaged a (z.1, s) c := by
    refine ⟨en.post, ?_⟩
    have hp : 0 ≤ range H (model a.color) := (abs_nonneg _).trans en.lap
    exact abs_le.mpr (Set.uIcc_subset_Icc
      ⟨neg_nonpos.mpr hp, hp⟩ (abs_le.mp en.lap) ht)
  have vu : V = view H (model a.color) e (τ z) := by
    rw [frame, Drum.frame, p.lit.gain]
    rfl
  rw [vu] at hg ⊢
  rw [p.pos_engaged he]
  obtain ⟨_, r⟩ := p.reel v
  exact p.stage.segment r hg ht

end Play

/-! ## Same-ticket replay -/

section
variable [Aperture] [Vista] [Bell] [Rider]
variable [T.Bridge.Outlook] [Geod.RoundTheory] [Margin] [Province.Trust] [Chest]
variable [Fit] [Cash] [Shuttle] [Lining]
variable [AlmanacTables] [Zoom] [Desk] [Calendar]

theorem rerun {p : Province} (hp : p.OK)
    {a b : Take} (ha : a.Valid p) (hb : b.Valid p)
    (hf : a.role = .fly) (h : a.Same b) :
    Rerun a b := by
  obtain ⟨P, S⟩ := Lining.scene hp
  have pa := play hp S ha hf
  have pb := play hp S hb (h.role.symm.trans hf)
  intro v w e z hz
  dsimp only
  intro shared path
  constructor
  · have vZ := pa.visible hz
    obtain ⟨-, c, -, post⟩ := pa.framed vZ
    have other := move_guard pa.cut pa.cuts h shared post
    have colors (i) : P a i (pair a z) = P b i (pair b z) := by
      have : pair b z = pair a z := by rw [pair, pair, h.ticket]
      rw [this]
      exact S.same ha hb hf h post other i z.2
    have d := pa.lit.dyed e v
    have d' := pb.lit.dyed e w
    constructor
    · rw [d.light, d'.light]; exact colors _
    · rw [d.flag, d'.flag]; exact colors _
    · rw [d.shine z, d'.shine z]; exact colors _
    · rw [d.canvas, d'.canvas]; exact colors _
    · rw [d.hinge, d'.hinge]; exact colors _
    · rw [pa.lit.bare, pb.lit.bare]
      apply Sync.twin pa.cut pb.cut h (c := c)
        (Tuning.post pa.cut post (by norm_num))
      apply Tuning.post pb.cut (r := 44) _ (by norm_num)
      rw [← h.ticket]; exact other
    · intro s hs
      obtain ⟨y, hy, -, -, eq⟩ := pa.segment vZ hs
      rw [eq, pa.metric, pb.metric]
      exact path y hy
  · rw [pa.lit.band, pb.lit.band, h.ticket]

end

section
variable [Aperture] [Vista] [Bell] [Rider]
variable [T.Bridge.Outlook] [Geod.RoundTheory] [Margin] [Province.Trust] [Chest]
variable [Fit] [Cash] [Shuttle] [Lining]

public theorem cellar [ArcTheory] [Geod.Theory] : Cellar where
  screens {_ _ _ _ p} hp := by
    have chest := Chest.reserves hp
    obtain ⟨_, scene⟩ := Lining.scene hp
    exact {
      palace := (ready hp).palace
      film := chest.film
      seating := chest.seating
      timing := scene.timing
      seen := fun ha hf => (scene.lit ha hf).seen
      rerun := rerun hp
    }

end

/-! ## Exact reprises -/

namespace Play
variable [Zoom] [Desk] [Calendar]
variable {a : Take} {P : Paint} (p : Play a P) {e : Bool} {v : K} {z : Coord K}
include p

local notation "H" => a.b.hall
local notation "F" => a.half e v
local notation "V" => frame a e z

theorem repaint (c : Cue) (w : K) :
    (F).EchoPaint (a.half (c.wing e) w) z (z.1 + c.shift e, z.2) := by
  have d := p.lit.dyed e v
  have d' := p.lit.dyed (c.wing e) w
  have h : pair a (z.1 + c.shift e, z.2) = pair a z := Prod.ext (c.depth ..) rfl
  constructor
  · intro s; simp only [d.haze, d'.haze, Function.comp_apply, h]
  · intro s; simp only [d.mark, d'.mark, Function.comp_apply, h]
  · simp only [d.flag, d'.flag, Function.comp_apply, h]
  · simp only [d.light, d'.light, Function.comp_apply, h]
  · rw [d.shine z, d'.shine (z.1 + c.shift e, z.2), h]
  · simp only [d.plus, d'.plus, Function.comp_apply, h]
  · simp only [d.minus, d'.minus, Function.comp_apply, h]
  · simp only [d.canvas, d'.canvas, Function.comp_apply, h]
  · simp only [d.hinge, d'.hinge, Function.comp_apply, h]

variable [ArcTheory]

theorem echo (hz : (F).Visible z) (c : Cue) (w : K) :
    ∀ᶠ l in nhdsZ z.1,
      (F).bare.EchoLaunch c.iso (a.half (c.wing e) w).bare l (l + c.shift e) := by
  obtain ⟨⟨_, post⟩, hx⟩ := p.marked hz
  rw [p.lit.bare, p.lit.bare]
  filter_upwards [p.stage.room hx, Tuning.neighborhood post] with l hl g
  exact Tuning.echo p.cut e v w p.stage c g hl

theorem reprise_cue (v w : K) (c : Cue) {int : Prop}
    (ht : int → ∀ e i, Turn (c.shift e i)) :
    a.reprise v w c.iso c.flip int c.shift := by
  intro e l s
  dsimp only
  intro h
  have d := p.repaint (e := e) (v := v) (z := (l, s)) c w
  have vis := h.elim id d.visible.mpr
  have echoZ := of_eventually_nhdsZ (p.echo vis c w)
  refine ⟨d, echoZ, ?_, ?_⟩
  · obtain ⟨⟨_, post⟩, _⟩ := p.marked vis
    rw [p.lit.bare, p.lit.bare]
    exact fun h => Tuning.phases p.cut _ _ _ _ post (c.height e) (ht h e)
  · rw [p.lit.band, p.lit.band, p.stage.level_eq]

theorem spin (v w t z : K) : a.Spin v w t z (offset t z) := by
  apply p.reprise_cue v w (.spin t z)
  rintro ⟨h, rfl⟩ e i
  cases e <;> fin_cases i <;> simp [Cue.shift, offset, Wing.sign, Turn, h, neg_div]
  exact h.neg

theorem reprise : a.Reprise where
  spin v w t z _ := ⟨_, p.spin v w t z⟩
  rev v w _ := ⟨_, p.reprise_cue v w .reversal (by simp [Cue.shift, Turn])⟩

omit [ArcTheory]

/-! ## Local symmetry in still water -/

theorem view_level {u : View} (hu : u.Good H) :
    (H).level (u.cart (H).ann) = u.x :=
  p.stage.studio.rules.level (p.stage.span hu)

theorem still_level (hz : (F).Visible z)
    (st : Still H (a.b.nom v) z.1) {s} (hs : s ∈ Set.uIcc 0 z.2) :
    (H).level ((F).guide.Z (z.1, s)) = level (H).ann z.1 := by
  obtain ⟨r, hr, hm⟩ := st
  obtain ⟨y, -, hg, hx, eq⟩ := p.segment hz hs
  let u := (V).bend (H).ann y
  have level : (H).level (u.cart (H).ann) = level (H).ann z.1 :=
    (p.view_level hg).trans hx
  have stay := (p.projected v).near (level.symm ▸ hr) hm
  exact (congrArg (H).level (eq.trans stay)).trans level

theorem still_prefix (hz : (F).Visible z)
    {w} (st : Still H (a.b.nom v) z.1) (st' : Still H (a.b.nom w) z.1)
    (t u : K) {s} (hs : s ∈ Set.uIcc 0 z.2) :
    let i := Iso.az t u
    ∀ᶠ x in nhdsZ ((F).guide.Z (z.1, s)),
      a.b.nom w (i.pos x) = i.m * a.b.nom v x * i.mᵀ := by
  have lim := p.stage.level_lim ((F).guide.Z (z.1, s))
  rw [p.still_level hz st hs] at lim
  obtain ⟨r, hr, hm⟩ := st
  obtain ⟨r', hr', hm'⟩ := st'
  have hx : |level (H).ann z.1| < 5 * tip H :=
    (p.marked hz).2.trans_lt (by karith [p.stage.tip_pos])
  dsimp only
  filter_upwards [Spine.pilot_abs_lt lim hr, Spine.pilot_abs_lt lim hr', Spine.pilot_abs_lt lim hx]
    with x h h' g
  have eq : (H).level ((Iso.az t u).pos x) = (H).level x :=
    p.stage.level_eq (.spin t u) x
  rw [hm' _ ((congrArg abs eq).trans_le h'.le), hm _ h.le]
  have wide : (H).ann.Wide ((H).ann.pitch x) := p.stage.wide g.le
  have wide' : (H).ann.Wide ((H).ann.pitch (AxK.rot u x)) := by
    rwa [p.stage.reg.pitch_rot]
  rw [Iso.pos_az_eq, (p.stage.reg.toric wide').time,
    (p.stage.reg.toric wide).axial, Iso.m_az, Iso.azMat_eq_rotM]

/-! ## Survey and recutting -/

/-- Depth observed at a point, but measured back in stationary
view coordinates. This stays *exactly* constant during an
excursion toward the hinge (unlike the more directly measured
level). -/
def hat (b : Brochure) (v : K) (x : K4) :=
  b.hall.level (reverseMap b.hall (b.nom v) x)

theorem hat_at (hz : (F).Visible z) :
    hat a.b v ((F).win.pos z) = (V).x := by
  rw [hat, ← p.obs_pos hz]
  have inv : reverseMap H (a.b.nom v) (observed H (a.b.nom v) V) = (V).cart (H).ann :=
    (p.projected v).left _
  rw [inv]
  exact p.view_level (p.framed hz).1

theorem small {n} (hn : s 600 < n) : (H).d ^ n ≤ 1 / 2 :=
  have hs := p.stage.small
  have bound : (H).d ^ n ≤ (H).d ^ 1 :=
    pow_le_pow_of_le_one p.stage.d_pos.le (hs.trans (by norm_num)) (by omega)
  by simpa only [pow_one] using bound.trans (by simpa using hs)

theorem hat_ge (x : K4) {u} (hu : 0 ≤ u) (hx : 2 * u ≤ (H).level x) :
    u ≤ hat a.b v x := by
  let f := Cinema.camera.move H (a.b.nom v)
  have le := (p.projected v).level (f.rev x)
  rw [(p.projected v).right x] at le
  have g : (H).level x - hat a.b v x ≤ 1 / 2 * |hat a.b v x| :=
    ((abs_le.mp le).2).trans (mul_le_mul_of_nonneg_right
      (p.small ((Slot.lt_step _).trans_le (s_step (by decide) (by decide) (by decide))))
      (abs_nonneg _))
  rcases le_total 0 (hat a.b v x) with h | h
  · rw [abs_of_nonneg h] at g
    karith [hu, hx, g]
  · rw [abs_of_nonpos h] at g
    karith [hu, hx, g]

/-- The overlap zone uses view depth but is tolerant to
perturbations high even at W price. -/
def zone (b : Brochure) (v : K) : Set K4 :=
  {x | ∃ y, 10 * co b .lite ≤ y ∧ High (pace b) (hat b v x - y)}

theorem zone_low {x} (hx : x ∈ zone a.b v) : 2 * co a.b .lite ≤ hat a.b v x := by
  obtain ⟨y, hy, h⟩ := hx
  have g := h.abs_lt p.cuts.price.low
  have pos := p.cuts.pos .lite
  rw [abs_of_pos pos, abs_lt] at g
  karith [pos, hy, g.1]

theorem covered (x) (hx : 1e-7 * a.b.slip.dial.W ≤ (H).level x) :
    x ∈ zone a.b v := by
  have pos := p.cuts.pos .lite
  refine ⟨_, p.hat_ge x (mul_nonneg (by norm_num) pos.le) ?_, by rw [sub_self]; exact .zero⟩
  karith [p.cuts.W, hx, pos]

open ZoomCalc.Cart (size)

theorem back [GenericTheory] {x y : K4} {q} (high : High q (y - x)) :
    let f := Cinema.camera.move H (a.b.nom v)
    High q (f.rev y - f.rev x) := by
  intro f
  let d := y - x
  let w := f.rev y - f.rev x
  have lip : size (d - w) ≤ (H).d ^ s 630 * size w := by
    have g := (p.projected v).lip (f.rev y) (f.rev x)
    rw [(p.projected v).right y, (p.projected v).right x, sub_sub_sub_comm] at g
    exact g
  have tri := Cart.size_add_le d (-(d - w))
  rw [← sub_eq_add_neg, sub_sub_cancel, Cart.size_neg] at tri
  have hs : (H).d ^ s 630 ≤ 1 / 2 :=
    p.small ((Slot.lt_step _).trans_le (s_step (by decide) (by decide) (by decide)))
  have g : size w ≤ size d + size d := by
    karith [tri, lip, hs * Cart.size_nonneg w]
  have h : High q (size d) := Cart.high_size.mpr high
  exact Cart.high_size.mp ((h.add h).of_abs_le (by
    rw [abs_of_nonneg (Cart.size_nonneg _)]
    exact g.trans (le_abs_self _)))

theorem wide [GenericTheory] (x) (hx : x ∈ zone a.b v) :
    disc (a.pitch / 2) x ⊆ zone a.b v := by
  obtain ⟨t, ht, g⟩ := hx
  intro y hy
  obtain ⟨q, hq, h⟩ := p.back (v := v) (mem_disc.mp hy)
  have h' : High (pace a.b) (hat a.b v y - hat a.b v x) :=
    (p.stage.level_price h).high (p.cuts.pitch.trans_lt (by karith [hq]))
  exact ⟨t, ht, by simpa only [sub_add_sub_cancel] using h'.add g⟩

theorem canvas_step {l : Launch K} {s t : K}
    (shine : 0 < (F).shine l) (h : 0 < (F).canvas (l, s))
    (d : (s ≤ t ∧ (F).hinge (l, t) < 1) ∨ (t ≤ s ∧ 0 < (F).hinge (l, t))) :
    0 < (F).canvas (l, t) := by
  have ap := (p.groom e v).aperture
  obtain ⟨u, w, cu, cw, hu, hw⟩ := ap.switch shine
  rcases d with ⟨le, g⟩ | ⟨le, g⟩
  · have tw : t ≤ w := by
      by_contra! h
      have hg := ap.mono shine h.le
      exact g.not_ge (hw ▸ hg)
    exact (lt_min h (cw.symm ▸ zero_lt_one)).trans_le (ap.between _ le tw)
  · have ut : u ≤ t := by
      by_contra! h
      have hg := ap.mono shine h.le
      exact g.not_ge (hu ▸ hg)
    exact (lt_min (cu.symm ▸ zero_lt_one) h).trans_le (ap.between _ ut le)

theorem hat_canvas (h : 0 < (F).canvas z) :
    hat a.b v ((F).win.pos z) = level (H).ann z.1 :=
  have light : (F).light z = 1 := (p.groom e v).aperture.light h
  p.hat_at (p.visible (.inl (by rw [light]; exact zero_lt_one)))

theorem escorts : a.Escorts v (zone a.b v) := by
  intro e l s t shine c d
  have h : 0 < (a.half e v).canvas (l, s) := (by norm_num : (0 : K) < 1 / 10).trans_le c
  have st := p.canvas_step ((by norm_num : (0 : K) < 1 / 2).trans_le shine) h d
  simp only [zone, Set.mem_ofPred_eq, p.hat_canvas h, p.hat_canvas st]
  exact id

/-- Common static comparison, used both for surveying an overlap
and for refreshing the take in another crop. -/
theorem tip {b : Take} (hb : a.b = b.b) (g : Rerun a b) {x}
    (hx : 2 * max (co a.b a.crop) (co a.b b.crop) ≤ hat a.b v x) :
    a.Tip b v v x := by
  rintro e z hz rfl
  rw [p.hat_at (p.visible hz)] at hx
  apply g v v hz (.inr ?_)
  · rw [hb]
    intro y _
    exact Filter.EventuallyEq.rfl
  · exact le_trans (mul_le_mul_of_nonneg_left
      (max_le_max (le_max_right ..) (le_max_right ..)) (by norm_num)) hx

theorem port : (a.stave 0).port = (spindleKnobs a).port := by
  change (a.half false 0).bare.port = _
  rw [p.lit.bare, p.cut.port]

theorem refresh {b : Take} {Q} (p' : Play b Q) (h : a.Same b) (g : Rerun a b) :
    a.Refresh b := by
  constructor
  · rw [p.port, p'.port, Sync.knob h]
  · intro hb x hx v
    apply p.tip hb g
    have hc : 2 * co a.b .lower ≤ hat a.b v x := by
      apply p.hat_ge x (mul_nonneg (by norm_num) (p.cuts.pos .lower).le)
      karith [p.cuts.pos .lower, p.cuts.d, hx]
    exact le_trans (mul_le_mul_of_nonneg_left
      (max_le (p.cuts.max_cut _) (p.cuts.max_cut _)) (by norm_num)) hc

end Play

/-! ## The year results -/

section
variable [Aperture] [Vista] [Bell] [Rider]
variable [T.Bridge.Outlook] [Geod.RoundTheory] [Margin] [Province.Trust] [Chest]
variable [Fit] [Cash] [Shuttle] [Lining]
variable [AlmanacTables] [Zoom] [Desk] [Calendar]

theorem survey [GenericTheory] {p : Province} (hp : p.OK)
    {a : Take} (ha : a.Valid p) (hf : a.role = .fly)
    (hc : a.crop = .full) (v) :
    a.Surveyed v := by
  let b := {a with crop := .lite}
  have hb : b.Valid p := ⟨ha.plays, ha.event⟩
  have hf' : b.role = .fly := hf
  have same : a.Same b := ⟨rfl, rfl, rfl⟩
  have symm : b.Same a := ⟨rfl, rfl, rfl⟩
  obtain ⟨_, pa⟩ := some_play hp ha hf
  obtain ⟨_, pb⟩ := some_play hp hb hf'
  refine .inr ⟨_, pa.covered, same, pa.wide, ?_, ?_, pa.escorts, pb.escorts⟩
  · intro x hx
    refine pa.tip (b := b) rfl (rerun hp ha hb hf same) ?_
    rw [hc, max_eq_right pa.cuts.lite.le]
    exact pa.zone_low hx
  · intro x hx
    refine pb.tip (b := a) rfl (rerun hp hb ha hf' symm) ?_
    rw [hc, max_eq_left pb.cuts.lite.le]
    exact pb.zone_low hx

theorem score [ArcTheory] : Role.fly.Score where
  live {_} hp {_} hs {a} hf {_} ha := by
    apply Lining.runs hp hs hf ⟨ha.plays, ha.eq, ?_⟩
    refine ha.fees.resolve_right (fun g => g.1 ?_)
    rw [hf]
  refresh {_} hp {_ _} hf h ha hb :=
    let ⟨_, pa⟩ := some_play hp ha hf
    let ⟨_, pb⟩ := some_play hp hb (h.role.symm.trans hf)
    pa.refresh pb h (rerun hp ha hb hf h)
  reprise {_} hp {_} hf ha :=
    let ⟨_, pa⟩ := some_play hp ha hf
    pa.reprise

end

variable [Aperture] [Vista] [Bell] [Rider]
variable [T.Bridge.Outlook] [Geod.RoundTheory] [Margin] [Province.Trust] [Chest]
variable [Fit] [Cash] [Shuttle] [Lining]

public theorem reelEnd [ArcTheory] : ReelEnd where
  score := score
  spin hp ha hf :=
    let ⟨_, pa⟩ := some_play hp ha hf
    pa.spin

public theorem recut [GenericTheory] : Recut where
  survey hp ha := survey hp ha

public theorem encore [ArcTheory] [TapTheory] : Encore where
  play hp ha hf := by
    obtain ⟨_, p⟩ := some_play hp ha hf
    intro e v w t z c hv st st'
    apply TapTheory.tap hp ha v w (Iso.az t z) e e c _ hv
    · simpa [Cue.wing, Cue.flip] using! (p.repaint (.spin t z) w).visible.mp hv
    · simpa [Cue.wing, Cue.flip] using! p.echo hv (.spin t z) w
    · exact fun s hs => p.still_prefix hv st st' t z hs

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Relay.Fly.Gang.cellar
  SmoothBranching.ADS.Ext.Relay.Fly.Gang.reelEnd
  SmoothBranching.ADS.Ext.Relay.Fly.Gang.recut
  SmoothBranching.ADS.Ext.Relay.Fly.Gang.encore

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Gang
