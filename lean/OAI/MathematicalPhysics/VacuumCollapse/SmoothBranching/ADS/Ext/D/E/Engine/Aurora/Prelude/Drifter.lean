module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Prelude
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.AuroraWeatherFlurry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Wx.RatesField
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.ScallopsCove

/-!
# Pocket and yaw movement for the EH calendar

For ADS `dann`. This file handles Cartesian shifts; aperture-width and
pose properties; yaw correction, with lifts even across the aperture
boundary. We work with an extension through the field zone, cutting
off much farther out than the aperture.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Prelude

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KArith

open ZoomCalc T.Glide Place Weather Geo G.Wx
open scoped Classical

variable [Request] [Design] [Forecast] [Zoom]
variable {b : Book} {j : Jar b} {s : Show j}

/-- Geometry during this year. -/
structure Screen (j : Jar b) : Prop extends Dawn j.a where
  geometry : j.Geometry
  wide : j.wide = b.d * c 13.55

abbrev snow (b : Book) : ℝ := b.d * c 13.02
abbrev roof (b : Book) : ℝ := b.yr.nextDialPrices.W

/-- A convenient uniform rate beyond all the slots, for Cartesian shifts. -/
def tiny (j : Jar b) := 10 * j.wide + 2

namespace Screen
variable (h : Screen j) (sound : s.Sound)
include h

theorem top : 10^8*b.d < snow b ∧ 10^8*snow b < j.wide := by
  rw [h.wide]
  constructor <;> eprice [b.yr.pos]

theorem rates :
    0 < b.w ∧
    10^8*b.w < room b ∧
    10^8*room b < dust b ∧
    10^6*dust b < b.halo ∧
    10^6*b.halo < b.blank ∧
    10^6*b.blank < b.band ∧
    10^6*b.band < b.clock ∧
    10^6*b.clock < b.tz ∧
    10^6*b.tz < b.d := by
  have a : 10^6*dust b < b.halo := by eprice [b.yr.pos]
  have c : 10^6*b.halo < b.blank := by eprice [b.yr.pos]
  refine ⟨h.wp, ?_, ?_, a, c, ?_, ?_, ?_, ?_⟩ <;> karith [h.roll]

theorem roof_cost : 10^9*b.w < roof b ∧ 10^8*roof b < b.d := by
  rw [h.width, Book.fare]
  change _ < Depth.W b.yr.x ∧ _ * Depth.W b.yr.x < _
  constructor <;> eprice [b.yr.pos]

theorem climate : Climate b.yr b.ann := by
  refine ⟨_, ?_, h.regular⟩
  rw [h.width, Book.fare]
  eprice [b.yr.pos]

theorem lower (sound : s.Sound) : b.blank ≤ s.time :=
  le_trans (by karith [h.rates]) sound.time.1

theorem upper (sound : s.Sound) : s.x ≤ 0.01*b.d ∧ s.time ≤ 0.01*b.d :=
  ⟨sound.x.2.trans (by karith [h.rates]), sound.time.2.trans (by karith [h.rates])⟩

theorem sky [SkyTheory] : Airspace b.yr b.ann := h.climate.air

theorem shutter_boxlet {p q} (hp : b.Shutter p) (g : b.closeBy p q) : b.Shutter q :=
  Dawn.keep hp (g.1.high (by karith [h.rates])) (g.2.high (by karith [h.rates]))

theorem lit_boxlet {X Y} : b.Boxlet X Y → b.Lit Y := by
  rintro ⟨p, q, hp, -, rfl, g⟩
  exact ⟨_, h.shutter_boxlet hp g, rfl⟩

/-! ### Probes through the field zone -/

omit h in
theorem wx_width {w : Widths} {p} (k : kappa b.yr (p 2) = 2*b.d) :
    (w.scope b).width p = w.pocket b := by
  ext i
  fin_cases i
  · rfl
  · rfl
  · change b.d+w.x+kappa b.yr (p 2)/2 = 2*b.d+w.x
    rw [k]; ring
  · rfl

section
variable [SkyTheory] {w : Widths} {v : K → KV 3} {p : K → KV 4}

theorem wx_field (x : 0 ≤ w.x) (g : Probe b.ann (w.scope b) v p)
    {t} (ht : t ∈ delta) :
    p t 2 ∈ G.Wx.field b.yr ∧ kappa b.yr (p t 2) = kappa b.yr (p 0 2) := by
  have z : p 0 2 ∈ G.Wx.field b.yr := g.zone
  have k := kappa_le b.yr (p 0 2)
  have m : High (kappa b.yr (p 0 2)) (p t 2 - p 0 2) :=
    (g.move ht 2).mono (by
      change _ ≤ b.yr.nextDialPrices.δ+w.x+kappa b.yr (p 0 2)/2
      karith [x, k])
  exact ⟨h.sky.widen z (m.mono (h.sky.le_kappa z)), kappa_congr _ m⟩

theorem chill (x : 0 ≤ w.x) (g : Probe b.ann (w.scope b) v p)
    (lit : ∃ t ∈ delta, b.Lit (b.ann.pocketChart (p t))) :
    (∀ t ∈ delta, b.Shutter (p t)) ∧ Set.MapsTo p delta (box (w.pocket b) (p 0)) := by
  obtain ⟨t, ht, l⟩ := lit
  obtain ⟨z, k⟩ := h.wx_field x g ht
  have s := h.shutter (h.sky.band z) l
  have m := g.move
  rw [wx_width (k.symm.trans (kappa_of_price _ s.depth))] at m
  refine ⟨fun u hu => ?_, m⟩
  have pm : p u ∈ box (w.pocket b) (p t) := by
    rw [box_eq (m ht)]
    exact m hu
  exact Dawn.keep s ((pm 2).mono (le_add_of_nonneg_right x)) ((pm 3).mono (by
    change _ ≤ b.d + w.x; karith [x, h.rates]))

theorem frost : Frost b where
  chill _ wx wt _ _ g lit := by
    obtain ⟨s, m⟩ := h.chill (by karith [wx, h.rates]) g lit
    refine ⟨s, ?_⟩
    intro t ht i
    apply (m ht i).mono
    fin_cases i
    · exact wt
    · exact wt
    · exact add_le_add le_rfl wx
    · exact add_le_add le_rfl wx
  warm _ hs _ _ g lit := h.warm hs g lit
  hazy _ _ hp arc m v :=
    { fair := .const _
      arc := arc
      zone := Dawn.field_zone (h.frost_lit hp (m zero_mem_delta))
      move := by
        rw [wx_width (kappa_of_price _ (h.frost_lit hp (m zero_mem_delta)).depth)]
        intro t ht
        rw [box_eq (show _ ∈ box ((Widths.hazy b).pocket b) _ from m zero_mem_delta)]
        exact m ht }

include sound

theorem daywx (g : Probe b.ann s.day v p) {t} (ht : t ∈ delta) :
    p t 2 ∈ G.Wx.field b.yr :=
  (h.wx_field (w := s.widths) (show 0 ≤ s.x by karith [sound.x.1, h.rates]) g ht).1

omit [SkyTheory] in
theorem daywidth {p} (z : p 2 ∈ G.Wx.field b.yr)
    (i) : 10^7*b.w ≤ s.day.width p i ∧ s.day.width p i ≤ 3*b.d := by
  have lo : roof b ≤ kappa b.yr (p 2) :=
    (le_kappa _).mpr ⟨(Focus.margins h.width h.regular).lower, Focus.field_price z⟩
  have up : kappa b.yr (p 2) ≤ 2*b.d := kappa_le ..
  have time : 10^7*b.w ≤ s.time ∧ s.time ≤ 3*b.d := by
    constructor <;> karith [h.rates, h.lower sound, h.upper sound]
  fin_cases i
  · exact time
  · exact time
  · change _ ≤ b.d+s.x+kappa b.yr (p 2)/2 ∧ _
    change _ ∧ b.d+s.x+kappa b.yr (p 2)/2 ≤ _
    constructor <;> karith [lo, up, h.roof_cost, h.rates, sound.x.1, h.upper sound]
  · change _ ≤ b.d+s.x ∧ b.d+s.x ≤ _
    constructor <;> karith [h.rates, sound.x.1, h.upper sound]

omit [SkyTheory] in
theorem daysmall (g : Probe b.ann s.day v p) :
    Set.MapsTo p delta (disc (10^7*b.w) (p 0)) :=
  fun _ ht => high_pi_iff.mpr fun i => (g.move ht i).mono (h.daywidth sound g.zone i).1

theorem dayspace [ArcTheory] (g : Probe b.ann s.day v p) :
    let x := b.ann.pocketChart ∘ p
    Arc x ∧ Set.MapsTo x delta (disc (10^6*b.w) (x 0)) := by
  have m := h.daysmall sound g
  have q := h.sky.band g.zone
  have a := Spring.chart h.regular
  have w : 3*b.w ≤ 10^7*b.w := by karith [h.wp]
  exact ⟨a.hol _ q g.arc (fun _ ht => High.mono (m ht) w),
    fun _ ht => (a.high_diff q (m ht) w).mono (by karith [h.wp])⟩

theorem porch [ArcTheory] : s.Porch where
  arc := by
    rintro d ⟨v, ξ, p, g, -, -, e⟩ -
    obtain ⟨a, m⟩ := h.dayspace sound g
    refine ⟨(g.fair.arc.pair a).congr (fun t ht => Prod.ext (e t ht).1.symm (e t ht).2.1.symm),
      ?_⟩
    intro t ht
    dsimp
    rw [(e t ht).1, (e t ht).2.1, (e _ zero_mem_delta).1, (e _ zero_mem_delta).2.1]
    refine High.pair ?_ (m ht)
    have le : 10^6*b.w ≤ s.time + -(2*b.w) + 0 := by karith [h.lower sound, h.rates]
    apply high_pi_iff.mpr
    intro i
    fin_cases i
    · have l := (((g.fair.time ht).mul_price (Spring.unit h.regular).val).mul_price
        (Spring.red h.regular).price).mono le
      rwa [div_mul_cancel₀ _ h.regular.pocketUnit_pos.ne',
        div_mul_cancel₀ _ h.regular.red_pos.ne'] at l
    · have l := (((g.fair.axis ht id).mul_price (Spring.unit h.regular).val).mul_price
        (by simpa using Spring.three.inv.price : Price 0 (3:K)⁻¹)).mono le
      rwa [div_mul_cancel₀ _ h.regular.pocketUnit_pos.ne', mul_inv_cancel_right₀ (by norm_num)] at l
    · exact (g.fair.pass ht).mono (show _ ≤ s.time by karith [le, h.wp])
end

end Screen

/-! ### Small Cartesian shifts -/

def nudge (b : Book) (p u : KV 4) := Spring.patch b.ann (p, u)

def Shallow (b : Book) (p : KV 4) := High (200*b.w) (p 2)

/-- The shift in pocket coordinates and its image. -/
structure Nudged (b : Book) (p u : KV 4) (r : ℝ) : Prop where
  shallow : Shallow b (nudge b p u)
  chart : b.ann.pocketChart (nudge b p u) = b.ann.pocketChart p + u
  close : High (r - 3*b.w) (nudge b p u - p)

namespace Screen
variable (h : Screen j) (sound : s.Sound)
variable {p q u : KV 4} {r : ℝ}
include h

theorem ocean (hp : Shallow b p) : High b.w (p 2) := High.mono hp (by karith [h.wp])

theorem bay (hp : Shallow b p) : p ∈ b.ann.pocketBand :=
  Cove.band h.regular (h.ocean hp)

theorem shelf (hp : p 2 ∈ G.Wx.field b.yr) : Shallow b p :=
  (Focus.field_price hp).high (by
    change _ < roof b; karith [h.roof_cost, h.wp])

theorem shore (hp : b.Shutter p) : Shallow b p := h.shelf (Dawn.field_zone hp)

variable [ArcTheory]

theorem nudged (hp : Shallow b p) (hu : High r u) (hr : 300*b.w ≤ r) :
    Nudged b p u r := by
  obtain ⟨_, c, k⟩ := Spring.patch_lifts h.regular (h.ocean hp) hu (by karith [hr, h.wp])
  refine ⟨?_, c, k⟩
  show High _ _
  rw [← sub_add_cancel (nudge b p u 2) (p 2)]
  exact ((k.apply 2).mono (by karith [hr, h.wp])).add hp

theorem nudge_arc {y v} (hp : Shallow b p)
    (ay : Arc y) (my : Set.MapsTo y delta (disc (6*b.w) p))
    (av : Arc v) (mv : ∀ t ∈ delta, High (6*b.w) (v t)) :
    Arc (fun t => nudge b (y t) (v t)) := by
  refine (Spring.patch_rate h.regular).hol (p, 0) ⟨h.bay hp, rfl⟩ (ay.pair av) ?_
  intro t ht
  refine High.pair (my ht) ?_
  rw [sub_zero]
  exact mv t ht

theorem nudge_shutter (hp : b.Shutter p) (hu : High r u) (hr : 2.15*b.d ≤ r) :
    Nudged b p u r ∧ b.Shutter (nudge b p u) := by
  have n := h.nudged (h.shore hp) hu (by karith [hr, h.rates])
  exact ⟨n, Dawn.keep hp ((n.close.apply 2).mono (by karith [hr, h.rates]))
    ((n.close.apply 3).mono (by karith [hr, h.rates]))⟩

theorem light {X Y} (l : b.Lit X) (k : High (2.15*b.d) (Y-X)) : b.Lit Y := by
  obtain ⟨p, hp, rfl⟩ := l
  obtain ⟨n, t⟩ := h.nudge_shutter hp k le_rfl
  exact ⟨_, t, by simpa using n.chart⟩

theorem light_iff (hu : High (2.15*b.d) u) (X) : b.Lit X ↔ b.Lit (X+u) := by
  have k : High (2.15*b.d) (X+u-X) := by simpa using hu
  exact ⟨fun l => h.light l k, fun l => h.light l k.sub_symm⟩

theorem nudge_lift (hu : High (300*b.w) u) :
    LiftsOn (fun p => nudge b p u) {p | Shallow b p} := by
  let P := {p | Shallow b p}
  have r := Spring.pocket h.regular
  have a := r.lifts.mono (Set.subset_univ P)
  have c := (Spring.chart h.regular).lifts.mono (show P ⊆ _ from fun _ => h.bay)
  refine (h.regular.unchart_reg.lifts.comp
    (((a.apply 1).pair (a.apply 3)).pair (c.add (.const u))) ?_).post
      (Spring.unpocket h.regular).lifts
  intro p hp
  have n := h.nudged hp hu le_rfl
  have d := (r.high_diff trivial n.close (by karith [h.wp])).mono (show 0 ≤ _ by karith [h.wp])
  have x (i) : |b.ann.pocket (nudge b p u) i - b.ann.pocket p i| < 2 :=
    (d.apply i).abs_lt_mon.trans (by norm_num)
  exact ⟨b.ann.pocket (nudge b p u), h.bay n.shallow, x 1, x 3, n.chart⟩

theorem nudge_wx [SkyTheory] (hp : p 2 ∈ G.Wx.field b.yr) (hu : High (10*b.d) u) :
    nudge b p u 2 ∈ G.Wx.field b.yr ∧
    kappa b.yr (nudge b p u 2) = kappa b.yr (p 2) := by
  have n := h.nudged (h.shelf hp) hu (by karith [h.rates])
  have k : High (kappa b.yr (p 2)) (nudge b p u 2 - p 2) :=
    (n.close.apply 2).mono ((kappa_le _ _).trans (by change 2*b.d ≤ _; karith [h.rates]))
  exact ⟨h.sky.widen hp (k.mono (h.sky.le_kappa hp)), kappa_congr _ k⟩

include sound in
theorem nudge_day [SkyTheory] {p v} (g : Probe b.ann s.day v p) (u)
    (a : Arc u) (hu : ∀ t ∈ delta, High (10*b.d) (u t)) :
    Probe b.ann s.day v (fun t => nudge b (p t) (u t)) ∧
    ∀ t ∈ delta, Nudged b (p t) (u t) (10*b.d) := by
  have n t ht := h.nudged (h.shelf (h.daywx sound g ht)) (hu t ht) (by karith [h.rates])
  obtain ⟨z, k⟩ := h.nudge_wx g.zone (hu _ zero_mem_delta)
  have arc := h.nudge_arc (h.shelf g.zone) g.arc
    (fun _ ht => High.mono (h.daysmall sound g ht) (by karith [h.wp]))
    a (fun t ht => (hu t ht).mono (by karith [h.rates]))
  refine ⟨⟨g.fair, arc, z, ?_⟩, n⟩
  have w : s.day.width (nudge b (p 0) (u 0)) = s.day.width (p 0) := by
    have r : s.day.radial (nudge b (p 0) (u 0) 2) = s.day.radial (p 0 2) :=
      congrArg (· / 2) k
    rw [Scope.width, Scope.width, r]
  rw [w]
  have mem (t) (ht : t ∈ delta) : nudge b (p t) (u t) ∈ box (s.day.width (p 0)) (p 0) := by
    rw [← box_eq (g.move ht)]
    exact fun i => ((n t ht).close.apply i).mono
      ((h.daywidth sound g.zone i).2.trans (by karith [h.rates]))
  rw [box_eq (mem _ zero_mem_delta)]
  exact fun t => mem t

/-! ### Sky motion -/

omit h [ArcTheory] in
theorem fly_peer (b : Book) v p : Peer b.ann (b.fly v p) p := .of_slide ..

omit h [ArcTheory] in
theorem fly_arc (b : Book) {p v} (pa : Arc p) (va : Arc v) :
    Arc (fun t => b.fly (v t) (p t)) := by
  simp only [Book.fly, slide, div_eq_mul_inv]
  refine pa.add (arc_pi_iff.mpr ?_)
  intro i
  fin_cases i
  · exact ((va.apply 0).mul (.const _)).mul (.const _)
  · exact ((va.apply 1).mul (.const _)).mul (.const _)
  · exact Arc.const 0
  · exact Arc.const 0

omit [ArcTheory] in
theorem fly_chart (hp : p ∈ b.ann.pocketBand) (v) :
    b.ann.pocketChart (b.fly v p) = flight v (b.ann.pocketChart p) := by
  rw [Book.fly, Spring.slide_chart h.regular hp, Geo.wheel,
    div_mul_cancel₀ _ h.regular.pocketUnit_pos.ne',
    div_mul_cancel₀ _ h.regular.red_pos.ne', div_mul_cancel₀ _ h.regular.pocketUnit_pos.ne',
    mul_div_cancel_right₀ _ (by norm_num), Rotate.Iso.pos_az]
  ext i
  fin_cases i <;> rfl

omit [ArcTheory] in
theorem fly_shutter (hp : b.Shutter p) (v) : b.Shutter (b.fly v p) :=
  h.peer hp (fly_peer ..)

omit [ArcTheory] in
theorem fly_width {x : KV 3} (hx : High r x) :
    High (r-2*b.w) (x 0/b.ann.red/b.ann.pocketUnit) ∧
    High (r-2*b.w) (x 1*3/b.ann.pocketUnit) := by
  constructor
  · simpa using ((hx.apply 0).div (Spring.red h.regular).low).div (Spring.low_unit h.regular)
  · simpa using ((hx.apply 1).mul_price Spring.three.price).div (Spring.low_unit h.regular)

omit [ArcTheory] in
theorem fly_high {v v'} (qk : High (r-2*b.w) (q-p)) (vk : High r (v'-v)) :
    High (r-2*b.w) (b.fly v' q - b.fly v p) := by
  obtain ⟨t, z⟩ := h.fly_width vk
  unfold Book.fly slide
  rw [add_sub_add_comm]
  refine qk.add (high_pi_iff.mpr fun i => ?_)
  fin_cases i
  · simpa only [Pi.sub_apply, sub_div] using! t
  · simpa only [Pi.sub_apply, sub_mul, sub_div] using! z
  · exact High.zero.sub High.zero
  · exact High.zero.sub High.zero

omit [ArcTheory] in
theorem chi_arc {q} (a : Arc q)
    (m : Set.MapsTo q delta (disc (100*b.w) p)) :
    Arc (fun t => j.a.lamp.χ (q t)) :=
  (Arc.const _).mul (h.field.clear.hol _ a m)

theorem chi_width (hp : Shallow b p) (hk : High (r-10*b.w) (q-p))
    (hr : 200*b.w ≤ r) :
    High (r-5*b.d) (j.a.lamp.χ q - j.a.lamp.χ p) := by
  have a := h.field.clear
  have d : High (100*b.w) (p 2) := High.mono hp (by karith [h.wp])
  have k := ((a.hol p).sub (.const (j.a.lamp.C p))).high_sub_disc
    (fun z hz => (a.shift d z hz).price)
    (hk.mono (by karith [hr, h.wp])) mem_disc_self hk
  rw [sub_self, sub_zero] at k
  rw [Lamp.χ, Lamp.χ, ← mul_sub]
  exact (h.M.price.mul_high k).mono (by karith [h.rates])

/-- The continuous pulse parameter in a pocket. -/
def pulse (j : Jar b) (p) (d : SeatPoint) :=
  d.2.1 + j.a.lamp.χ (b.fly d.1 p)

variable {d d' : SeatPoint}

omit [ArcTheory] in
theorem pulse_int (hp : b.Shutter p) (e : b.ann.pocketChart p = d.2.2) :
    IntK (d.2.1 + j.yaw d.1 d.2.2 - pulse j p d) := by
  rw [pulse, add_sub_add_left_eq_sub, ← e]
  exact h.yaw hp _

theorem pulse_move (hp : b.Shutter p) (e : b.ann.pocketChart p = d.2.2)
    (k : High r (d'-d)) (kr : 10*b.d ≤ r) :
    let q := nudge b p (d'.2.2-d.2.2)
    b.Shutter q ∧ b.ann.pocketChart q = d'.2.2 ∧
    High (r-10*b.w) (b.fly d'.1 q - b.fly d.1 p) ∧
    High (r-5*b.d) (pulse j q d' - pulse j p d) := by
  intro q
  have u : High r (d'.2.2-d.2.2) := k.snd.snd
  obtain ⟨n, t⟩ := h.nudge_shutter hp u (by karith [kr, h.dp])
  have f : High (r-10*b.w) (b.fly d'.1 q - b.fly d.1 p) :=
    (h.fly_high (r := r-5*b.w) (n.close.mono (by karith [h.wp]))
      (k.fst.mono (by karith [h.wp]))).mono (by karith [h.wp])
  refine ⟨t, by simpa [e] using n.chart, f, ?_⟩
  rw [pulse, pulse, add_sub_add_comm]
  exact (k.snd.fst.mono (by karith [h.dp])).add
    (h.chi_width (h.shore (h.fly_shutter hp _)) f (by karith [kr, h.rates]))

omit [ArcTheory] in
include sound in
theorem fair {v} (a : Arc v) (m : Set.MapsTo v delta (disc (10*b.d) (v 0))) :
    Fair b.ann s.day.toGauge v where
  arc := a
  time ht := (h.fly_width (m ht)).1.mono (show s.time ≤ _ by karith [h.upper sound, h.rates])
  axis ht _ := (h.fly_width (m ht)).2.mono (show s.time ≤ _ by karith [h.upper sound, h.rates])
  pass ht := (High.apply (m ht) 2).mono (show s.time ≤ _ by karith [h.upper sound, h.rates])

include sound in
theorem tiny_pose [SkyTheory] (l : b.Lit d.2.2) {f} (a : Arc f)
    (m : Set.MapsTo f delta (disc (10*b.d) d)) : s.ZoomPose s.day f := by
  obtain ⟨p, hp, e⟩ := l
  let v t := (f t).1
  let q t := nudge b p ((f t).2.2 - d.2.2)
  have F := h.fair sound a.fst (fun t ht =>
    High.fst (show f t ∈ disc (10*b.d) (f 0) by
      rw [disc_eq (m zero_mem_delta)]
      exact m ht))
  have g : Probe b.ann s.day v q :=
    (h.nudge_day sound (F.probe_const (Dawn.field_zone hp)) _ (a.snd.snd.sub (.const d.2.2))
      (fun t ht => (High.snd (m ht)).snd)).1
  have k t (ht : t ∈ delta) := h.pulse_move hp e (m ht) le_rfl
  have c := h.chi_arc (fly_arc b g.arc a.fst) (fun t ht =>
    (k t ht).2.2.1.mono (by karith [h.rates]))
  refine ⟨v, fun t => pulse j (q t) (f t), q, g, a.snd.fst.add c, ?_, ?_⟩
  · have K (t) (ht : t ∈ delta) : pulse j (q t) (f t) ∈ disc s.x (pulse j p d) :=
      (k t ht).2.2.2.mono (by karith [h.upper sound, h.dp])
    rw [disc_eq (K _ zero_mem_delta)]
    exact fun t => K t
  · intro t ht
    obtain ⟨s, e, -⟩ := k t ht
    refine ⟨rfl, e.symm, ?_⟩
    rw [sub_sub_eq_add_sub]
    exact h.pulse_int s e

end Screen

/-! ### Descent through a broad cutoff -/

def flood (b : Book) : KV 4 → K := radialCutZ (1000*b.w) ∘ b.ann.level

def cove (b : Book) (x) := Classical.epsilon fun p =>
  Shallow b p ∧ b.ann.pocketChart p = x

namespace Screen
variable (h : Screen j)
include h
variable {p q x u : KV 4}

theorem flood_lit (l : b.Lit x) : flood b x = 1 := by
  have k := (Focus.margins h.width h.regular).lit_level l
  exact radialCutZ_one (k.high (by karith [h.rates]))

theorem cove_shallow (k : Price (500*b.w) (b.ann.level x)) :
    Shallow b (cove b x) ∧ b.ann.pocketChart (cove b x) = x := by
  apply Classical.epsilon_spec (p := fun p => Shallow b p ∧ b.ann.pocketChart p = x)
  obtain ⟨p, hp, e⟩ := Door.exists_pocket h.regular
    (Cove.tube h.regular (k.high (by karith [h.wp])))
  rw [← e, Cove.level h.regular hp] at k
  exact ⟨_, k.high (by karith [h.wp]), e⟩

theorem cove_flood (f : flood b x ≠ 0) :
    Shallow b (cove b x) ∧ b.ann.pocketChart (cove b x) = x :=
  h.cove_shallow ((radialCutZ_support f).mono (by karith [h.wp]))

theorem level_lift : Lifts b.ann.level :=
  (LiftsOn.const _).mul (h.regular.pitch_lifts.sub (.const _))

theorem flood_lift : Lifts (flood b) :=
  h.level_lift.post (lifts_radialCutZ _)

/-- To lift a function constant outside a broad depth region, lift it
in pocket coordinates. The internal reader need not choose a particular
sheet. -/
theorem down [Locate] [ArcTheory] {A R B S : Type} [Reps A R] [Reps B S]
    {U : Set A} {X : A → KV 4} {f : A → B}
    (Xl : LiftsOn X U) (g : B) (F : A × KV 4 → B)
    (vanish : ∀ z ∈ U, flood b (X z) = 0 → f z = g)
    (lift : LiftsOn F (U ×ˢ {p | Shallow b p}))
    (at_p : ∀ z ∈ U, ∀ p, Shallow b p → b.ann.pocketChart p = X z → f z = F (z, p)) :
    LiftsOn f U := by
  let big z := radialCutZ (500*b.w) (b.ann.level (X z))
  have l : LiftsOn big U := (Xl.post h.level_lift).post (lifts_radialCutZ _)
  refine LiftsOn.glue₂ (.ne l (.const 0)) (.ne l (.const 1)) ?_ ?_ ?_
  · intro z _
    by_cases k : big z = 0
    · right; rw [k]; norm_num
    · left; exact k
  · obtain ⟨m, hm⟩ := lift
    obtain ⟨v, hv⟩ := Xl
    obtain ⟨r, hr⟩ := h.regular.toRegular.exists_reader
    obtain ⟨s, hs⟩ := (Spring.unpocket h.regular).lifts
    refine ⟨fun z => m (z, s (r (v z))), ?_⟩
    intro z hz zr rd
    have k := radialCutZ_support hz.2
    obtain ⟨q, hq, e, d⟩ := hr (X z) (Cove.tube h.regular (k.high (by karith [h.wp]))) (hv hz.1 rd)
    have u : Shallow b (b.ann.unpocket q) := by
      rw [Ann.level, ← e, h.regular.pitch_chart hq] at k
      exact k.high (by karith [h.wp])
    rw [at_p z hz.1 _ u (by simp [Ann.pocketChart, h.regular.pocket_unpocket, e])]
    exact @hm (z, b.ann.unpocket q) ⟨hz.1, u⟩ _ (rd.pair (hs trivial d))
  · refine (LiftsOn.const g).congr fun z hz => (vanish z hz.1 ?_).symm
    by_contra k
    exact hz.2 (radialCutZ_one ((radialCutZ_support k).high (by karith [h.wp])))

/-! ### Deck compatibility -/

theorem chi_deck (hp : Shallow b p) (hq : Shallow b q)
    (e : b.ann.pocketChart q = b.ann.pocketChart p) :
    IntK (j.a.lamp.χ q - j.a.lamp.χ p) := by
  have peer := Peer.of_chart h.regular (h.bay hq) (h.bay hp) e
  have t : q 0 = p 0 :=
    mul_right_cancel₀ h.regular.pocketUnit_pos.ne' (mul_right_cancel₀ h.regular.red_pos.ne'
      (sub_eq_zero.mp (((h.regular.chart_eq (h.bay hq) (h.bay hp)).mp e).1)))
  have s : q = slide 0 (q 1 - p 1) (p + Pi.single 3 (b.ann.a * ((q 3 - p 3) / b.ann.a))) := by
    ext i
    fin_cases i <;> simp [slide, mul_div_cancel₀ _ h.regular.a.pos.ne', peer.depth, t]
  rw [s, Lamp.χ, h.field.clear.slide_eq, add_zero]
  exact h.field.clear.period _ peer.turn

theorem chi_slide (v) :
    j.a.lamp.χ (b.fly v p) = j.a.lamp.χ p +
      j.a.lamp.M * (v 0 / b.ann.red / b.ann.pocketUnit) := by
  rw [Lamp.χ, Lamp.χ, Book.fly, h.field.clear.slide_eq, mul_add]

theorem chi_sub (v) :
    j.a.lamp.χ (b.fly v p) - j.a.lamp.χ (b.fly v q) = j.a.lamp.χ p - j.a.lamp.χ q := by
  rw [h.chi_slide, h.chi_slide, add_sub_add_right_eq_sub]

theorem chi_lift : Lifts j.a.lamp.χ := (LiftsOn.const _).mul h.field.clear.lifts

theorem yaw_lift [Locate] [ArcTheory] :
    ∃ F : Air × KV 4 × K → KC, LiftsOn F {p | IntK p.2.2} ∧
      ∀ a x η, IntK η → (η = 0 ∨ b.Lit x) → F (a, x, η) = KC.wave (-η * j.yaw a x) := by
  let F (z : Air × KV 4 × K) (p : KV 4) :=
    1 + flood b z.2.1 • (KC.wave (-z.2.2 * j.a.lamp.χ (b.fly z.1 p)) - 1)
  refine ⟨fun z => F z (cove b z.2.1), ?_, ?_⟩
  · refine h.down LiftsOn.id.snd.fst 1 (Function.uncurry F) (fun z _ e => by simp [F, e]) ?_ ?_
    · refine (LiftsOn.const _).add ((LiftsOn.id.fst.snd.fst.post h.flood_lift).smul
        ((LiftsOn.id.fst.snd.snd.neg.mul ?_).wave.sub (.const _)))
      simp only [h.chi_slide, div_eq_mul_inv]
      exact (LiftsOn.id.snd.post h.chi_lift).add ((LiftsOn.const _).mul
        (((LiftsOn.id.fst.fst.apply 0).mul (.const _)).mul (.const _)))
    · intro z hz p hp e
      change IntK _ at hz
      unfold Function.uncurry F
      by_cases f : flood b z.2.1 = 0
      · simp [f]
      obtain ⟨s, g⟩ := h.cove_flood f
      suffices KC.wave (-z.2.2 * j.a.lamp.χ (b.fly z.1 (cove b z.2.1))) =
          KC.wave (-z.2.2 * j.a.lamp.χ (b.fly z.1 p)) by rw [this]
      rw [KC.wave_eq_wave_iff, ← mul_sub, h.chi_sub]
      exact hz.neg.mul (h.chi_deck hp s (g.trans e.symm))
  · rintro a x η hi (rfl|l)
    · simp [F]
    have f := h.flood_lit l
    obtain ⟨s, e⟩ := h.cove_flood (show flood b x ≠ 0 by rw [f]; exact one_ne_zero)
    have p := h.shutter (h.bay s) (by rwa [e])
    simp only [F, f, one_smul, add_sub_cancel]
    symm
    rw [KC.wave_eq_wave_iff, ← mul_sub]
    exact hi.neg.mul (by simpa only [e] using h.yaw p a)

end Screen

/-! ### A small shift of angle -/

omit [Request] [Design] [Forecast] in
theorem int_tiny {x} (hi : IntK x) (hx : |x| < 1) : x = 0 := by
  obtain ⟨l, r⟩ := abs_lt.mp hx
  rcases lt_trichotomy x 0 with k|k|k
  · karith [l, hi.add_one_le .zero k]
  · exact k
  · karith [r, IntK.zero.add_one_le hi k]

omit [Request] [Design] [Forecast] in
theorem int_zero {x} (hi : IntK x) (hx : High 0 x) : x = 0 :=
  int_tiny hi (by simpa using hx.abs_lt_mon)

def tone (j : Jar b) (u p) := j.a.lamp.χ (nudge b p u) - j.a.lamp.χ p

/-- Yaw adjustment at a point in space (no sky dependence). -/
def jitter (j : Jar b) (u) (x) := flood b x * tone j u (cove b x)

namespace Screen
variable (h : Screen j) {p q x u : KV 4} (hu : Price (tiny j) u)
include h hu

theorem tinier : High (2*j.wide+1) u := hu.high (by unfold tiny; karith [h.top, h.dp])

theorem tiny_high : High (100*b.d) u := (h.tinier hu).mono (by karith [h.top, h.dp])

variable [ArcTheory]

theorem tiny_nudge (hp : Shallow b p) : Nudged b p u (2*j.wide+1) :=
  h.nudged hp (h.tinier hu) (by karith [h.top, h.rates])

theorem tone_small (hp : Shallow b p) : High (j.wide+1) (tone j u p) :=
  (h.chi_width (r := 2*j.wide+1) hp
    ((h.tiny_nudge hu hp).close.mono (by karith [h.wp]))
    (by karith [h.top, h.rates])).mono (by karith [h.top, h.dp])

theorem tone_deck (hp : Shallow b p) (hq : Shallow b q)
    (e : b.ann.pocketChart q = b.ann.pocketChart p) :
    tone j u q = tone j u p := by
  have a := h.tiny_nudge hu hp
  have c := h.tiny_nudge hu hq
  apply sub_eq_zero.mp
  refine int_zero ?_ (((h.tone_small hu hq).sub (h.tone_small hu hp)).mono
    (by karith [h.top, h.dp]))
  rw [tone, tone, sub_sub_sub_comm]
  exact (h.chi_deck a.shallow c.shallow (by rw [a.chart, c.chart, e])).sub (h.chi_deck hp hq e)

theorem jitter_price (x) : Price (j.wide+1) (jitter j u x) := by
  unfold jitter
  by_cases f : flood b x = 0
  · rw [f, zero_mul]; exact .zero
  simpa using! (price_radialCutZ _ _).mul (h.tone_small hu (h.cove_flood f).1).price

theorem jitter_at (hp : Shallow b p) (e : b.ann.pocketChart p = x) :
    jitter j u x = flood b x * tone j u p := by
  unfold jitter
  by_cases f : flood b x = 0
  · rw [f, zero_mul, zero_mul]
  obtain ⟨s, t⟩ := h.cove_flood f
  rw [h.tone_deck hu hp s (t.trans e.symm)]

theorem jitter_lift [Locate] : Lifts (jitter j u) := by
  refine h.down .id 0 (fun z => flood b z.1 * tone j u z.2)
    (fun x _ f => by rw [jitter, f, zero_mul]) ?_ (fun _ _ _ hp => h.jitter_at hu hp)
  exact (LiftsOn.id.fst.post h.flood_lift).mul
    (((h.nudge_lift ((h.tiny_high hu).mono (by karith [h.rates]))).comp LiftsOn.id.snd
      (fun _ hz => hz.2)).post h.chi_lift |>.sub (LiftsOn.id.snd.post h.chi_lift))

theorem jitter_yaw (l : b.Lit x) (v) :
    IntK (j.yaw v (x+u) - j.yaw v x - jitter j u x) := by
  have f := h.flood_lit l
  obtain ⟨p, hp, rfl⟩ := l
  obtain ⟨n, t⟩ := h.nudge_shutter hp (h.tiny_high hu) (by karith [h.dp])
  rw [h.jitter_at hu (h.shore hp) rfl, f, one_mul, tone,
    ← h.chi_sub v, sub_sub_sub_comm, ← n.chart]
  exact (h.yaw t v).sub (h.yaw hp v)

theorem jitter_arc [ElemTheory] {z : K → KV 4} (a : Arc z)
    (m : Set.MapsTo z delta (disc (10^5*b.w) x)) :
    Arc (fun t => jitter j u (z t)) := by
  by_cases k : ∃ t ∈ delta, flood b (z t) ≠ 0
  swap
  · push Not at k
    exact (Arc.const 0).congr (fun t ht => by rw [jitter, k t ht, zero_mul])
  obtain ⟨t, ht, f⟩ := k
  let p := cove b (z t)
  obtain ⟨hp, e⟩ : Shallow b p ∧ b.ann.pocketChart p = z t := h.cove_flood f
  let q w := nudge b p (z w - z t)
  rw [← disc_eq (m ht)] at m
  have n (w) (hw : w ∈ delta) := h.nudged hp (m hw) (by karith [h.wp])
  have cart (w) (hw : w ∈ delta) : b.ann.pocketChart (q w) = z w := by
    simpa [e] using (n w hw).chart
  have qa : Arc q := h.nudge_arc hp (.const p) (fun _ _ => mem_disc_self)
    (a.sub (.const _)) (fun w hw => High.mono (m hw) (by karith [h.wp]))
  have fa : Arc (fun w => flood b (z w)) := by
    refine (hol_radialCutZ (1000*b.w) (p 2) (qa.apply 2) (fun w hw =>
      ((n w hw).close.apply 2).mono (by karith [h.wp]))).congr (fun w hw => ?_)
    rw [flood, Function.comp_apply, ← cart w hw, Cove.level h.regular
      (h.bay (p := q w) (n w hw).shallow)]
  have a₁ := h.chi_arc qa (fun w hw => (n w hw).close.mono (by karith [h.wp]))
  have bu := h.nudge_arc hp qa (fun w hw => (n w hw).close.mono (by karith [h.wp]))
    (.const u) (fun _ _ => (h.tiny_high hu).mono (by karith [h.rates]))
  have a₂ : Arc (fun w => j.a.lamp.χ (nudge b (q w) u)) := by
    refine h.chi_arc (p := p) bu ?_
    intro w hw
    have s := h.tiny_nudge hu (n w hw).shallow
    show High _ _
    rw [← sub_add_sub_cancel _ (q w)]
    exact (s.close.mono (by karith [h.top, h.rates])).add
      ((n w hw).close.mono (by karith [h.wp]))
  exact (fa.mul (a₂.sub a₁)).congr (fun w hw =>
    (h.jitter_at hu (n w hw).shallow (cart w hw)).symm)

theorem jitter_test [Locate] [SkyTheory] [ElemTheory] :
    Test b.ann (warm b.yr) (fun _ => jitter j u) :=
  h.climate.warm_of_uniform
    ⟨h.jitter_lift hu, fun _ _ a m => h.jitter_arc hu a (fun _ ht =>
      High.mono (m ht) (by change _ ≤ _ * roof b; karith [h.roof_cost, h.wp]))⟩

theorem jitter_exists [Locate] [SkyTheory] [ElemTheory] : j.Jitter u := by
  refine ⟨fun z => jitter j u z.2, ⟨LiftsOn.id.snd.post (h.jitter_lift hu), ?_⟩,
    h.jitter_test hu, price_pi_iff.mpr (fun _ => h.jitter_price hu _),
    fun a _ l => h.jitter_yaw hu l a⟩
  intro z q a m
  exact h.jitter_arc hu a.snd (fun _ ht =>
    (High.snd (m ht)).mono (by karith [h.rates, h.top]))

omit hu in
theorem lens [Locate] [SkyTheory] [ElemTheory] : Lens j where
  geometry := h.geometry
  wide := fun _ _ => h.light
  boxlet := fun _ _ => h.lit_boxlet
  yaw := h.yaw_lift
  jitter := ⟨tiny j, fun _ u => h.jitter_exists u⟩

theorem tiny_light (X) : b.Lit X ↔ b.Lit (X + u) :=
  h.light_iff ((h.tiny_high hu).mono (by karith [h.dp])) _

/-! ### Taking day poses through a Cartesian shift -/

theorem shift_pose [SkyTheory] [ElemTheory] (sound : s.Sound) {d}
    (pose : s.ZoomPose s.day d) :
    s.ZoomPose s.day (fun t => PixelSite.slide u (d t)) := by
  obtain ⟨v, ξ, p, g, a, m, e⟩ := pose
  obtain ⟨g', n⟩ := h.nudge_day sound g _ (.const u)
    (fun _ _ => (h.tiny_high hu).mono (by karith [h.dp]))
  have chart t (ht : t ∈ delta) :
      (d t).2.2 + u = b.ann.pocketChart (nudge b (p t) u) := by
    rw [(n t ht).chart, (e t ht).2.1]
  by_cases k : ∃ t ∈ delta, b.Lit (b.ann.pocketChart (p t))
  swap
  · push Not at k
    refine ⟨_, _, _, g', a, m, fun t ht => ⟨(e t ht).1, chart t ht, ?_⟩⟩
    have l : ¬ b.Lit (d t).2.2 := by rw [(e t ht).2.1]; exact k t ht
    have l' := mt (h.tiny_light hu _).mpr l
    obtain ⟨-, -, w⟩ := e t ht
    dsimp only [PixelSite.slide]
    rw [Jar.yaw, ite_eq_right l']
    rwa [Jar.yaw, ite_eq_right l] at w
  obtain ⟨l, -⟩ := h.chill (w := s.widths) (show 0 ≤ s.x by karith [sound.x.1, h.rates]) g k
  obtain ⟨za, zm⟩ := h.dayspace sound g
  have fa := h.jitter_arc hu za (fun _ ht => High.mono (zm ht) (by karith [h.wp]))
  refine ⟨_, _, _, g', a.add fa, ?_, fun t ht => ⟨(e t ht).1, chart t ht, ?_⟩⟩
  · intro t ht
    show High _ _
    rw [add_sub_add_comm]
    exact High.add (m ht) (((h.jitter_price hu _).sub (h.jitter_price hu _)).high
      (by karith [h.top, h.dp, h.upper sound]))
  · have lt : b.Lit (d t).2.2 := ⟨_, l t ht, (e t ht).2.1.symm⟩
    dsimp only [PixelSite.slide, Function.comp_apply]
    rw [← (e t ht).2.1]
    convert (e t ht).2.2.add (h.jitter_yaw hu lt (d t).1) using 1
    abel

end Screen

/-! ### Boundary of the calendar -/

omit [Request] [Design] [Forecast] in
private theorem offset {x y : K} (k : max (x-0.45) 0 ≺ₖ 1) (e : High 0 (y-x)) :
    max (y-0.45) 0 ≺ₖ 1 := by
  have l : y-x ≺ₖ 1 := by simpa using (high_iff_kstrict.mp e).down
  refine KBound.trans_strict (.of_le (le_max_right ..) ?_) (k.add l.abs)
  refine max_le ?_ (add_nonneg (le_max_right ..) (abs_nonneg _))
  karith [le_max_left (x-0.45) 0, le_abs_self (y-x)]

namespace Screen
variable (h : Screen j)
include h

theorem stretch : ExactPrice 0 j.a.stretch :=
  ⟨h.field.stretch, ExactPrice.one.low.of_abs_le h.field.long.lt.le⟩

theorem open_level {X Y} (k : High (2*b.d) (b.ann.level Y - b.ann.level X)) :
    s.Open X ↔ s.Open Y := by
  have d : ExactPrice b.d b.δ := .mon _
  have e : High 0 (j.a.toFieldData.day b (b.ann.level Y) -
      j.a.toFieldData.day b (b.ann.level X)) := by
    rw [FieldData.day, FieldData.day, sub_sub_sub_cancel_left, ← sub_div]
    simpa using k.sub_symm.div (h.stretch.mul (d.pow 2)).low
  exact or_congr Iff.rfl ⟨(offset · e), (offset · e.sub_symm)⟩

theorem open_flight v X : s.Open X ↔ s.Open (flight v X) := by
  apply h.open_level
  rw [flight, Ann.level, Ann.level, h.regular.pitch_time, h.regular.pitch_rot, sub_self]
  exact .zero

theorem open_shift {u} (hu : Price (tiny j) u) (X) : s.Open X ↔ s.Open (X+u) := by
  have k : High (100*b.d) (X+u-X) := by simpa using h.tiny_high hu
  exact h.open_level ((Spring.level_high h.regular k).mono (by karith [h.rates]))

end Screen

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Prelude
