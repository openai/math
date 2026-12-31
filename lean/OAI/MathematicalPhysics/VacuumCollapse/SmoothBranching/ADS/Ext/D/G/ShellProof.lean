module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.ShellTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Iso.Axial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMatrix

/-!
# Staging
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped KArith

open Ultra ZoomCalc Geo T.Glide

open DSL Rotate Lyre Head

/-!
## Porch — Porch geometry and perturbation

The recovery and geometry areas have halos, so perturbation tests
can be conducted on uniform balls.
-/

namespace Issue

variable [Zoom] [Request] [Design] [Forecast]

/-- Rewrite halo conventions with the fuzzy order. -/
theorem cold_iff (i : Issue) (x) :
    x ∈ i.cold ↔ Fuzzy (1e-7 * i.d.W) (i.h.level x) := by
  simpa only [map_sub, real_sci] using!
    (Fuzzy.lower (u := i.h.level x) i.W_pos.le (a := 1e-7) (by karith)).symm

theorem area_iff (i : Issue) (x) :
    x ∈ i.area ↔ i.d.Admit i.ann 810 x ∧ Fuzzy |i.h.level x| (4 * i.d.W) := by
  refine and_congr_right fun _ => ?_
  simpa only [map_add, map_ofNat] using
    (Fuzzy.upper (u := |i.h.level x|) i.W_pos.le (a := 4) (by karith)).symm

open StageCut

theorem shutter_iff [Flute] (i : Issue) (o : Option EChi) (x) :
    x ∈ (i.skin o).shutter ↔ x ∈ i.area ∧ Fuzzy (bar o.isSome i.d) (i.h.level x) := by
  refine and_congr_right fun _ => ?_
  change shore _ _ _ ↔ _
  rw [shore, i.bar_ratio, Fuzzy.lower (i.scale_pos _).le (by split <;> karith)]
  simp only [map_sub, sub_mul]

namespace Credible

variable {i : Issue} (hi : i.Credible)

include hi

theorem climate : Wx.Climate i.y i.ann :=
  ⟨i.cost, by eprice [i.y.pos], hi.regular⟩

theorem cold_wide : ∀ x ∈ i.cold, disc (i.y.x * c 65) x ⊆ i.cold := by
  intro x hx y hy
  rw [cold_iff] at hx ⊢
  exact hx.perturb_right (p := Depth.W i.y.x) (by zprice [i.W_exact])
    (Door.high_level hi.regular (disc_anti (by eprice [i.y.pos]) hy))

private theorem tube {y} (h : Fuzzy |i.h.level y| (4 * i.d.W)) : y ∈ i.ann.tube := by
  apply Door.tube hi.regular
  change |i.h.level y| ≤ i.ann.a * i.ann.quiet / 2
  refine (h.two_mul (by karith [i.W_pos])).trans ?_
  ezprice +sign [i.y.pos, i.W_exact, hi.regular.a.pos, hi.regular.a.inv,
    hi.regular.quiet.pos, hi.regular.quiet.inv]

theorem area_wide : ∀ x ∈ i.area, disc (i.y.x * c 65) x ⊆ i.area := by
  intro x hx y hy
  rw [area_iff] at hx ⊢
  have m : High (Depth.W i.y.x + i.cost) (y - x) :=
    disc_anti (by eprice [i.y.pos]) hy
  have fy := hx.2.perturb (by zprice [i.W_exact])
    ((Door.high_level hi.regular m).of_abs_le (abs_abs_sub_abs_le_abs_sub _ _))
  refine ⟨hx.1.perturb hi.regular (by eprice [i.y.pos]) (mon_pos _).le ?_ m (hi.tube fy), fy⟩
  exact (ExactPrice.mon (i.y.f * Dial.room i.menu)).low.mono (by eprice [i.y.pos])

private theorem az_level (a b x) :
    i.h.level ((Iso.az a b).pos x) = i.h.level x := by
  change i.ann.level _ = i.ann.level _
  rw [Iso.pos_az_eq, Ann.level, hi.regular.pitch_time, hi.regular.pitch_rot]
  rfl

theorem az_area (a b x) :
    (Iso.az a b).pos x ∈ i.area ↔ x ∈ i.area := by
  rw [area_iff, area_iff, hi.az_level, Iso.pos_az_eq, Dial.admit_shift hi.regular]

variable [Flute]

theorem az_cut (o a b x) :
    (i.skin o).kit.cut ((Iso.az a b).pos x) = (i.skin o).kit.cut x :=
  congrArg (fun z => K.smoothTransition (step o.isSome i.d z)) (hi.az_level a b x)

theorem az_shutter (o a b x) :
    (Iso.az a b).pos x ∈ (i.skin o).shutter ↔ x ∈ (i.skin o).shutter := by
  rw [shutter_iff, shutter_iff, hi.az_level, hi.az_area]

theorem shift {g : MF} (hw : i.warm g)
    (hg : ∀ x ∈ i.area, Hol g (disc (i.y.f / 1000) x))
    (o) : ∀ x ∈ i.area, (i.skin o).Shift x (g - nominal i.ann) := by
  intro x hx
  refine .shock (i.y.f / 1000) ?_ ((hg x hx).sub ?_) ?_
  · change 1000 * (i.y.f * (db i.menu * c 11.9)) ≤ _
    eprice [i.y.pos]
  · exact (hi.regular.cart_reg.hol _ (hx.1.tube hi.regular)).cmat.mono
      (disc_anti (by eprice [i.y.pos]))
  · intro y hy
    exact (hw y (hi.area_wide x hx (disc_anti (by eprice [i.y.pos]) hy))).mono
      (by eprice [i.y.pos])

theorem warm {g : MF} (hw : i.warm g) (hg : UniformZ (i.y.f / 1000) g)
    (hs : ∀ x, (g x).IsSymm) (hd : ∀ x, (g x).det.re < 0) (o) :
    (i.skin o).Weather i.ann g :=
  ⟨fun {x} hx => hi.shift hw (fun _ _ => hg.hol _) o x hx.1.1, ⟨_, hg⟩, hs, hd⟩

theorem wide_cold (o) : (i.skin o).Wide i.cold :=
  ⟨fun x hx _ hy => hi.cold_wide x hx (disc_anti (by
    change _ ≤ i.y.f * (db i.menu * _)
    eprice [i.y.pos]) hy),
  fun _ x hx _ hy => hi.cold_wide x hx.1.1 (disc_anti (by
    change _ ≤ i.y.f * _
    eprice [i.y.pos]) hy)⟩

theorem cut_probe [ElemTheory] (o) : i.Still (i.skin o).kit.cut := by
  intro g A p hp band ok
  have l : ∀ t ∈ delta, i.h.level (i.ann.pocketChart (p t)) = p t 2 :=
    fun _ ht => Door.level_chart hi.regular (band ht)
  apply i.cut_arc _ ((hp.arc.apply 2).congr fun _ ht => (l _ ht).symm)
  intro t ht r hr
  rw [l _ zero_mem_delta, l _ ht]
  intro h
  have k : r ≤ Wx.kappa i.y (p 0 2) :=
    (Wx.le_kappa _).mpr ⟨hr.trans (i.floorFee_le _), h⟩
  refine (hp.move ht 2).mono (k.trans ?_)
  change _ ≤ g.ang + Wx.kappa _ _ / 2
  karith [ok.kappa, show 0 ≤ Wx.extra i.y by eprice [i.y.pos]]

end Credible

end Issue

/-!
## Cue — Geometry of a staged issue

Choose witnessing albums, internally to the proof. In particular
we compare wings and chord data, launch the rate calendar, and use
the album's coverage of the shallow depth halo to read the canvas.
-/

namespace Issue

variable [Zoom] [Request] [Design] [Forecast]

variable [Camera] [Flute]

structure Cue (i : Issue) where
  credible : i.Credible
  album : ∀ v, (i.concert.picture v).Album
  fest : Wx.Festival i.y i.concert album

theorem Credible.cue [Calendar] {i : Issue} (hi : i.Credible) : Nonempty (Cue i) :=
  let ⟨a, f⟩ := Calendar.launch i.y i.concert hi.ready rfl
  ⟨hi, a, f⟩

namespace Cue

variable {i : Issue} (d : Cue i)

abbrev chord (h) := Wx.chord i.y i.concert d.album h

omit [Flute] in
theorem tuned (h) : (d.chord h).Tuned := (d.fest.valid _).tuned _

omit [Flute] in
theorem fits (h) : (d.chord h).Fits (i.concert.picture h.band).gear :=
  (d.fest.valid _).fits _

variable [Calendar]

theorem wing (h) : i.roll.wing h = (d.chord h).wing :=
  congrArg Spindle.wing (d.fest.stage.spindle h)

include d

theorem aperture (h) : (i.roll.wing h).Aperture (i.concert.picture h.band).gear := by
  rw [d.wing h]
  exact ((d.tuned h).legal (g := (d.chord h).model) (d.fits h) (fun _ _ => rfl)).aperture

theorem lamp (h x) : Lamp (i.roll.wing h) x → x ∈ i.area :=
  d.fest.stage.lamp h x

theorem of_pad (h) {x} (px : 0 < (i.roll.chart h).pad x) :
    x ∈ i.area := by
  have l : (i.roll.chart h).Legal := by
    rw [Roll.chart, d.wing]
    exact (d.tuned h).chart_legal
  obtain ⟨j, hj⟩ : ∃ j, 0 < (i.roll.chart h).share j x := by
    by_contra! hn
    exact not_le_of_gt zero_lt_one
      ((l.sum_share px).ge.trans <| Finset.sum_nonpos fun j _ => hn j)
  exact d.lamp h x ⟨_, px.trans_eq (l.light_back px hj).symm, l.pos_back px hj⟩

theorem stage (o) {x} : (i.skin o).Stage x → x ∈ i.area :=
  fun ⟨h, _, p⟩ => d.of_pad h p.pos

theorem lit (h) {a} (ha : Attached (i.roll.wing h) a) :
    Lamp (i.roll.wing h) ((i.roll.chart h).pos a) :=
  ⟨a, zero_lt_one.trans_eq ((d.aperture h).light ha.canvas).symm, rfl⟩

theorem attune_level (h) (a : Coord K) :
    let w := i.roll.wing h
    0 < w.shine a.1 → 0 < w.chart.light a →
    0 ≤ i.h.level (w.chart.pos a) → w.canvas a = 1 := by
  rw [d.wing h]
  intro w hs hl pos
  exact ((d.fest.valid h.band).look h.seat).canvas hs hl
    ((mul_nonpos_of_nonpos_of_nonneg (by karith) (sq_nonneg _)).trans pos)

theorem attune (h) (a : Coord K) :
    let w := i.roll.wing h
    0 < w.shine a.1 → 0 < w.chart.light a →
    Fuzzy (1e-20 * i.d.Ldiam) (i.h.level (w.chart.pos a)) → w.canvas a = 1 := by
  intro _ hs hl pos
  exact d.attune_level h a hs hl (pos.nonneg (i.bar_pos true).le)

theorem cold_lamp (h x) (hx : x ∈ i.cold) (l : Lamp (i.roll.wing h) x) :
    h.band = 0 := by
  by_contra n
  have hi := d.credible.ready.diam_high n
  rw [d.wing] at l
  have b : i.h.level x ≤ 2.01 * (i.concert.picture h.band).diam :=
    (((d.fest.valid h.band).look h.seat).range l).2
  rw [cold_iff] at hx
  have lo : Low (Depth.W i.y.x) (1e-7 * i.d.W) := by zprice [i.W_exact]
  apply (hx.trans_right b).low (by karith [i.W_pos]) lo
  change High (Depth.W i.y.x) _ at hi
  zprice [hi]

/-- If the observation (the stop of a swoop) is in the recovery area,
so is the input. Use depth monotonicity when the input isn't deep. -/
theorem swoop_cold (h x y) (hx : x ∈ i.cold)
    (w : Swoop (i.roll.wing h) y x) : y ∈ i.cold := by
  have band := d.cold_lamp h x hx w.lamp_stop
  rw [d.wing] at w
  have dep : i.h.level y ≤ 1e-7 * (i.concert.picture h.band).diam →
      i.h.level x ≤ i.h.level y :=
    (((d.fest.valid h.band).propels h.seat).depth w).2
  rw [band, i.concert.diam_zero] at dep
  rw [cold_iff] at hx ⊢
  rcases le_total (1e-7 * i.d.W) (i.h.level y) with p|p
  · exact .of_le p
  exact hx.trans_right (dep p)

theorem holds_cold (o) : (i.skin o).Holds i.cold :=
  fun h _ _ _ attach hx _ pass =>
    d.swoop_cold h _ _ hx.1 (attach.swoop (d.aperture h) pass)

open StageCut

theorem shelter (o) : Wx.Shelter i.y i.concert (i.skin o) where
  roll := rfl
  fee := rfl
  edge _ := rfl
  floor := by
    refine ⟨bar o.isSome i.d, i.bar_pos _, (i.bar_exact _).low.mono (i.floorFee_le _), ?_⟩
    rintro h _ x ⟨a, ha, rfl⟩
    rw [shutter_iff]
    exact and_iff_right (d.lamp h _ (d.lit h ha))

theorem setting (o) (u : i.Usage o) : (i.skin o).Setting i.ann i.d where
  unit := rfl
  tiny_pos := mon_pos _
  tiny := by rw [mul_comm]; exact (ExactPrice.mon _).price
  edge _ := rfl
  shutter := by
    refine ⟨bar o.isSome i.d, ⟨?_, i.bar_le _⟩, fun x hx => and_iff_right (d.stage o hx)⟩
    exact (mul_nonpos_of_nonpos_of_nonneg (by karith) (i.scale_pos o.isSome).le).trans
      (i.bar_pos _).le
  lifts := d.credible.cut_lifts o
  cut := i.cut_price o
  supp _ hx := i.shutter_cut o (d.stage o hx)
  lambda := by
    cases o with
    | none =>
      change (∃ c : KC, Price 0 c) ∧ ∀ c, Price 0 c → Price _ c
      refine ⟨⟨0, Price.zero⟩, fun _ hc => Price.mono hc ?_⟩
      change -(i.y.f * _) ≤ 0
      eprice [i.y.pos]
    | some => exact ⟨u.2.1, u.2.2.1⟩
  zero x := by
    cases o with
    | none => rfl
    | some => exact congrFun u.2.2.2 x
  short hn := by cases o; rfl; contradiction
  wide hw := by cases o; contradiction; exact u.1

theorem piece [E.Size] [Lyre.Theory] (o) (u : i.Usage o) :
    (i.skin o).Package i.ann :=
  Lyre.Theory.furnish d.credible.ready rfl rfl (d.setting o u)

end Cue

-- Identify skin components through their inputs separately to
-- keep definitional equality checks small on private import.

namespace SharedSkin

omit [Camera]

variable (i : Issue) (o : Option EChi)

theorem roll : (i.skin o).kit.b = i.roll := rfl
theorem unit : (i.skin o).kit.unit = i.ann.pocketUnit := rfl
theorem tiny : (i.skin o).kit.tiny = mon (i.y.f * 100) := rfl
theorem freq : (i.skin o).f = i.y.f := rfl

end SharedSkin

omit [Camera] in
theorem upgrade (i : Issue) (e) : (i.alter e).Upgrade i.base i.cold :=
  ⟨rfl,
    (SharedSkin.roll i (some e)).trans (SharedSkin.roll i none).symm,
    (SharedSkin.unit i (some e)).trans (SharedSkin.unit i none).symm,
    (SharedSkin.tiny i (some e)).trans (SharedSkin.tiny i none).symm,
    (SharedSkin.freq i (some e)).trans (SharedSkin.freq i none).symm,
    i.shutter_base e, fun {x} hx =>
      (i.cold_cut (some e) x hx).trans (i.cold_cut none x hx).symm⟩

end Issue

/-!
## Proof — Staging theorem

To finish the theorem we match representatives of the inputs for
rendering (real parameters). We have the real recipe for the
bottom aperture; it only needs the year and annulus, so is available
without any choice of active depth.
-/

namespace Issue

variable [Zoom] [Request] [Design] [Forecast]

namespace Credible

variable {i : Issue} (hi : i.Credible)
include hi

private theorem render_post : Post.Renders ⟨i.cotton⟩ ⟨cottonR i.menu i.y₀⟩ := by
  refine ⟨reads_pi_iff.mpr fun h => ?_⟩
  have r := hi.ready.read_fee (-h.band.gap)
  rw [mul_neg] at r
  simp only [feeR, neg_neg] at r
  exact r

open StageCut

private theorem render [Camera] [Pen.Press] [Flute] [Heads] :
    i.base.kit.Feed (kitR i.menu i.h₀ i.y₀) where
  roll := hi.receipt.copy
  cut := by
    intro x _ y h
    have l : Reads (i.h.level x) (i.h₀.level y) :=
      hi.link.a.mul ((hi.link.pitch.reads_univ h).sub hi.link.pdag)
    have b : Reads (bar false i.d) (bar false i.y₀.nextDial) := by
      have d : i.d.Renders i.y₀.nextDial := hi.ready.dial
      have r : Reads (1e-8 : K) (fun [UIdx] => (1e-8 : ℝ)) := by
        rw [← real_sci]
        exact Reads.real _
      exact r.mul d.W
    exact ((l.div b (i.bar_pos _).ne').sub (.ofNat 2)).smoothTransition
  torque _ := fun _ _ _ _ => Reads.zero
  unit := hi.link.len.div hi.link.a hi.regular.a.pos.ne'
  tiny := hi.ready.read_fee 100
  nonzero := (mon_pos _).ne'

end Credible
end Issue

theorem shellTheory [Request] [Design] [Forecast] [Camera] [Pen.Press] [Flute] [E.Size]
    [Calendar] [Heads] [Lyre.Theory] [ElemTheory] : Shell where
  suite := by
    intro z i hi
    obtain ⟨d⟩ := hi.cue
    exact {
      shelter := d.shelter
      setting := d.setting
      piece := d.piece
      upgrade := i.upgrade
      holds_cold := d.holds_cold
      wide_cold := hi.wide_cold
      area_wide := hi.area_wide
      cold_wide := hi.cold_wide
      shift := hi.shift
      warm := hi.warm
      az_cut := hi.az_cut
      az_shutter := hi.az_shutter
      climate := hi.climate
      cut_probe := hi.cut_probe
      lamp := d.lamp
      cold_lamp := d.cold_lamp
      fuzzy := fun e => i.shutter_iff (some e)
      attune := d.attune
      attune_level := d.attune_level
      render := hi.render
      render_post := hi.render_post
      length := fun _ => ExactPrice.mon _
    }

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.G.shellTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G
