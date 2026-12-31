module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Angle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Echo.Ride
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMean
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BAxisBlind

/-!
# The short-chord fan

After tethering (bright encounter), we have chosen a sector and a
turn for a whole plot. Here we vary the observation and ride along
a chord as a function of its angle (`h` = angular gap). This also
determines the effective edge, even in the presence of places
with other sectors, choices of lift, etc.; we'll see this in setting
up the actual movement.

This proves the `Echo` contract (`echoTheory`, at the end).
We take as given an analytic substitution lemma (`SlideTheory`).

Outline:

* With tether `g` on plot `p`, define the `rider` (lift to
  launch/affine coordinates) and `fly` (the child position in pocket
  chart coordinates). Through positions beyond the activated region.
* `flight`, `ride`: verification of the ride estimates (without weights).
* `skate`: the slide for this fan. It anchors to any held wing, with no
  missing pieces of light on an active ruling.
* When active (`Live`) we can see the geometry of a positive edge:
  direction, depth estimates. `ticket` illustrates how a width on
  a plot and price of a move induce a suitable width at endpoints
  on the move. This gives even the sharp marker costs.
* Thus the slide yields the analytic estimates on the effective
  kernel weight itself.

We use two sets of estimates (ADS dann):
* On a broad germ controlling the fan variation.
* On the short window, corresponding to the parabolic estimates,
  with an extra depth velocity gain.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo

set_option autoImplicit false

@[expose] public section
noncomputable section

section
namespace Tether

open ZoomCalc DSL Knot T.Glide Echo
open scoped Matrix

variable [Zoom] {c : Skein} {y Y : K} {p : Stool} (g : Tether c y Y p)
variable {u v : K4} {h k : K}

local notation "ε" => sign c.toCoil

/-! ## The ride -/

def label (_g : Tether c y Y p) (u : K4) : Launch K :=
  (read c y Y 0 0 u).1

def target (u : K4) (h : K) : Coord K :=
  (g.label u, angle c Y u + ε * h)

def rider (u : K4) (h : K) : Coord K :=
  (g.label u, (c.chord y).atY (g.target u h))

def fly (u : K4) (h : K) : K4 :=
  c.place ((c.chord y).pos (g.rider u h)) - ![0, 0, 0, Y]

abbrev field (_g : Tether c y Y p) := (p.dress c.broad c.broad).rows

abbrev short (_g : Tether c y Y p) := (p.dress (2 * c.fee) c.fee).rows

theorem terrain : g.short ⊆ g.field :=
  Stool.subset_dress g.sector.valid.broad_lt_two.le g.sector.valid.broad_lt_fee.le

theorem core : p.rows ⊆ g.short := g.rates'.chord

theorem land : p.rows ⊆ g.field := g.core.trans g.terrain

theorem region (hu : u ∈ g.field) : mark c Y 0 0 u ∈ c.region y := g.broad hu 0 0

theorem aim (hu : u ∈ g.field) (hh : High c.broad h) :
    g.target u h ∈ c.targets y := by
  refine ⟨(g.sector.safe.window (g.region hu)).1, ?_⟩
  change High _ (angle c Y u + ε * h - y)
  rw [← mark_angle 0 0, add_sub_right_comm]
  exact (g.region hu).2.add (by simpa only [zero_add] using (price_sign c.toCoil).mul_high hh)

theorem window (hu : u ∈ g.field) (hh : High c.broad h) :
    g.rider u h ∈ c.window y :=
  ⟨(g.aim hu hh).1, g.sector.safe.high_atY (g.aim hu hh)⟩

theorem mark_fly :
    mark c Y 0 0 (g.fly u h) = (c.chord y).pos (g.rider u h) := by
  rw [mark, fly, sub_add_cancel, place_place]

theorem land_region (hu : u ∈ g.field) (hh : High c.broad h) :
    mark c Y 0 0 (g.fly u h) ∈ c.region y := by
  rw [mark_fly]
  exact g.sector.safe.region (g.window hu hh)

theorem angular (hu : u ∈ g.field) (hh : High c.broad h) :
    g.fly u h 3 = u 3 + h := by
  have hm : angle c Y (g.fly u h) = angle c Y u + ε * h := by
    rw [← mark_angle 0 0, mark_fly]
    exact g.sector.safe.pos_atY (g.aim hu hh)
  rw [angle, angle, ← mul_add, add_right_comm (u 3)] at hm
  exact add_right_cancel (mul_left_cancel₀ exact_sign.ne_zero hm)

theorem mount (hu : u ∈ g.field) : g.rider u 0 = read c y Y 0 0 u := by
  have w := g.sector.safe.atY_pos (g.sector.safe.window (g.region hu))
  rw [g.sector.safe.pos_back (g.region hu), mark_angle] at w
  rw [rider, target, mul_zero, add_zero, label, read, w]

theorem start (hu : u ∈ g.field) : g.fly u 0 = u := by
  rw [fly, g.mount hu, read, g.sector.safe.pos_back (g.region hu), mark, place_place,
    add_sub_cancel_right]

theorem flow (hu : u ∈ g.field) (hh : High c.broad h) (k) :
    g.fly (g.fly u h) k = g.fly u (h + k) := by
  have hℓ : g.label (g.fly u h) = g.label u := by
    rw [label, read, mark_fly, g.sector.safe.back_pos (g.window hu hh)]
    rfl
  have ht : g.target (g.fly u h) k = g.target u (h + k) := by
    rw [target, target, hℓ, angle, g.angular hu hh, angle]
    congr 1
    ring
  rw [fly, rider, hℓ, ht]
  rfl

/-! ## Broad analyticity and lifts -/

abbrev base := g.field ×ˢ {h : K | High c.broad h}

theorem linear (c : Coil) : c.place = (Matrix.toLin' (mirror c) : K4 → K4) := by
  funext x
  rw [Matrix.toLin'_apply, mirror_mulVec]

theorem rider_hol : Hol (Function.uncurry g.rider) g.base := by
  have hm : Hol (fun x => mark c Y 0 0 x.1) g.base := by
    unfold mark
    rw [linear]
    exact (Hol.id.fst.add (.const _)).linear _
  have hl := (g.sector.hol_back.comp hm fun _ hx => g.region hx.1).fst
  have ht : Hol (Function.uncurry g.target) g.base :=
    hl.pair (((Hol.const ε).mul ((Hol.id.fst.apply 3).add (.const Y))).add
      ((Hol.const ε).mul Hol.id.snd))
  exact hl.pair (g.sector.hol_atY.comp ht fun _ hx => g.aim hx.1 hx.2)

theorem fly_hol : Hol (Function.uncurry g.fly) g.base := by
  unfold Function.uncurry fly
  rw [linear]
  have hp := g.sector.hol_pos.comp g.rider_hol fun _ hx => g.window hx.1 hx.2
  exact (hp.linear _).sub (.const _)

theorem rider_lifts : LiftsOn (Function.uncurry g.rider) g.base := by
  have hm : LiftsOn (fun x => mark c Y 0 0 x.1) g.base := by
    unfold mark
    rw [linear]
    exact (LiftsOn.id.fst.add (.const _)).linear _
  have hl := (g.sector.safe.back_rate.lifts.comp hm fun _ hx => g.region hx.1).fst
  have ht : LiftsOn (Function.uncurry g.target) g.base :=
    hl.pair (((LiftsOn.const ε).mul ((LiftsOn.id.fst.apply 3).add (.const Y))).add
      ((LiftsOn.const ε).mul LiftsOn.id.snd))
  exact hl.pair (g.sector.safe.atY_rate.lifts.comp ht fun _ hx => g.aim hx.1 hx.2)

theorem fly_lifts : LiftsOn (Function.uncurry g.fly) g.base := by
  unfold Function.uncurry fly
  rw [linear]
  have hp := g.sector.safe.pos_rate.lifts.comp g.rider_lifts fun _ hx => g.window hx.1 hx.2
  exact (hp.linear _).sub (.const _)

/-! ## The velocity and drift estimates -/

theorem stays_high {r : ℝ} (hh : High r h) (hk : k ∈ disc r h) : High r k := by
  have hc : High r (k - h) := hk
  simpa only [sub_add_cancel] using hc.add hh

def speed (u : K4) (h : K) := difZ (fun k => (g.rider u k).2) h 1

theorem row_disc {A : Type} [Arcs A] {f : K4 → K → A}
    (hf : Hol (Function.uncurry f) g.base) (hu : u ∈ g.field) (hh : High c.broad h) :
    Hol (f u) (disc c.broad h) :=
  hf.comp ((Hol.const u).pair .id) (fun _ hk => ⟨hu, stays_high hh hk⟩)

theorem rider_disc (hu : u ∈ g.field) (hh : High c.broad h) :
    Hol (g.rider u) (disc c.broad h) :=
  g.row_disc g.rider_hol hu hh

theorem fly_disc (hu : u ∈ g.field) (hh : High c.broad h) :
    Hol (g.fly u) (disc c.broad h) :=
  g.row_disc g.fly_hol hu hh

theorem rider_at (hu : u ∈ g.field) (hh : High c.broad h) : HolAt (g.rider u) h :=
  ⟨_, g.rider_disc hu hh⟩

section
variable [ArcTheory]

theorem rider_dif (hu : u ∈ g.field) (hh : High c.broad h) :
    difZ (g.rider u) h 1 = g.speed u h • ((0, 1) : Coord K) := by
  refine ((HolAt.const (g.label u)).difZ_pair (g.rider_at hu hh).snd 1).trans ?_
  simp [speed, Prod.smul_mk, difZ_const]

theorem speed_price (hu : u ∈ g.field) (hh : High c.broad h) :
    Price 0 (g.speed u h) := by
  simpa only [speed, add_zero, sub_self] using
    (g.rider_disc hu hh).snd.price_difZ_disc
      (fun _ hk => (g.window hu (stays_high hh hk)).2.price) mem_disc_self .one

theorem fly_dif (hu : u ∈ g.field) (hh : High c.broad h) :
    difZ (g.fly u) h 1 = g.speed u h • c.place ((c.chord y).vel (g.rider u h)) := by
  have hp : HolAt (c.chord y).pos (g.rider u h) :=
    ⟨_, g.sector.safe.pos_rate.hol _ (g.window hu hh)⟩
  have hd := hp.comp (g.rider_at hu hh)
  unfold fly
  rw [linear, (hd.linear _).difZ_sub (HolAt.const _), difZ_const, sub_zero, hd.difZ_linear,
    hp.difZ_comp (g.rider_at hu hh), g.rider_dif hu hh, hp.difZ_dir_smul, map_smul]
  rfl

theorem speed_y (hu : u ∈ g.field) (hh : High c.broad h) :
    g.speed u h * (ε * (c.chord y).vel (g.rider u h) 3) = 1 := by
  have hp : HolAt (g.fly u) h := ⟨_, g.fly_disc hu hh⟩
  have e : (fun k => g.fly u k 3) =ᶠ[nhdsZ h] (fun k => u 3 + k) := by
    filter_upwards [disc_mem_nhdsZ c.broad] with k hk using g.angular hu (stays_high hh hk)
  have d := difZ_congr e 1
  rw [hp.difZ_apply, g.fly_dif hu hh, (HolAt.const _).difZ_add HolAt.id, difZ_const,
    difZ_id, zero_add] at d
  simpa [place_angle] using d

theorem fly_rate (hu : u ∈ g.field) (hh : High c.broad h) {k : K} (hk : Price 0 k) :
    Price 0 (difZ (g.fly u) h k) := by
  have hp : HolAt (g.fly u) h := ⟨_, g.fly_disc hu hh⟩
  rw [hp.difZ_eq_smul, g.fly_dif hu hh, ← mirror_mulVec]
  simpa only [zero_add] using hk.smul ((g.speed_price hu hh).smul
    ((mirror_price _).mulVec (g.sector.vel.price (g.window hu hh))))

theorem drift {r : ℝ} (hu : u ∈ g.field) (hh : High c.broad h) (hr : Price r h) :
    Price r (g.fly u h - u) := by
  have hm : h ∈ disc c.broad 0 := by rwa [mem_disc, sub_zero]
  have d := (g.fly_disc hu High.zero).price_sub_of_difZ
    (fun _ hk _ => g.fly_rate hu (stays_high High.zero hk)) hm mem_disc_self
    (q := r) (by rwa [sub_zero])
  simpa only [g.start hu, zero_add] using d

omit [ArcTheory] in
private theorem same {A : Type} [Arcs A] {f : K4 → K → A} (hf : Hol (Function.uncurry f) g.base)
    (hh : High c.broad h) : Hol (fun u => f u h) g.field :=
  hf.comp (Hol.id.pair (.const h)) (fun _ hu => ⟨hu, hh⟩)

theorem axial (hu : u ∈ g.field) (hv : v ∈ g.field) (hh : High c.broad h)
    (hx : u 2 = v 2) (hy : u 3 = v 3) :
    g.fly u h - u = g.fly v h - v := by
  apply eq_of_price
  intro r
  exact (price_sub_rows ((g.same g.fly_hol hh).sub Hol.id)
    (fun _ ht => g.drift ht hh hh.price) hv hu (q := r - c.broad)
    (by rw [hx, sub_self]; exact .zero) (by rw [hy, sub_self]; exact .zero)).mono (by linarith only)

end

/-! ## On the short window -/

include g in
theorem thin (hh : Price c.fee h) : High c.broad h :=
  hh.high g.sector.valid.broad_lt_fee

theorem mounted (hu : u ∈ g.short) :
    Knotting c y Y u (g.rider u 0) := by
  rw [g.mount (g.terrain hu)]
  exact (g.chord hu).reading g.sector _ _

theorem site (hu : u ∈ g.short) (hh : Price c.fee h) :
    Site c.toCoil y (g.rider u h) := by
  have l : c.pure y (g.label u) := (g.mounted hu).wavy.1
  refine ⟨g.sector, l, g.sector.safe.price_atY l ?_⟩
  rw [add_sub_right_comm]
  exact (g.chord hu).angle.add (by simpa only [zero_add] using (price_sign c.toCoil).mul hh)

theorem play (hu : u ∈ g.short) (hh : Price c.fee h) :
    c.spindle.play (g.rider u h) = mark c Y 0 0 (g.fly u h) :=
  (g.site hu hh).place.play.trans g.mark_fly.symm

theorem pocket (hu : u ∈ g.short) (hh : Price c.fee h) :
    c.pocket (g.rider u h) = g.fly u h + ![0, 0, 0, Y] := by
  rw [Coil.pocket, g.play hu hh, mark, place_place]

theorem endpoint (hu : u ∈ g.short) (hh : Price c.fee h) :
    Knotting c y Y (g.fly u h) (g.rider u h) where
  toSite := g.site hu hh
  depth := by rw [Coil.depth, g.play hu hh, mark_depth]
  angle := by rw [Coil.Y, g.play hu hh, mark_angle]

theorem delta_Y (hu : u ∈ g.short) (hh : Price c.fee h) :
    c.Y (g.rider u h) - c.Y (g.rider u 0) = ε * h := by
  rw [(g.endpoint hu hh).angle, (g.mounted hu).angle, angle, angle,
    g.angular (g.terrain hu) (g.thin hh)]
  ring

theorem peer (hu : u ∈ g.short) (hh : Price c.fee h) :
    Peer c.b (g.fly u h) (c.pocket (g.rider u h)) := by
  rw [g.pocket hu hh]
  apply Peer.symm
  constructor
  · simp
  · simpa using g.turn

/-! ## Depth law -/

def alt (u : K4) (h : K) : K := c.Y (g.rider u h) - y

theorem delta_alt (hu : u ∈ g.short) (hh : Price c.fee h) :
    g.alt u h - g.alt u 0 = ε * h := by rw [alt, alt, sub_sub_sub_cancel_right, g.delta_Y hu hh]

theorem alt_price (hu : u ∈ g.short) (hh : Price c.fee h) : Price c.fee (g.alt u h) :=
  (g.site hu hh).short.2

theorem parabola {r} (hu : u ∈ g.short) (hh : Price c.fee h) (hr : Price r h) :
    High (r + c.fee)
      (g.fly u h 2 - u 2 + bend c.b y * (g.alt u h ^ 2 - g.alt u 0 ^ 2)) := by
  have i := g.mounted hu
  have j := g.endpoint hu hh
  have e : (g.rider u 0).1 = (g.rider u h).1 := rfl
  obtain ⟨d, hd, f⟩ := i.safe.parabola i.wavy j.wavy e
  simp only [Chord.defect, Chord.Y, ← i.place.play, ← j.place.play, e] at f
  rw [← Coil.Y, ← Coil.Y, ← Coil.depth, ← Coil.depth, i.depth, j.depth,
    g.delta_Y hu hh, ← alt, ← alt] at f
  have w := hd.mul ((price_sign c.toCoil).mul hr)
  convert w.high (q := r + c.fee) (by linarith only [i.valid.buffer_pos]) using 1
  linear_combination f

theorem x [Jump] (hu : u ∈ g.short) {r} (hl : c.fee ≤ r) (hr : Price r h) :
    Price (r + c.fee) (g.fly u h 2 - u 2) := by
  have hh := hr.mono hl
  have e : Price (r + c.fee)
      (bend c.b y * (g.alt u h ^ 2 - g.alt u 0 ^ 2)) := by
    rw [sq_sub_sq, g.delta_alt hu hh]
    have a := (g.alt_price hu hh).add (g.alt_price hu .zero)
    exact ((g.mounted hu).bend_price.price.mul (a.mul ((price_sign c.toCoil).mul hr))).mono
      (by linarith only)
  simpa only [add_sub_cancel_right] using (g.parabola hu hh hr).price.sub e

/-! ## Direction -/

def arrowY (u : K4) (h : K) : K4 := arrow c.toCoil y (g.rider u h)

section
variable [ArcTheory] [Jump]

theorem speed_eq (hu : u ∈ g.short) (hh : Price c.fee h) :
    g.speed u h = (g.arrowY u h 3)⁻¹ * ε := by
  apply mul_left_cancel₀ (g.site hu hh).y_speed.ne_zero
  unfold arrowY
  rw [mul_inv_cancel_left₀ (g.site hu hh).y_speed.ne_zero]
  apply mul_left_cancel₀ (exact_sign (c := c.toCoil)).ne_zero
  rw [sign_mul_sign, arrow_y]
  linear_combination g.speed_y (g.terrain hu) (g.thin hh)

theorem speed_exact (hu : u ∈ g.short) (hh : Price c.fee h) :
    ExactPrice 0 (g.speed u h) := by
  rw [g.speed_eq hu hh, arrowY]
  simpa only [neg_zero, zero_add] using (g.site hu hh).y_speed.inv.mul (exact_sign (c := c.toCoil))

theorem forward (hu : u ∈ g.short) (hh : Price c.fee h) :
    0 < ε * g.speed u h := by
  rw [g.speed_eq hu hh, mul_left_comm, sign_mul_sign, mul_one]
  exact inv_pos.mpr (lt_of_lt_of_le (by norm_num) (g.site hu hh).y_range.1)

theorem fly_dif' (hu : u ∈ g.short) (hh : Price c.fee h) :
    difZ (g.fly u) h 1 = (g.arrowY u h 3)⁻¹ • g.arrowY u h := by
  rw [g.fly_dif (g.terrain hu) (g.thin hh), g.speed_eq hu hh, mul_smul]
  rfl

end

/-! ## Global continuation

We want a liftable global fly expression (even for gaps far
beyond the broad region). Clamp. Everywhere we actually
want estimates on the ride, we're not clamping.
-/

def cap (c : Skein) (h : K) := max (-mon c.ζ) (min h (mon c.ζ))

def kid (u : K4) (h : K) := g.fly u (cap c h)

include g in
theorem cap_high (h : K) : High c.broad (cap c h) := by
  apply Price.high _ (broad_lt g.spun)
  apply (ExactPrice.mon c.ζ).price.of_abs_le
  rw [abs_of_pos (mon_pos _), cap, abs_le]
  exact ⟨le_max_left .., max_le (neg_le_self (mon_pos _).le) (min_le_right ..)⟩

theorem kid_lifts : LiftsOn (Function.uncurry g.kid) (p.rows ×ˢ Set.univ) :=
  g.fly_lifts.comp
    (LiftsOn.id.fst.pair ((LiftsOn.const _).max (LiftsOn.id.snd.min (.const _))))
    (fun _ ha => ⟨g.land ha.1, g.cap_high _⟩)

theorem kid_axial [ArcTheory] (hu : u ∈ p.rows) (hv : v ∈ p.rows)
    (hx : u 2 = v 2) (hy : u 3 = v 3) (h) :
    g.kid u h - u = g.kid v h - v :=
  g.axial (g.land hu) (g.land hv) (g.cap_high h) hx hy

theorem continue_ride (hh : High c.ζ h) : g.kid u h = g.fly u h := by
  have b := hh.abs_lt (ExactPrice.mon c.ζ).low
  rw [abs_of_pos (mon_pos _), abs_lt] at b
  rw [kid, cap, min_eq_left b.2.le, max_eq_right b.1.le]

theorem kid_eq (hh : Price c.fee h) : g.kid u h = g.fly u h :=
  g.continue_ride (hh.high g.rates'.lt)

theorem fly_band (hu : u ∈ g.field) (hh : High c.broad h) :
    g.fly u h ∈ c.b.pocketBand := by
  have hi := (g.land_region hu hh).1
  rw [mark_depth] at hi
  exact Cove.band g.sector.valid.regular (hi.mono g.sector.valid.cost_lt_broad.le)

theorem chart_lifts {a : Ann K} {w : ℝ} (ha : a.Regular w) :
    LiftsOn a.pocketChart a.pocketBand := by
  have hl : LiftsOn a.pocket a.pocketBand := by
    unfold Ann.pocket Ann.atDepth
    simp only [div_eq_mul_inv]
    refine LiftsOn.pi fun i => ?_
    fin_cases i
    · exact ((LiftsOn.id.apply 0).mul (.const _)).mul (.const _)
    · exact ((LiftsOn.id.apply 1).mul (.const _)).mul (.const _)
    · exact (LiftsOn.const _).add ((LiftsOn.id.apply 2).mul (.const _))
    · exact (LiftsOn.id.apply 3).mul (.const _)
  exact ha.chart_reg.lifts.comp hl (fun _ hx => hx)

theorem pos_lifts :
    LiftsOn (c.b.pocketChart ∘ Function.uncurry g.kid) (p.rows ×ˢ Set.univ) :=
  (chart_lifts g.sector.valid.regular).comp g.kid_lifts
    (fun _ hx => g.fly_band (g.land hx.1) (g.cap_high _))

/-! ## The ride certificate -/

section
variable [ArcTheory] [Jump] {m : Ping}

include g in
omit [ArcTheory] [Jump] in
theorem width_field : (p.dress c.ζ c.ζ).rows ⊆ g.field :=
  Stool.subset_dress (broad_lt g.spun).le (broad_lt g.spun).le

theorem flight : Flight g.kid p c.ζ c.fee where
  toRates := g.rates'
  hol := by
    let d := (p.dress c.ζ c.ζ).rows ×ˢ disc c.ζ (0 : K)
    have high : ∀ a ∈ d, High c.ζ a.2 :=
      fun _ ha => stays_high High.zero ha.2
    have sub : d ⊆ g.base :=
      fun _ ha => ⟨g.width_field ha.1, (high _ ha).mono (broad_lt g.spun).le⟩
    exact (g.fly_hol.mono sub).congr (fun _ ha => (g.continue_ride (high _ ha)).symm)
  drift hu _ hl hr := by
    rw [g.kid_eq (hr.mono hl)]
    exact g.drift (g.width_field hu) (g.thin (hr.mono hl)) hr
  x hu _ hl hr := by rw [g.kid_eq (hr.mono hl)]; exact g.x hu hl hr

theorem velocity (eq : m.child = g.kid) (hu : u ∈ p.rows) (hh : Price c.fee h) :
    m.velocity u h = (g.arrowY u h 3)⁻¹ • g.arrowY u h := by
  rw [Ping.velocity, eq, ← g.fly_dif' (g.core hu) hh]
  apply difZ_congr
  filter_upwards [disc_mem_nhdsZ c.ζ] with k hk
  exact g.continue_ride (stays_high (hh.high g.rates'.lt) hk)

theorem transverse (eq : m.child = g.kid) (hu : u ∈ p.rows) (hh : Price c.fee h)
    (l : 0 < c.wing.chart.light (g.rider u h)) (hx : High (2 * c.fee) (g.fly u h 2)) :
    ExactPrice c.fee (m.velocity u h 2) := by
  rw [g.velocity eq hu hh, arrowY, Pi.smul_apply, smul_eq_mul]
  have n := g.endpoint (g.core hu) hh
  rw [← n.depth] at hx
  simpa only [neg_zero, zero_add] using n.y_speed.inv.mul
    (show ExactPrice _ _ from ⟨n.radial, n.transverse l hx⟩)

theorem ride [MeridianTheory] [PocketTheory] (eq : m.child = g.kid) :
    m.Ride p c.ζ c.fee c.Tangent where
  hol := eq.symm ▸ g.flight.hol
  drift := by rw [eq]; exact g.flight.drift
  x := by rw [eq]; exact g.flight.x
  start hu := by rw [eq, g.kid_eq (.zero), g.start (g.land hu)]
  y hu hh := by rw [eq, g.kid_eq hh, g.angular (g.land hu) (g.thin hh)]
  flow hu hh _ hk := by
    rw [eq, g.kid_eq hh, g.kid_eq hk, g.kid_eq (hh.add hk), g.flow (g.land hu) (g.thin hh)]
  valid hu hh := by
    rw [eq, g.kid_eq hh, g.velocity eq hu hh]
    exact tangent (g.site (g.core hu) hh) (g.peer (g.core hu) hh)
  transverse hu hx :=
    g.transverse eq hu .zero (g.light hu (g.mounted (g.core hu))).pos
      (by rwa [g.start (g.land hu)])

end

/-! ## Sector slide

Take the zone large compared to the actual illuminated region.
Truncate the signature expression arbitrarily beyond
the window of short gap prices. This avoids invariance requirements
through chart cutoffs far away from the short chords.
-/

open ChirpPair (Side)

def orient (c : Skein) : Side := if c.rev then .minus else .plus

def sig (c : Coil) (a : Coord K) : K × K :=
  (c.wing.warp.slope a, chirp c a)

def guard (c : Coil) (d : Side) (a : Coord K) : K :=
  c.wing.warp.limit d (c.wing.warp.bend a)

open Classical in
def skate (d : Side) : Slide where
  kid := g.kid
  lo := -(10 * c.ℓ)
  hi := 10 * c.ℓ
  orient := orient c
  sig u h := if Price c.fee h then sig c.toCoil (g.rider u h) else 0
  light u h := c.wing.chart.light (g.rider u h)
  guard u h := guard c.toCoil d (g.rider u h)

variable {d : Side}

local notation "D" => g.skate d

theorem orientation : (g.skate d).orient.sign = ε := by
  simp only [skate, orient, sign]
  split <;> rfl

theorem zone (hh : h ∈ (D).zone) : Price c.fee h := by
  have U := g.sector.valid.length
  have ten : Price 0 (10 : K) := .ofNat _
  have b : |h| ≤ 10 * c.ℓ := abs_le.mpr hh
  simpa only [zero_add] using (ten.mul U.price).of_abs_le (b.trans (le_abs_self _))

theorem zero : 0 ∈ (D).zone := by
  have b : 0 < 10 * c.ℓ := mul_pos (by norm_num) g.sector.valid.ℓ_pos
  exact ⟨neg_nonpos.mpr b.le, b.le⟩

theorem lo : (D).lo ∈ (D).zone := ⟨le_rfl, g.zero.1.trans g.zero.2⟩

theorem hi : (D).hi ∈ (D).zone := ⟨g.lo.2, le_rfl⟩

theorem sig_eq (hh : Price c.fee h) : (D).sig u h = sig c.toCoil (g.rider u h) := ite_eq_left hh

theorem slope (hh : Price c.fee h) : (D).slope u h = c.wing.warp.slope (g.rider u h) := by
  rw [Slide.slope, g.sig_eq hh, sig]

theorem root (hu : u ∈ p.rows) : 0 < (D).light u 0 :=
  (g.light hu (g.mounted (g.core hu))).pos

/-! ### Axiality -/

theorem agree [ArcTheory] {a b} (i : Site c.toCoil y a) (j : Site c.toCoil y b)
    (hx : c.depth a = c.depth b) (hy : c.Y a = c.Y b) :
    sig c.toCoil a = sig c.toCoil b ∧
    c.wing.chart.light a = c.wing.chart.light b ∧
    guard c.toCoil d a = guard c.toCoil d b := by
  have e := i.crest.same j i hx hy
  have o : c.offset a = c.offset b := by
    rw [Coil.offset, Coil.offset, i.switch_eq, j.switch_eq, e]
    rw [show a.2 = b.2 from (seconds _ _).same j i hx hy]
  refine ⟨Prod.ext (i.slope.same j i hx hy) ?_, ?_, ?_⟩
  · change chirp c.toCoil a = chirp c.toCoil b
    rw [i.chirp_eq, j.chirp_eq, (i.w.short i.toSector).same j i hx hy]
  · rw [i.tuned.lit.light i.wave, i.tuned.lit.light j.wave, e, hx]
  · cases d <;> simp only [guard, Warp.limit]
    · rw [i.tuned.lit.plus i.pure, i.tuned.lit.plus j.pure, o]
    · rw [i.tuned.lit.minus i.pure, i.tuned.lit.minus j.pure, o]

theorem rows (hu : u ∈ p.rows) (hx : u 2 = v 2) (hy : u 3 = v 3) :
    v ∈ p.rows := ⟨hx ▸ hu.1, hy ▸ hu.2⟩

theorem levels [ArcTheory] (hu : u ∈ p.rows) (hx : u 2 = v 2) (hy : u 3 = v 3)
    (hh : Price c.fee h) :
    (D).sig u h = (D).sig v h ∧ (D).light u h = (D).light v h ∧
      (D).guard u h = (D).guard v h := by
  rw [g.sig_eq hh, g.sig_eq hh]
  have hv := rows hu hx hy
  have e : g.fly u h - u = g.fly v h - v :=
    g.axial (g.land hu) (g.land hv) (g.thin hh) hx hy
  have i := g.endpoint (g.core hu) hh
  have j := g.endpoint (g.core hv) hh
  apply agree i.toSite j.toSite
  · rw [i.depth, j.depth, sub_eq_iff_eq_add.mp e]
    simp only [Pi.add_apply, Pi.sub_apply, hx, sub_add_cancel]
  · rw [i.angle, j.angle, sub_eq_iff_eq_add.mp e]
    simp only [angle, Pi.add_apply, Pi.sub_apply, hy, sub_add_cancel]

theorem sig_axial [ArcTheory] (hu : u ∈ p.rows) (hx : u 2 = v 2) (hy : u 3 = v 3) :
    (D).sig u = (D).sig v := by
  funext h
  by_cases hh : Price c.fee h
  · exact (g.levels hu hx hy hh).1
  · simp only [skate, ite_eq_right hh]

theorem slope_axial [ArcTheory] (hu : u ∈ p.rows) (hx : u 2 = v 2) (hy : u 3 = v 3) :
    (D).slope u = (D).slope v := by
  funext h
  rw [Slide.slope, Slide.slope, g.sig_axial hu hx hy]

/-! ## Widths for sliding -/

def shortBox := g.short ×ˢ {h : K | Price c.fee h}

theorem sub : g.shortBox ⊆ g.base :=
  fun _ hu => ⟨g.terrain hu.1, g.thin hu.2⟩

theorem into :
    Set.MapsTo (Function.uncurry g.rider) g.shortBox {a | c.wavy y a} :=
  fun _ hu => (g.site hu.1 hu.2).wavy

theorem sig_hol : Hol (Function.uncurry (D).sig) g.shortBox := by
  have k : Hol (sig c.toCoil) {a | c.wavy y a} := g.sector.slope.hol.pair g.sector.hol_chirp
  exact (k.comp (g.rider_hol.mono g.sub) g.into).congr
    (fun _ hu => (g.sig_eq hu.2).symm)

private theorem section_gap {A : Type} [Arcs A] {f : K4 → K → A}
    (hf : Hol (Function.uncurry f) g.shortBox) (hu : u ∈ g.short) (hh : Price c.fee h) :
    Hol (f u) (disc c.fee h) :=
  hf.comp ((Hol.const _).pair Hol.id) (fun _ hk => ⟨hu, price_of_mem hh hk⟩)

theorem fixed (hu : u ∈ g.short) (hh : Price c.fee h) :
    Hol ((D).sig u) (disc c.fee h) :=
  g.section_gap g.sig_hol hu hh

section
variable [ArcTheory]

theorem signature_rate (hu : u ∈ g.short) (hh : Price c.fee h) :
    difZ ((D).sig u) h 1 =
      g.speed u h •
        ((span c.toCoil)⁻¹ * (c.chord y).dτ (g.rider u h),
         (span c.toCoil)⁻¹ * (c.chord y).ht (g.rider u h)) := by
  have i := g.site hu hh
  obtain ⟨r, sub⟩ := mem_nhdsZ_iff.mp (eventually_wavy i.wavy)
  have sub' : disc r (g.rider u h) ⊆ {a | c.wavy y a} :=
    fun _ hk => sub _ (mem_disc.mp hk).price
  have a : HolAt c.wing.warp.slope (g.rider u h) := ⟨_, i.slope.hol.mono sub'⟩
  have b : HolAt (chirp c.toCoil) (g.rider u h) := ⟨_, i.hol_chirp.mono sub'⟩
  have j : HolAt (sig c.toCoil) (g.rider u h) := a.pair b
  rw [difZ_congr _ _, j.difZ_comp (g.rider_at (g.terrain hu) (g.thin hh)),
    g.rider_dif (g.terrain hu) (g.thin hh), j.difZ_dir_smul]
  · unfold sig
    rw [a.difZ_pair b, i.dif_slope, i.dif_chirp]
  · filter_upwards [disc_mem_nhdsZ c.fee] with k hk using g.sig_eq (price_of_mem hh hk)

theorem jac (hu : u ∈ g.short) (hh : Price c.fee h) :
    (D).jac u h =
      g.speed u h * ((span c.toCoil)⁻¹ * (c.chord y).dτ (g.rider u h)) := by
  have i : HolAt ((D).sig u) h := ⟨_, g.fixed hu hh⟩
  unfold Slide.jac Slide.slope
  rw [i.difZ_fst, g.signature_rate hu hh]
  rfl

end

/-! ### Also liftability of the markers and signatures

We may use one made ruling.
-/

open Silo.Tabs (ruling)

structure Materials (c : Coil) : Prop where
  light : Lifts c.wing.chart.light
  guard (d : Side) : Lifts (c.wing.warp.limit d)
  chirp : Lifts c.wing.warp.g

theorem materials {c : Coil} {w : Wing K} (hw : Held c w) (hm : Made (ruling w)) :
    Materials c :=
  ⟨by rw [← Knot.light hw]; exact hm.light,
   fun d => by rw [← hw.warp]; exact hm.guard _,
   by rw [← hw.warp]; exact hm.g⟩

include g in
theorem slope_lifts : LiftsOn c.wing.warp.slope {a | c.wavy y a} :=
  ((LiftsOn.const (span c.toCoil)⁻¹).mul
    (g.sector.safe.τ_rate.lifts.mono (fun _ ha => g.sector.valid.window ha))).congr
      (fun _ ha => (Site.slope_eq ⟨g.sector, ha⟩).symm)

include g in
theorem bend_lifts : LiftsOn c.wing.warp.bend {a | c.wavy y a} :=
  LiftsOn.id.fst.pair g.slope_lifts

variable (m : Materials c.toCoil)
include m

theorem light_lifts : LiftsOn (Function.uncurry (D).light) g.shortBox :=
  m.light.comp (g.rider_lifts.mono g.sub) (fun _ _ => trivial)

theorem guard_lifts : LiftsOn (Function.uncurry (D).guard) g.shortBox :=
  ((m.guard d).comp g.bend_lifts (fun _ _ => trivial)).comp
    (g.rider_lifts.mono g.sub) g.into

theorem sig_lifts : LiftsOn (Function.uncurry (D).sig) g.shortBox := by
  have k : LiftsOn (sig c.toCoil) {a | c.wavy y a} :=
    g.slope_lifts.pair (m.chirp.comp g.bend_lifts (fun _ _ => trivial))
  exact (k.comp (g.rider_lifts.mono g.sub) g.into).congr
    (fun _ hu => (g.sig_eq hu.2).symm)

theorem jac_lifts [TransferTheory] [FilterTheory] :
    LiftsOn (Function.uncurry (D).jac) g.shortBox := by
  refine LiftsOn.difZ_family (r := c.fee) (f := fun x : K4 × K => (D).slope x.1)
    (U := g.shortBox) (a := Prod.snd)
    ?_ (fun _ hx => (g.fixed hx.1 hx.2).fst) LiftsOn.id.snd (.const 1)
  have l : LiftsOn (Function.uncurry (D).slope) g.shortBox := (g.sig_lifts m).fst
  exact l.comp (LiftsOn.id.fst.fst.pair LiftsOn.id.snd)
    (fun _ hx => ⟨hx.1.1, price_of_mem hx.1.2 hx.2⟩)

omit m

/-! ## Signature rates -/

variable {b : ℝ}

theorem zone_sub : p.rows ×ˢ (D).zone ⊆ g.shortBox :=
  fun _ hx => ⟨g.core hx.1, g.zone hx.2⟩

theorem room (hb : b ≤ c.ζ) : Slide.room p b ⊆ g.short :=
  Stool.subset_dress (by change _ ≤ p.r - b; linarith only [g.width.depth, hb])
    (by change _ ≤ p.s - b; linarith only [g.width.angle, hb])

include m in
theorem ruled [ArcTheory] [TransferTheory] [FilterTheory] [Jump]
    (hb : b ≤ c.ζ) : (D).Ruled p b c.fee c.ζ where
  zero := g.zero
  lifts := (g.sig_lifts m).mono (fun _ hx => ⟨g.room hb hx.1, g.zone hx.2⟩)
  jac_lifts := (g.jac_lifts m).mono g.zone_sub
  hol hh :=
    g.sig_hol.mono (fun _ hx => ⟨g.room hb hx.1,
      price_of_mem (g.zone hh) (disc_anti (le_add_of_nonneg_right g.rates'.nonneg) hx.2)⟩)
  rate hu hh := by
    have i := g.room hb hu
    have j := g.zone hh
    rw [g.signature_rate i j]
    have r := g.site i j
    have w := r.span_price.inv.price
    simpa only [zero_add, add_zero] using
      (g.speed_exact i j).price.smul ((w.mul r.rate.price).pair (w.mul r.ht.price))
  exact hu hh := by
    have i := g.core hu
    have j := g.zone hh
    rw [g.jac i j]
    have r := g.site i j
    simpa only [add_zero, zero_add] using
      (g.speed_exact i j).mul (r.span_price.inv.mul r.rate)
  positive hu hh := by
    have i := g.core hu
    have j := g.zone hh
    have r := g.site i j
    rw [g.orientation, g.jac i j, ← mul_assoc]
    exact mul_pos (g.forward i j)
      (mul_pos (inv_pos.mpr r.span_pos)
        (lt_of_lt_of_le (by norm_num) (r.safe.dτ_bound r.window).1))
  axial hu hx hy := g.sig_axial hu hx hy

/-! ## Covering the illuminated ruling

A common label on the lit part fixes the sector! In particular,
there are no unaccounted lights far off this depiction.
-/

section
variable [Jump]

include g in
theorem rising : c.Rising := Jump.coil g.spun.toTuned

omit [Jump] in
theorem lamp (hu : u ∈ p.rows) : 0 < c.wing.chart.light (g.rider u 0) :=
  (g.light hu (g.mounted (g.core hu))).pos

theorem same_site (hu : u ∈ p.rows) {a : Coord K}
    (e : a.1 = g.label u) (l : 0 < c.wing.chart.light a) :
    Site c.toCoil y a := by
  have i : c.spindle.center (g.label u) = y := (g.mounted (g.core hu)).center_eq
  refine ⟨g.sector, ?_⟩
  have z := (g.rising.glint l).wavy
  rwa [e, i] at z

theorem extent (hu : u ∈ p.rows) {a : Coord K}
    (e : a.1 = g.label u) (l : 0 < c.wing.chart.light a) :
    |c.Y a - c.Y (g.rider u 0)| ≤ 6 * c.ℓ := by
  have h₁ := (g.rising.glint l).angle
  have h₂ := (g.rising.glint (g.lamp hu)).angle
  rw [show a.1 = (g.rider u 0).1 from e] at h₁
  rw [abs_sub_comm] at h₂
  exact (abs_sub_le _ _ _).trans ((add_le_add h₁ h₂).trans (by linarith only))

theorem le_of_Y {a b : Coord K} (i : Site c.toCoil y a) (j : Site c.toCoil y b)
    (e : a.1 = b.1) (h : c.Y a ≤ c.Y b) : a.2 ≤ b.2 := by
  by_contra! lt
  have z := (i.rise.slope j.wavy i.wavy e.symm lt.le).1
  rw [Coil.Y, Coil.Y, i.place.play, j.place.play] at h
  change (c.chord y).Y a ≤ (c.chord y).Y b at h
  linarith only [h, z, lt]

omit [Jump] in
private theorem inside {x x₀ lo hi : K}
    (h : |x - x₀| ≤ 6 * c.ℓ)
    (l : lo - x₀ = ε * -(10 * c.ℓ)) (r : hi - x₀ = ε * (10 * c.ℓ)) :
    x ∈ Set.uIcc lo hi := by
  rw [abs_le] at h
  rw [Set.mem_uIcc]
  have e : ε = 1 ∨ ε = -1 := by unfold sign; split <;> simp
  rcases e with e | e <;> rw [e] at l r
  · left; constructor <;> linarith only [l, r, h]
  · right; constructor <;> linarith only [l, r, h]

theorem covers (hu : u ∈ p.rows) {τ}
    (l : 0 < c.wing.chart.light (c.wing.warp.unbend (g.label u, τ))) :
    τ ∈ Set.uIcc ((D).slope u (D).lo) ((D).slope u (D).hi) := by
  let a := c.wing.warp.unbend (g.label u, τ)
  have pl := g.zone (d := d) g.lo
  have ph := g.zone (d := d) g.hi
  have il := g.site (g.core hu) pl
  have ih := g.site (g.core hu) ph
  have i := g.same_site hu (a := a) rfl l
  have hy := inside (g.extent hu (a := a) rfl l)
    (g.delta_Y (g.core hu) pl) (g.delta_Y (g.core hu) ph)
  have t : a.2 ∈ Set.uIcc (g.rider u (D).lo).2 (g.rider u (D).hi).2 := by
    rw [Set.mem_uIcc] at hy ⊢
    rcases hy with hy | hy
    · exact .inl ⟨le_of_Y il i rfl hy.1, le_of_Y i ih rfl hy.2⟩
    · exact .inr ⟨le_of_Y ih i rfl hy.1, le_of_Y i il rfl hy.2⟩
  rw [g.slope pl, g.slope ph, ← g.spun.warp_legal.slope_aff (g.label u) τ]
  exact (g.spun.warp_legal.strictMono_slope _).monotone.mapsTo_uIcc t

end

/-! ## Anchoring in any held wing

Just shift the observation on the two free axes. This
is where it's useful that we have actual sector trajectories
there, no need to choose a consistent lift modulo periods.
-/

theorem unbend (hh : h ∈ (D).zone) :
    c.wing.warp.unbend (g.label u, (D).slope u h) = g.rider u h := by
  rw [g.slope (g.zone hh)]
  exact Prod.ext rfl (g.spun.warp_legal.aff_slope (g.label u) (g.rider u h).2)

/-- Two-axis shift of root. -/
structure Shift (p : Stool) (t z : K) (u v : K4) : Prop where
  src : u ∈ p.rows
  eq : v = slide t z u

namespace Shift
variable {t z : K} (i : Shift p t z u v)
include i

theorem x : u 2 = v 2 := by rw [i.eq, slide, Pi.add_apply]; exact (add_zero _).symm
theorem y_eq : u 3 = v 3 := by rw [i.eq, slide, Pi.add_apply]; exact (add_zero _).symm
theorem dst : v ∈ p.rows := rows i.src i.x i.y_eq

variable [ArcTheory]

theorem slope : (D).slope u = (D).slope v := g.slope_axial i.src i.x i.y_eq

theorem levels (hh : h ∈ (D).zone) :
    (D).sig u h = (D).sig v h ∧ (D).light u h = (D).light v h ∧
      (D).guard u h = (D).guard v h :=
  g.levels i.src i.x i.y_eq (g.zone hh)

theorem unbend (hh : h ∈ (D).zone) :
    c.wing.warp.unbend (g.label v, (D).slope u h) = g.rider v h := by
  rw [i.slope, g.unbend hh]

theorem bend (hh : h ∈ (D).zone) :
    (g.label v, (D).slope u h) = c.wing.warp.bend (g.rider v h) := by
  rw [i.slope, g.slope (g.zone hh)]
  rfl

theorem pocket (hh : Price c.fee h) :
    c.pocket (g.rider v h) = g.fly u h + ![t, z, 0, Y] := by
  have e := g.axial (g.land i.src) (g.land i.dst) (g.thin hh) i.x i.y_eq
  rw [g.pocket (g.core i.dst) hh, sub_eq_iff_eq_add.mp e.symm, i.eq, slide,
    ← add_assoc (_ - u), sub_add_cancel, add_assoc]
  congr 1
  ext j
  fin_cases j <;> simp

theorem position (hh : h ∈ (D).zone) :
    (knot c.toCoil t z).chart.pos (g.rider v h) = c.b.pocketChart (g.fly u h) :=
  pos_shift g.spun.toTuned (g.site (g.core i.dst) (g.zone hh)).wave
    (g.fly_band (g.land i.src) (g.thin (g.zone hh))) g.turn (i.pocket g (g.zone hh))

theorem anchor [Jump] :
    (D).Anchor c.b.pocketChart d (ruling (knot c.toCoil t z)) u (g.label v) where
  obs := by
    change (knot c.toCoil t z).chart.pos (c.wing.warp.unbend _) = _
    rw [i.unbend g g.zero, i.position g (d := d) g.zero, g.start (g.land i.src)]
  light hh := by
    change c.wing.chart.light (c.wing.warp.unbend _) = _
    rw [i.unbend g hh, (i.levels g hh).2.1]
    rfl
  outside l := by
    rw [i.slope]
    exact g.covers i.dst l
  pos hh _ := by
    change (knot c.toCoil t z).chart.pos (c.wing.warp.unbend _) =
      c.b.pocketChart (g.kid u _)
    rw [i.unbend g hh, i.position g hh, g.kid_eq (g.zone hh)]
  g hh _ := by
    rw [i.bend g hh, (i.levels g hh).1, g.sig_eq (g.zone hh)]
    rfl
  guard hh _ := by
    rw [i.bend g hh, (i.levels g hh).2.2]
    rfl

end Shift

theorem anchor [ArcTheory] [Jump] {w} (hw : c.Holds w) (hu : u ∈ p.rows) :
    ∃ l, (D).Anchor c.b.pocketChart d (ruling w) u l := by
  obtain ⟨t, z, rfl⟩ := as_knot g.spun.toTuned hw
  exact ⟨_, Shift.anchor g ⟨hu, rfl⟩⟩

theorem pad [ArcTheory] [Jump] {w} (hw : c.Holds w) (m : Made (ruling w)) (hu : u ∈ p.rows) :
    (ruling w).chart.pad (c.b.pocketChart u) = (D).light u 0 := by
  obtain ⟨l, a⟩ := g.anchor (d := d) hw hu
  rw [← a.obs, m.chart.pad_at, a.light g.zero]
  rw [a.light g.zero]
  exact g.root hu

/-! ## An active gap -/

structure Live (g : Tether c y Y p) (d : Side) (u : K4) (h : K) : Prop extends
    (g.skate d).Active d u h where
  rows : u ∈ p.rows

namespace Live
variable {g} (a : g.Live d u h)
include a

theorem price : Price c.fee h := g.zone a.zone

theorem src : Knotting c y Y u (g.rider u 0) := g.mounted (g.core a.rows)

theorem dst : Knotting c y Y (g.fly u h) (g.rider u h) :=
  g.endpoint (g.core a.rows) a.price

theorem child : (D).kid u h = g.fly u h := g.kid_eq a.price

theorem lit : 0 < c.wing.chart.light (g.rider u h) := a.endpt

theorem shift [ArcTheory] {t z} (i : Shift p t z u v) : g.Live d v h where
  rows := i.dst
  zone := a.zone
  root := g.root i.dst
  endpt := (i.levels g a.zone).2.1 ▸ a.endpt
  sign := a.sign
  guard := (i.levels g a.zone).2.2 ▸ a.guard

theorem ne : h ≠ 0 := right_ne_zero_of_mul a.sign.ne'

variable [Jump]

theorem transmission :
    (d = .minus ∧ (g.rider u h).2 ≤ (g.rider u 0).2 ∧
      0 < c.wing.warp.minus (c.wing.warp.bend (g.rider u h))) ∨
    (d = .plus ∧ (g.rider u 0).2 ≤ (g.rider u h).2 ∧
      0 < c.wing.warp.plus (c.wing.warp.bend (g.rider u h))) := by
  have hY := a.sign
  rw [g.orientation, mul_assoc, ← g.delta_Y (g.core a.rows) a.price] at hY
  cases d <;> simp [Side.sign] at hY
  · exact .inr ⟨rfl, le_of_Y a.src.toSite a.dst.toSite rfl hY.le, a.guard⟩
  · exact .inl ⟨rfl, le_of_Y a.dst.toSite a.src.toSite rfl hY.le, a.guard⟩

theorem send : Signals.sends c.toPattern (c.switch (g.rider u h).1)
    (g.rider u h).2 (g.rider u 0).2 := by
  rcases a.transmission with ⟨-, b, k⟩ | ⟨-, b, k⟩
  · exact .inl ⟨g.rising.minus a.dst.pure k, b⟩
  · exact .inr ⟨g.rising.plus a.dst.pure k, b⟩

omit a [Jump] in
private theorem abs_flip (c : Coil) (h : K) : |Knot.sign c * h| = |h| := by
  unfold Knot.sign
  split <;> simp

theorem bound : |h| ≤ 6 * c.ℓ := by
  have e := g.extent (a := g.rider u h) a.rows rfl a.lit
  rwa [g.delta_Y (g.core a.rows) a.price, abs_flip] at e

theorem inside : disc c.fee h ⊆ (D).zone := by
  intro k hk
  have m := g.sector.valid
  have h₁ := (mem_disc.mp hk).abs_lt m.length.low
  rw [abs_of_pos m.ℓ_pos, abs_lt] at h₁
  change -(10 * c.ℓ) ≤ k ∧ k ≤ 10 * c.ℓ
  constructor <;> linarith only [h₁, abs_le.mp a.bound]

theorem gap (hx : min (u 2) (g.fly u h 2) ≤ c.floor) :
    1e-4 * c.ℓ * |h| ≤ g.fly u h 2 - u 2 := by
  have low : c.depth (g.rider u h) ≤ c.floor ∨ c.depth (g.rider u 0) ≤ c.floor := by
    rw [a.src.depth, a.dst.depth]
    exact (min_le_iff.mp hx).symm
  have w := g.rising.gap a.lit (g.lamp a.rows) rfl a.send low
  rwa [a.src.depth, a.dst.depth, abs_sub_comm, g.delta_Y (g.core a.rows) a.price,
    abs_flip, le_sub_comm] at w

theorem strict (hx : min (u 2) (g.fly u h 2) ≤ c.floor) :
    u 2 < g.fly u h 2 :=
  sub_pos.mp (lt_of_lt_of_le
    (mul_pos (mul_pos (by norm_num) g.sector.valid.ℓ_pos) (abs_pos.mpr a.ne)) (a.gap hx))

variable {H : ℝ}

theorem charge (hx : min (u 2) (g.fly u h 2) ≤ c.floor)
    (e : Low H h) : Low (H + c.fee) (g.fly u h 2 - u 2) := by
  have pos : 0 < 1e-4 * c.ℓ * |h| :=
    mul_pos (mul_pos (by norm_num) g.sector.valid.ℓ_pos) (abs_pos.mpr a.ne)
  have lc : Low 0 (1e-4 : K) := low_small (by norm_num)
  have z := (lc.mul g.sector.valid.length.low).mul e.abs
  rw [zero_add, add_comm] at z
  exact z.of_abs_le (by rw [abs_of_pos pos]; exact (a.gap hx).trans (le_abs_self _))

omit a [Jump] in
private theorem cutoff (g : Tether c y Y p) : 2e-7 * c.diam ≤ c.floor := by
  refine mul_le_mul_of_nonneg_right ?_ g.sector.valid.diam_pos.le
  unfold Signals.cut Signals.C
  split <;> norm_num

theorem step [ArcTheory] {t z} (i : Shift p t z u v) :
    c.Step (g.fly u h + ![t, z, 0, Y]) (u + ![t, z, 0, Y]) := by
  have k := a.shift i
  refine ⟨g.label v, (g.rider v h).2, (g.rider v 0).2, k.lit, g.lamp k.rows,
    i.pocket g a.price, (i.pocket g Price.zero).trans (by rw [g.start (g.land a.rows)]), ?_⟩
  exact k.transmission.imp And.right And.right

theorem legal [ArcTheory] : c.Leg u ((D).kid u h) := by
  rw [a.child]
  exact {
    outer := g.band a.rows
    inner := g.fly_band (g.land a.rows) (g.thin a.price)
    shallow hx := a.strict (hx.trans (cutoff g))
    steps := ⟨Y, g.turn, fun _ _ => a.step ⟨a.rows, rfl⟩⟩
  }

theorem edge (e : ExactPrice H h) (e' : c.fee ≤ H)
    (low : u 2 ≤ 1e-8 * c.diam ∨ g.fly u h 2 ≤ 1e-8 * c.diam) :
    u 2 < g.fly u h 2 ∧ ExactPrice (H + c.fee) (g.fly u h 2 - u 2) := by
  have hx := le_trans (min_le_iff.mpr low) (le_trans
    (mul_le_mul_of_nonneg_right (by norm_num) g.sector.valid.diam_pos.le)
    (cutoff g))
  exact ⟨a.strict hx, g.x (g.core a.rows) e' e.price, a.charge hx e.low⟩

/-! ### Same branch

For a child near depth zero, the direction constraint fixes
the sign of the depth slope. Hence by the parabola the child
angle is fixed up to strictly better than length price, even
moving the observation in the patch.
-/

omit [Jump] in
theorem low (hx : High (2 * c.fee) (g.fly u h 2)) :
    c.depth (g.rider u h) ≤ c.floor := by
  rw [a.dst.depth]
  exact Site.shallow g.spun.toTuned hx

theorem signed (hx : High (2 * c.fee) (g.fly u h 2)) :
    (d = .minus ∧ 0 ≤ g.alt u h) ∨ (d = .plus ∧ g.alt u h ≤ 0) := by
  have i := a.dst
  have h₁ := i.safe.depth i.wavy
  have e : (c.chord y).vel (g.rider u h) = c.vel (g.rider u h) := by
    rw [Coil.vel, i.center_eq]
  rw [Chord.Y, ← i.place.play, ← Coil.Y, ← alt, e] at h₁
  have lc : Low 0 (1e-4 : K) := low_small (by norm_num)
  have m := g.sector.valid
  have ht := (h₁.high (lt_add_of_pos_right _ m.buffer_pos)).abs_lt
    (by simpa using lc.mul m.length.low : Low c.fee (1e-4 * c.ℓ))
  rw [abs_of_pos (mul_pos (by norm_num) m.ℓ_pos), abs_lt] at ht
  have k := g.rising.glint a.lit
  have hy : 0 < c.vel (g.rider u h) 3 := lt_of_lt_of_le (by norm_num) k.vel_y.1
  have hb : 0 < 2 * bend c.b y :=
    mul_pos (by norm_num) (lt_of_lt_of_le (by norm_num) i.rise.bend.1)
  rcases a.transmission with ⟨d₁, -, f⟩ | ⟨d₁, -, f⟩
  · refine .inl ⟨d₁, ?_⟩
    by_contra! hz
    linarith only [ht, k.right (g.rising.minus i.pure f) (a.low hx),
      mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hb hz) hy]
  · refine .inr ⟨d₁, ?_⟩
    by_contra! hz
    linarith only [ht, k.left (g.rising.plus i.pure f) (a.low hx),
      mul_pos (mul_pos hb hz) hy]

omit [Jump] in
theorem residual (hx : High (2 * c.fee) (g.fly u h 2)) :
    High (2 * c.fee)
      (bend c.b y * (g.alt u h ^ 2 - g.alt u 0 ^ 2) - u 2) := by
  rw [two_mul] at hx ⊢
  convert (g.parabola (g.core a.rows) a.price a.price).sub hx using 1
  ring

variable (j : g.Live d v k)
include j

omit [Jump] in
theorem move : High c.fee (g.alt u 0 - g.alt v 0) := by
  rw [alt, alt, a.src.angle, j.src.angle, sub_sub_sub_cancel_right]
  exact high_angle ((Stool.high_y a.rows j.rows).mono g.rates'.s₀)

omit a j [Jump] in
private theorem like {x y : K}
    (h : (0 ≤ x ∧ 0 ≤ y) ∨ (x ≤ 0 ∧ y ≤ 0))
    (l : Low H (x - y)) : Low (2 * H) (x ^ 2 - y ^ 2) := by
  rw [sq_sub_sq, two_mul]
  refine (l.of_abs_le ?_).mul l
  rw [abs_le]
  rcases h with h | h
  · rw [abs_of_nonneg (add_nonneg h.1 h.2)]; constructor <;> linarith only [h]
  · rw [abs_of_nonpos (add_nonpos h.1 h.2)]; constructor <;> linarith only [h]

theorem cross
    (hx : High (2 * c.fee) (g.fly u h 2)) (hy : High (2 * c.fee) (g.fly v k 2)) :
    High c.fee (h - k) := by
  have dh := (Stool.high_x a.rows j.rows).mono g.rates'.r₀
  have bb := a.src.bend_price
  have da : High (2 * c.fee)
      (bend c.b y * (g.alt u 0 ^ 2 - g.alt v 0 ^ 2)) := by
    rw [sq_sub_sq, two_mul]
    have p := (g.alt_price (g.core a.rows) .zero).add (g.alt_price (g.core j.rows) .zero)
    simpa only [zero_add] using bb.price.mul_high (p.mul_high (a.move j))
  have w : High (2 * c.fee)
      (bend c.b y * (g.alt u h ^ 2 - g.alt v k ^ 2)) := by
    convert (((a.residual hx).sub (j.residual hy)).add dh).add da using 1
    ring
  have ma : High c.fee (g.alt u h - g.alt v k) := by
    by_contra l
    have la := like (H := c.fee) (x := g.alt u h) (y := g.alt v k) (by
      rcases a.signed hx with ⟨rfl, ax⟩ | ⟨rfl, ax⟩
      · rcases j.signed hy with ⟨-, ay⟩ | ⟨f, _⟩
        · exact .inl ⟨ax, ay⟩
        · cases f
      · rcases j.signed hy with ⟨f, _⟩ | ⟨-, ay⟩
        · cases f
        · exact .inr ⟨ax, ay⟩) l
    exact (bb.low.mul la) (by rwa [zero_add])
  rw [← one_mul (h - k), ← sign_mul_sign c.toCoil, mul_assoc, mul_sub ε,
    ← g.delta_alt (g.core a.rows) a.price, ← g.delta_alt (g.core j.rows) j.price,
    sub_sub_sub_comm]
  simpa only [zero_add] using (price_sign c.toCoil).mul_high (ma.sub (a.move j))

end Live

/-! ## Motion through the taper

We need joint width of markers as we vary both observation
and angular gap. Use depth cost at most that of the parent,
and at most that of the depth gap plus overhead. This
naturally uses the direction constraint in the case of
very narrow taper: a very shallow illuminated child forces
the observation even closer to zero.
-/

def ticket (u : K4) (h : K) (H : ℝ) : Stool where
  x := g.fly u h 2
  y := g.fly u h 3
  r := min p.r (H + c.fee + c.ζ)
  s := c.fee + c.ζ
  t := 0

variable {H : ℝ}

theorem Live.width [Jump] {g : Tether c y Y p} (a : g.Live d u h)
    (e : Low H h) (l : c.fee ≤ H) :
    c.Plausible (g.ticket u h H) where
  depth := le_min g.width.depth (by linarith only [l])
  angle := le_rfl
  taper := by
    refine (g.width.taper_at g.rates'.nonneg a.rows).child g.width.depth
      (by linarith only [l]) ?_
    intro cut low
    have h₁ := (g.rising.glint (g.lamp a.rows)).depth
    rw [a.src.depth] at h₁
    have hx : min (u 2) (g.fly u h 2) ≤ c.floor :=
      (min_le_right ..).trans (Site.shallow g.spun.toTuned low)
    exact ⟨(g.spun.narrow cut).1.trans h₁, (a.strict hx).le, a.charge hx e⟩

theorem carry [ArcTheory] [Jump] (hu : u ∈ p.rows) (hv : v ∈ p.rows)
    (l : c.fee ≤ H) (hh : Price H h) (hk : High (H + c.ζ) (k - h)) :
    g.fly v k ∈ (g.ticket u h H).rows := by
  have wz := le_add_of_nonneg_right (a := H) g.rates'.nonneg
  have hp := hh.mono l
  have kp := price_of_mem hp (mem_disc.mpr (hk.mono (l.trans wz)))
  constructor
  · change High (min p.r (H + c.fee + c.ζ)) (g.fly v k 2 - g.fly u h 2)
    rw [← g.kid_eq kp, ← g.kid_eq hp]
    have a := g.flight.variation_x (g.core hu) (g.core hv)
      (Stool.high_x hv hu) ((Stool.high_y hv hu).mono g.width.angle) l hh
    rw [add_comm _ H, ← add_assoc] at a
    have j := g.flight.step_x (g.core hv) hp (l.trans wz) hk
    rw [add_right_comm] at j
    simpa only [sub_add_sub_cancel] using (j.mono (min_le_right ..)).add a
  · change High (c.fee + c.ζ) (g.fly v k 3 - g.fly u h 3)
    rw [g.angular (g.land hu) (g.thin hp), g.angular (g.land hv) (g.thin kp), add_sub_add_comm]
    exact ((Stool.high_y hv hu).mono g.width.angle).add (hk.mono (by gcongr))

section
variable [ArcTheory] [Jump] [ElemTheory]

omit [Jump] in
theorem root_hol : Hol (fun u => (D).light u 0) p.rows := by
  intro u hu hw
  exact (sharp g.spun g.width hu hw
    (fun _ ht => g.mounted (g.core (hw ht)))).light

theorem active_hol (a : g.Live d u h) (e : ExactPrice H h) :
    disc (H + c.ζ) h ⊆ (D).zone ∧
    Hol (Function.uncurry (D).light) (p.rows ×ˢ disc (H + c.ζ) h) ∧
    Hol (Function.uncurry (D).guard) (p.rows ×ˢ disc (H + c.ζ) h) ∧
    Hol (Function.uncurry (D).kid) (p.rows ×ˢ disc (H + c.ζ) h) := by
  have l : c.fee ≤ H := by
    by_contra! lt
    exact e.low (a.price.high lt)
  have sub := disc_anti (l.trans (le_add_of_nonneg_right g.rates'.nonneg))
    (x := h)
  let b := p.rows ×ˢ disc (H + c.ζ) h
  have land : b ⊆ g.shortBox :=
    fun _ hx => ⟨g.core hx.1, price_of_mem a.price (sub hx.2)⟩
  have hol : Hol (Function.uncurry g.fly) b := g.fly_hol.mono (land.trans g.sub)
  have r : ∀ x : K → K4 × K, Arc x → Set.MapsTo x delta b →
      Sharp c.toCoil y (fun t => g.rider (x t).1 (x t).2) := by
    intro x hx hw
    refine sharp g.spun (a.width e.low l) (hol hx hw) ?_
      (fun _ ht => g.endpoint (land (hw ht)).1 (land (hw ht)).2)
    exact fun _ ht => g.carry a.rows (hw ht).1 l e.price (hw ht).2
  refine ⟨sub.trans a.inside, ?_, ?_, ?_⟩
  · intro x hx hw
    exact (r x hx hw).light
  · intro x hx hw
    cases d
    · exact (r x hx hw).plus
    · exact (r x hx hw).minus
  · exact hol.congr fun _ hx => (g.kid_eq (land hx).2).symm

/-! ## All the slide and ping checks -/

variable {B : Type} {w : B → Wing K}

include m in
theorem good [TransferTheory] [FilterTheory]
    (hw : ∀ i, c.Holds (w i)) (hm : ∀ i, Made (ruling (w i)))
    (hb : b ≤ c.ζ) :
    (D).Good c.b.pocketChart (ruling ∘ w) p d b c.fee c.ζ c.Leg where
  ruled := g.ruled m hb
  light_lifts := (g.light_lifts m).mono g.zone_sub
  guard_lifts := (g.guard_lifts m).mono g.zone_sub
  kid_lifts := g.kid_lifts
  pos_lifts := g.pos_lifts
  markers_eq hu hx hy hh := (g.levels hu hx hy (g.zone hh)).2
  kid_eq hu hx hy := g.kid_axial hu (rows hu hx hy) hx hy
  light _ _ := g.spun.chart_legal.light _
  guard _ _ := by
    cases d
    · exact g.spun.warp_legal.plus _
    · exact g.spun.warp_legal.minus _
  pad i _ hu := g.pad (hw i) (hm i) hu
  anchor i _ hu _ := g.anchor (hw i) hu
  price _ a := g.zone a.zone
  legal hu a := Live.legal ⟨a, hu⟩
  root_hol := g.root_hol
  hol hu a := g.active_hol ⟨a, hu⟩

end

theorem earn [ArcTheory] [Jump] [MeridianTheory] [PocketTheory]
    {B : Type} {w : B → Ruling} {m : DSL.Move} {f : Ping}
    (z : (g.skate m.side).Yield c.b.pocketChart w p m c.fee c.ζ c.Leg f) :
    f.Short c.b.pocketChart p c.ζ (gapCost c.fee m) c.fee c.diam c.Leg c.Tangent
      (rideOp w m) := by
  have A : ∀ u ∈ p.rows, ∀ h, f.weight u h ≠ 0 → g.Live m.side u h :=
    fun _ hu _ n => ⟨z.active hu n, hu⟩
  have L := le_gapCost c.fee m
  refine {
    toSpec := z.spec
    le_gap := L
    ride _ := g.ride z.child
    gap hu n := by
      have i := A _ hu _ n
      rw [z.child, i.child]
      exact i.edge (z.spec.exact_price hu n) L
    slope hu n := by
      have i := A _ hu _ n
      rw [z.child, i.child]
      exact g.transverse z.child hu i.price i.lit
    cross hu n hx hv m := by
      have i := A _ hu _ n
      have j := A _ hv _ m
      rw [z.child, i.child] at hx
      rw [z.child, j.child]
      exact i.cross j hx
  }

end Tether
end

section

open ZoomCalc T.Glide Echo DSL
open Silo.Tabs (ruling)

/-- Short chord ping. If we ever encounter the wing on the patch,
we can use a tether for the whole movement test. -/
theorem echoTheory [ArcTheory] [Jump] [MeridianTheory] [PocketTheory]
    [ElemTheory] [TransferTheory] [FilterTheory] [SlideTheory] [ChartTheory] :
    Echo where
  short := by
    intro _ B c w p m b h held made hp land hm nn le
    by_cases see : ∃ i, ∃ u ∈ p.rows, Visible ((w i).chart.pad (c.b.pocketChart u))
    · obtain ⟨i, u, hu, hv⟩ := see
      obtain ⟨y, Y, g⟩ :=
        Tether.encounter h hp hu (land hu) (held i) (made i).chart (visible_iff.mp hv)
      have l : b ≤ c.ζ := by linarith only [le, nn]
      have mat := Tether.materials (held i) (made i)
      obtain ⟨f, z⟩ := SlideTheory.yield (g.good mat held made l) made hm nn l
      exact ⟨_, g.earn z⟩
    · apply Echo.Short.of_zero (le_gapCost _ _)
      intro i f _ u hu
      have k : flare m.root ((ruling (w i)).chart.pad (c.b.pocketChart u)) = 0 :=
        by_contradiction (fun n => see ⟨i, u, hu, m.root, n⟩)
      rw [rideOp, DSL.Move.op, Chart.push, k, zero_mul]

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.Geo.echoTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo
