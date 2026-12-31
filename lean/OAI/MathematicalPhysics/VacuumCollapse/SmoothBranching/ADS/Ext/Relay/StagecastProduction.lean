module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim.Show
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Cellar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.Show
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Mount
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Mount
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Invite
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.FacetLock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.ExtraSmall
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastTiny
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim.Receipt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Ending
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Blend
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.Performance
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Pact
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.LauncherKettle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Voices
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.EpochMill
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.EpochPair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.AngleMixed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastTruck
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Closing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastClimate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastCoda
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Theater
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastPrism
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.RangeRally
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Production

An assembly point for the relay geometry.

* Early choices. Cf. `Card` and `Decisions`.
* Assembling the layers through the pairing checks.
* Probe families. Continue the argument of `Theater`
  to get even the `Climate` result.

The conclusion concerns
calls under specific admissibility hypotheses (which
for `Climate` include the `Covers` test in the giving
clause); the assembly theorems here are still conditional
on contracts as usual.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay

set_option autoImplicit false

noncomputable section

public section

namespace Production

variable [Request] [Design]

/-! ## Grain

The small **fixed** geometric features may be chosen
at a different scale than that of the evolution. Here
we meet all the requirements for them; the evolution scale
has to be sufficiently small compared to these features.
-/

section
variable [Forecast] [Block] [Bridge.Favor] [Wall.Favor] [Pole.Lode]

theorem grain_available :
    ∃ _ : Grain, Grain.Bite ∧ Bridge.ReadyFavor ∧ Wall.ReadyFavor ∧ Pole.Eligible := by
  apply PreGrains.exists
  refine preGrains_bite.and (PreGrains.and ?_ (PreGrains.and ?_ Pole.invite))
  · exact Bridge.Favor.preparation.mono (fun _ h => ⟨h⟩)
  · exact Wall.Favor.preparation.mono (fun _ h => ⟨h⟩)

@[instance_reducible, expose] def grain : Grain := grain_available.choose

attribute [local instance] grain

theorem bite : Grain.Bite := grain_available.choose_spec.1

theorem ready_bridge : Bridge.ReadyFavor := grain_available.choose_spec.2.1

theorem ready_wall : Wall.ReadyFavor := grain_available.choose_spec.2.2.1

theorem eligible : Pole.Eligible := grain_available.choose_spec.2.2.2

end

/-! ## Separator -/

section
variable [Grain]

@[instance_reducible, expose] def peaks [Block] : Peaks where
  mid := Bridge.mount Grain.p
  wall := Wall.mount Grain.p

attribute [local instance] peaks

variable [Block]

theorem peaks_ok : Peaks.OK := ⟨Bridge.mount_ok, Wall.mount_ok Grain.pos⟩

theorem mounts_bridge : Bridge.Mounts := ⟨rfl⟩

theorem mounts_wall : Wall.Mounts := ⟨rfl⟩

end

/-! ## Piecing together the seven layers -/

variable [Forecast] [Block]

section
variable [Rim.Show] [Fly.Show] [Bridge.Show] [Wall.Show] [Pole.Show]

@[instance_reducible, expose] def pieces : PiecerAll where
  cast
    | .rim => ⟨Rim.Show.piece⟩
    | .fly => ⟨Fly.Show.piece⟩
    | .arc => ⟨Arch.showPiece⟩
    | .bridge => ⟨Bridge.Show.bridge⟩
    | .mate => ⟨Bridge.Show.mate⟩
    | .wall => ⟨Wall.Show.piece⟩
    | .pole => ⟨Pole.Show.piece⟩

attribute [local instance] pieces

theorem fit_rim : Rim.Fit := ⟨rfl⟩

theorem fit_fly : Fly.Fit := ⟨rfl⟩

theorem fit_arc : Arch.Fit := ⟨rfl⟩

theorem fit_bridge : Bridge.Fit := ⟨rfl, rfl⟩

theorem fit_wall : Wall.Fit := ⟨rfl⟩

theorem fit_pole : Pole.Fit := ⟨rfl⟩

end

/-! ## Margin -/

variable [Geod.Theory] [Grain] [Peaks]
variable [Fly.Ceiling] [Wallet.Hone]
variable [Bridge.Favor] [Bridge.ReadyFavor] [Wall.Favor] [Wall.ReadyFavor]
variable [Pole.Lode] [Pole.Eligible]

theorem margin_available :
    ∃ _ : Margin, (ExtraSmall ∧ Fly.Small) ∧
      (Bridge.Honored ∧ Wall.Honored) ∧ Pole.Invited ∧ Wallet.Fine := by
  apply Prepares.exists
  refine (ExtraSmall.prepares.and ?_).and
    ((Prepares.and ?_ ?_).and (Pole.Eligible.prepares.and Wallet.Hone.prepares))
  · exact ⟨_, Fly.Ceiling.pos, fun _ h => ⟨h⟩⟩
  · exact Bridge.ReadyFavor.preparation.mono (fun _ h => ⟨h⟩)
  · exact Wall.ReadyFavor.preparation.mono (fun _ h => ⟨h⟩)

@[instance_reducible, expose] def margin : Margin := margin_available.choose

attribute [local instance] margin

theorem extra_small : ExtraSmall := margin_available.choose_spec.1.1

theorem fly_small : Fly.Small := margin_available.choose_spec.1.2

theorem honor_bridge : Bridge.Honored := margin_available.choose_spec.2.1.1

theorem honor_wall : Wall.Honored := margin_available.choose_spec.2.1.2

theorem invited : Pole.Invited := margin_available.choose_spec.2.2.1

theorem fine : Wallet.Fine := margin_available.choose_spec.2.2.2

end Production

end

/-! ## Performances -/

section
namespace Production
open Theater ZoomCalc Stage Silo

variable [Request] [Design] [Forecast] [Block]
variable [Aperture] [Vista] [Bell] [Rider] [PiecerAll]
variable [Rim.Receipt] [Arch.Single]

public theorem unary [Fly.ReelEnd] [Bridge.Dressed] [Wall.Kettle] [Pole.Mill] : Unary where
  score
    | .rim => Rim.Receipt.score
    | .fly => Fly.ReelEnd.score
    | .arc => Arch.Single.score
    | .bridge => Bridge.Dressed.bridge
    | .mate => Bridge.Dressed.mate
    | .wall => Wall.Kettle.score
    | .pole => Pole.Mill.score

variable [Fly.Blend] [Bridge.Gala] [Wall.Voices] [Pole.Pair]

private theorem years [AlmanacTables] [Zoom] [Desk] [Calendar] : ∀ r : Role, r.Years
  | .rim => Rim.Receipt.years
  | .fly => Fly.Blend.years
  | .arc => Arch.Single.years
  | .bridge => Bridge.Gala.yearsBridge
  | .mate => Bridge.Gala.yearsMate
  | .wall => Wall.Voices.years
  | .pole => Pole.Pair.years

/-- Last pairing checks (except `Finale`).
Just eight inter-layer checks, see `Borders`. -/
public theorem era [Arch.Hip] [Arch.Joint] [Pole.Mixed] [Cash] [Unary] : Era where
  years := years
  duets := by
    intro _ _ _ _ r h
    cases r with
    | rim => exact Rim.Receipt.duets
    | fly => exact (h rfl).elim
    | arc => exact Arch.Hip.duets
    | bridge => exact Bridge.Gala.duetsBridge
    | mate => exact Bridge.Gala.duetsMate
    | wall => exact Wall.Voices.duets
    | pole => exact Pole.Pair.duets
  mixed := by
    intro _ _ _ _
    exact allMixed years {
      rim_fly := exchange Fly.Blend.mixed
      rim_arc := exchange Arch.Joint.mixed
      arc_bridge := Bridge.Gala.archBridge
      arc_mate := Bridge.Gala.archMate
      bridge_mate := Bridge.Gala.duet
      bridge_wall := exchange Wall.Voices.bridge
      mate_wall := exchange Wall.Voices.mate
      wall_pole := Pole.Mixed.yes
    }

end Production
end

/-!
## Lighting in more kinds of weather

Continuing `Theater`. Now aiming for the stronger
criteria of `Climate`.

We begin with quiet probes of year zero. Cf. ADS
`rell`, in particular the refinement at the annulus,
`rgeo` and initialization in `rattach`. In speaking
of width and cost, remember that a cheaper fee means
a wider disc, hence a *stronger* condition on a field.
So getting a rebate is good — but by no means
automatic! We substantiate the rebate by appeal to
the criteria with `Pays` (including `Ember`).

1. `rebate`: keep all the bandwidth but get
   a cheaper geometry fee. Thus automatic pose
   checks on the quiet aperture, by the isotropic
   result in `Spark`.
2. `privilege`: seek an even cheaper geometry
   fee; we need this in order to *iterate* probe
   movements through narrowing quiet apertures
   (ruling moves). We can give back some bandwidth
   since we'll use the result for staves only.

We ask this for the layers other than the glide layer
(and before final polar filling). The
demanding feature of quiet probes is that we keep
the relative width even as annular level runs very
low. At the very low levels it's
only for gliders that we really have to deal
with such probes. Below we see what is needed
for the other layers (for these weather checks).
-/

section
namespace Theater
open ZoomCalc Stage Silo
open Spark Stave DSL Room.Zones

/-! ## Prices -/

section
open scoped XPay
variable [Request] [Design] [Forecast] [Zoom]

-- `torch` for the rebate, `soft` for privilege,
-- `oil` for a slack width/level fee used in the latter.

private abbrev torch (y : Slip) : ℝ := y.x / y.page.v 244.1
private abbrev oil (y : Slip) : ℝ := y.x / y.page.v 244.47

private def rebate (y : Slip) (t : Toll) : Toll :=
  {t with charge := torch y}

private def privilege (y : Slip) (t : Toll) : Toll :=
  {t with charge := soft y, cap := t.fee}

private structure PricesHere (y : Slip) : Prop where
  wide : y.year.η * c 60 ≤ soft y
  soft_pos : 0 ≤ soft y
  fee : 1000 * y.year.η ≤ soft y
  soft_le : soft y ≤ oil y
  step : 1000 * oil y ≤ Wage.step y.year
  spend : 1000 * soft y ≤ torch y
  cap : 1000 * y.year.uCap ≤ torch y
  gap : 1000 * oil y ≤ Wage.quiet y.year 0
  quiet : torch y ≤ Wage.quiet y.year 0
  charge : torch y ≤ y.year.charge
  standard : torch y ≤ y.x / y.page.v 243
  W : y.dialPrices.W ≤ oil y

variable {y : Slip}

private theorem prices_here (h : y.Cut) (start : y.age = 0) : PricesHere y := by
  constructor
  case W =>
    simp only [Slip.dialPrices, D.Dial.fees, start, beq_self_eq_true, ↓reduceIte]
    xpay y.pos [h.page]
  all_goals try unfold soft
  all_goals xpay y.pos [h.page]

private theorem PricesHere.broad (p : PricesHere y) :
    soft y ≤ torch y :=
  (le_mul_of_one_le_left p.soft_pos (by norm_num)).trans p.spend

private theorem PricesHere.low_W (p : PricesHere y) (x : K)
    (low : y.dial.Hdiam / 1000 ≤ x) :
    Low (oil y) x := by
  have sc : Calendar.Stamp y.dialPrices.W y.dial.W := Calendar.Tag.mon _
  refine (sc.low.mono p.W).of_abs_le ?_
  rw [abs_of_pos sc.pos]
  have c42 : (2000 : K) ≤ c 42 := by
    exact_mod_cast (show (2000 : ℝ) ≤ c 42 from by eprice [])
  have h : (1000 : K) ≤ (c 42 : K)/2 := by linarith only [c42]
  exact le_trans (by
    unfold D.Dial.Hdiam
    rw [le_div_iff₀ (by norm_num), mul_comm]
    exact mul_le_mul_of_nonneg_right h sc.pos.le)
    (low.trans (le_abs_self _))

variable [Block] [Desk] [Calendar]

private structure Lighting (y : Slip) : Prop extends PricesHere y where
  start : y.age = 0
  capital : Capital y
  dw : Calendar.dw = 1
  ample : s 700 ≤ oil y

private theorem lighting (p : Capital y) (start : y.age = 0) : Lighting y := by
  have h := prices_here p.tailored.toCut start
  have d : Calendar.dw = 1 := p.patterns.d_cases.elim (fun _ => by omega) (·.1)
  exact ⟨h, start, p, d, by eprice [p.patterns.x_base, d]⟩

variable [AlmanacTables] [Bell]

private structure Budget (y : Slip) (w : ℝ) (r : Year.Rank) (k : Crop) (t : Toll) :
    Prop where
  wide₀ : 0 ≤ t.wide
  wide : t.wide ≤ oil y
  fee : 0 ≤ t.fee
  charge : torch y ≤ t.charge
  cap : 100*t.cap ≤ torch y - 10^46*(torch y / 10^51)
  cap₀ : 0 ≤ t.cap
  lower : t.cap + 100*t.wide + 10^49*(torch y / 10^51) ≤ torch y
  rebate : Fees (rebate y t) 0 y w k r
  privilege : Fees (privilege y t) 0 y w k r

private theorem Lighting.budget {w : ℝ} {r k t}
    (p : Lighting y) (hw : 0 ≤ w) (lo : w ≤ s 650) (ok : y = Calendar.slip 0)
    (ne : r ≠ 4) (early : r ≤ 8)
    (room : Roomy t 0 y w k r)
    (pay : Means y w k r t) :
    Budget y w r k t := by
  have η : t.η = y.year.η := by
    rcases room.rate with ⟨i, e, _, sched⟩
    have : i = 0 := e.elim id id
    rw [this, ← ok] at sched
    rcases sched with e | ⟨-, e⟩ <;> rw [← e] <;> rfl
  have nonneg : 0 ≤ t.η := le_trans (by eprice [Calendar.dw_nonneg]) pay.η.le
  have fee : 0 ≤ t.fee := pay.fee.elim (fun e => e ▸ nonneg) (fun e => e.2.ge)
  have low : t.fee ≤ y.year.η :=
    (pay.fee.elim (fun e => e.le) (fun e => e.2.le.trans nonneg)).trans pay.η_bound
  have wide : t.wide ≤ soft y := (mul_le_mul_of_nonneg_right low (by positivity)).trans p.wide
  have cap := (mul_le_mul_of_nonneg_left pay.cap (by norm_num)).trans p.cap
  refine {
    wide₀ := mul_nonneg fee (by positivity)
    wide := wide.trans p.soft_le
    fee := fee
    charge := p.standard.trans (le_trans ?_ room.charge)
    cap := by linarith only [cap, p.soft_pos, p.broad]
    cap₀ := fee.trans pay.cap_fee
    lower := by linarith only [cap, wide, p.spend, p.soft_pos]
    rebate := .inr ⟨ne, early, p.start, lo, η, fee, pay.cap_fee, cap,
      pay.fee, p.broad, p.charge, pay.cap⟩
    privilege := .inr ⟨ne, early, p.start, lo, η, fee, le_rfl,
      (mul_le_mul_of_nonneg_left low (by norm_num)).trans p.fee, pay.fee,
      le_rfl, p.broad.trans p.charge, pay.cap_fee.trans pay.cap⟩
  }
  eprice [Calendar.dw_nonneg, hw, p.capital.tailored.finer_pos, y.pos]

end

/-! ## Changing priced probes -/

section
variable [Zoom]

/-- Place tests indifferent to geometry cost. -/
private theorem relocate {r : Gear} {f : K → Half K} {s : Bool}
    {x stamp a} (h : Place r s f x stamp a) (b : ℝ) :
    Place {r with b} s f x stamp a := by
  refine { h with hazy := { h.hazy with route := ?_ } }
  obtain ⟨_, _, route, go⟩ := h.hazy.route
  exact ⟨_, _, route, fun j hj =>
    let z := go j hj
    ⟨z.hit, z.g, z.det, z.diagonal⟩⟩

/-- Can raise back geometry cost. -/
private theorem restore {c : Costume K} {w b : ℝ} {x σ}
    (h : Charged w false c x σ) (hb : c.gear.b ≤ b) (d : ℝ) :
    Charged w false {c with gear := {c.gear with b}, h := d} x σ :=
  { h with
    cut := fun e _ ha => h.cut e (relocate ha c.gear.b)
    lease := by
      intro e y hy near fixed u hu a bright pos
      have near' z (hz : z ∈ delta) : High (1000*c.gear.b) (y z - x z) :=
        (near z hz).mono (mul_le_mul_of_nonneg_left hb (by norm_num))
      obtain ⟨a, e, place, echo⟩ := h.lease e hy near' fixed u hu a bright pos
      exact ⟨a, e, relocate place b, echo⟩ }

private theorem spend {E : Type} [Prices E] [Sub E] {a b : ℝ} {x : K → E}
    (h : Moves a x) (le : b ≤ a) : Moves b x :=
  fun t ht => (h t ht).mono le

private theorem softness {z : Hush} {v : K → K} {x : K → K4} {a b : ℝ}
    (hx : (fun t => (v t, x t)) ∈ z.quiet a) (le : b ≤ a) :
    Soft b (Passport.calm ∘ v) ∧ Soft b x := by
  have hv : Arc v := hx.1.fst
  refine ⟨⟨arc_pi_iff.mpr ?_, ?_⟩, hx.1.snd, fun t ht => ((hx.2.2.1 t ht).mono le).snd⟩
  · intro i
    fin_cases i
    · exact Arc.const 0
    · exact Arc.const 0
    · exact hv
  · intro t ht
    refine high_pi_iff.mpr ?_
    intro i
    fin_cases i
    · change High _ ((0 : K)-0)
      rw [sub_zero]; exact High.zero
    · change High _ ((0 : K)-0)
      rw [sub_zero]; exact High.zero
    · exact ((hx.2.2.1 t ht).mono le).fst

end

/-! ## From palette brightness to level price -/

section
variable [Zoom]

private theorem light_level {x : K} (h : bright x) : Bright x := by
  obtain ⟨n, hn⟩ := h
  refine ⟨1 / 2^(n+1), by positivity, ?_⟩
  simp only [map_div₀, map_one, map_pow, map_ofNat]
  rw [div_le_iff₀' (by positivity)]
  by_contra! low
  apply hn
  rw [flare, K.smoothTransition.zero_of_nonpos (sub_nonpos.mpr low.le)]
  simp

private theorem prelight {c : Chart K} (h : c.Legal) {x} (hx : bright (c.pad x)) :
    ∃ a, Bright (c.light a) ∧ c.pos a = x := by
  have hp := positive (light_level hx)
  have : ∃ j, 0 < c.share j x := by
    by_contra! no
    have le : (1 : K) ≤ 0 := by
      rw [← h.sum_share hp]
      exact Finset.sum_nonpos (fun j _ => no j)
    exact not_lt_of_ge le one_pos
  obtain ⟨_, hj⟩ := this
  exact ⟨_, by rw [h.light_back hp hj]; exact light_level hx, h.pos_back hp hj⟩

-- Coming back from Sky later, in ruling estimates
-- on the original stave (in one parameter).

private theorem cheap_chart [ArcTheory] {c : Costume K}
    (en : Entry c.sky) (hb : 0 ≤ c.gear.b) (e : Bool) :
    Wing.Quality c.gear (fun v : Unit → K => (c.stave (v ())).wing e) := by
  let key := fun v : Unit → K => v ()
  have m : Mild (Passport.calm ∘ key) := by
    refine Mild.pi ?_
    intro i
    fin_cases i
    · exact Mild.const (0 : K)
    · exact Mild.const (0 : K)
    · exact (Mild.id (A := Unit → K)).apply ()
  change Wing.Quality _ (fun v => ((c.pull key).stave v).wing e)
  rw [← c.pull_sky_calm key]
  exact (en.stave.wing e).comp m hb

variable [Request] [Design] [Forecast] [Block] [PiecerAll] [Desk] [Calendar]

-- Bright pad: can find a light point; even on the rim
-- get a lower bound on level, at the slack fee.

private theorem coarse {g : Hall K} {y : Slip}
    (hw : Lighting y) (hd : Calendar.Stamp Calendar.dw g.d)
    (hpos : 0 < (hush g y).width)
    {p : Province} {a : Take} (belt : Seatbelt p a)
    (ne : a.role ≠ .fly) (hall : a.b.hall = g) (year : a.b.slip = y)
    (e : Bool) (leg : ∀ v, (((a.stave v).wing e).chart).Legal) :
    (hush g y).coarse (oil y) (fun v => Tabs.ruling ((a.stave v).wing e)) := by
  intro v x hx
  obtain ⟨c, lit, rfl⟩ := prelight (leg v) hx
  change Bright ((a.half e v).light c) at lit
  let x := (a.half e v).win.pos c
  have here : a.Places x := belt.places (belt.haze (.inl lit))
  constructor
  · refine ⟨.inl ?_, ?_⟩
    · exact hall ▸ here.level
    · intro r hr
      exact le_trans (hall ▸ here.off)
        ((map_zero K.real).symm.trans_lt (K.real_strictMono (lt_trans (by norm_num) hr))).le
  · intro _
    have paid : Low (oil y) (g.level x) := by
      by_cases near : g.level x ≤ 2 * g.d ^ s 612
      · have rim := (near_role here.region (by rw [hall]; exact near)).resolve_right ne
        apply hw.low_W
        rw [← year, ← hall]
        exact (here.rim rim).1
      · have sc := hd.pow (s 612)
        refine (sc.low.mono (le_trans ?_ hw.ample)).of_abs_le ?_
        · eprice [hw.dw]
        rw [abs_of_pos sc.pos]
        refine le_trans ?_ (le_abs_self _)
        linarith only [not_le.mp near, sc.pos]
    exact paid.of_abs_le ((le_add_of_nonneg_left hpos.le).trans (le_abs_self _))

end

/-! ## Year zero -/

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell]
variable [Rider] [PiecerAll] [Press]

section
variable [AlmanacTables] [Zoom] [Desk] [Calendar]

private structure Startup (p : Province) (o : Order) : Prop
    extends Run p o, o.Warm where
  audit : Audit o.e.y

namespace Startup
variable {p : Province} {o : Order}
variable (h : Startup p o) {a : Take} {d : Bool}
include h

private theorem lighting : Lighting o.e.y.b.slip :=
  Theater.lighting h.audit.capital h.warm.2.1

private theorem year : o.e.y.b.slip = Calendar.slip 0 := by
  rw [h.order.1.y.edition.slip, h.warm.1]

private theorem same (d) : o.e.day d = o.e.y := by
  cases d
  · rfl
  · exact (h.order.1.solo (by rw [h.solo]; rfl)).symm

private theorem plays (ha : o.Called d a) : a.At o.e.y o.toll :=
  h.same d ▸ ha.toAt

private theorem budget (ha : o.Called d a) (ne : a.role ≠ .fly) :
    Budget o.e.y.b.slip o.e.y.w a.role.rank a.crop o.toll := by
  have room := (h.plays ha).roomy
  rw [(h.plays ha).eq] at room
  refine h.lighting.budget h.order.1.y.nonneg h.warm.2.2.1 h.year
    (fun eq => ne (Role.rank_injective eq))
    (h.layers d _ ha.outer) ?_ (h.audit.means (.inl room))
  rwa [← h.warm.1]

private theorem pays_less (ha : o.Called d a) (ne : a.role ≠ .fly) :
    a.Pays o.e.y (rebate o.e.y.b.slip o.toll) := by
  refine ⟨ha.plays, (h.plays ha).eq, ?_⟩
  rw [(h.plays ha).eq, h.warm.1]
  exact (h.budget ha ne).rebate

private theorem cheap (ha : o.Called d a) (ne : a.role ≠ .fly) :
    Cheap o.toll.wide (torch o.e.y.b.slip) (a.booth (rebate o.e.y.b.slip o.toll)) :=
  ⟨(h.budget ha ne).lower,
    le_mul_of_one_le_left (h.lighting.soft_pos.trans h.lighting.broad) (by norm_num)⟩

private theorem plumb [LampTheory] {q}
    (hq : Wage.quiet o.e.y.b.slip.year 0 ≤ q) :
    o.muffler.Plumb o.e.y.b.hall.ann q (s 610) (oil o.e.y.b.slip) := by
  have lamp : Lamp o.e.y.b.hall o.e.y.b.slip := by
    rw [h.order.1.y.hall, h.year]
    exact LampTheory.lamp h.province (by rw [← h.year]; exact h.lighting.start)
  have tiny : 1000 * (s 620 : ℝ) ≤ s 700 := by eprice []
  have zero : 0 ≤ (s 700 : ℝ) := by positivity
  have gap := h.lighting.gap.trans hq
  exact lamp.plumb (by linarith only [zero, h.lighting.ample, gap])
    (tiny.trans h.lighting.ample) gap

variable [Ember]

private theorem entry (ha : o.Called d a) (ne : a.role ≠ .fly) :
    Entry (a.booth (rebate o.e.y.b.slip o.toll)) :=
  (Ember.dressed h.province h.order.1.y (h.pays_less ha ne)).entry

-- Motion check: glider via `Finale`; otherwise privilege
-- pricing, without having to pull a bandwidth result back
-- from there.

private theorem heat [LampTheory] [QuietTheory] [Unary] [Era] [ArcTheory]
    (ha : o.Called d a)
    {H} (hH : 0 ≤ H) (hW : H ≤ o.toll.wide)
    {q} (hq : Wage.quiet o.e.y.b.slip.year 0 ≤ q)
    (e : Bool) :
    Boost (o.muffler.series q (Wage.step o.e.y.b.slip.year)) H
      (fun v => Tabs.ruling ((a.stave v).wing e)) := by
  have eq := (h.plays ha).eq
  by_cases ne : a.role = .fly
  · unfold Order.muffler
    rw [← eq]
    exact h.finale.heat h.order.1.y h.warm ne (h.plays ha)
      hH hW q (by rwa [eq]) e
  have b := h.budget ha ne
  have cheap : a.Pays o.e.y (privilege o.e.y.b.slip o.toll) := by
    refine ⟨ha.plays, eq, ?_⟩
    rw [eq, h.warm.1]
    exact b.privilege
  have m := h.lighting
  have wing := cheap_chart (Ember.dressed h.province h.order.1.y cheap).entry m.soft_pos e
  have pl := h.plumb hq
  exact QuietTheory.boostCheap (k := fun v => Tabs.ruling ((a.stave (v ())).wing e))
    pl m.step hH (hW.trans b.wide) m.soft_pos m.soft_le m.soft_pos m.soft_le b.fee
    wing.chart wing.warp
    (coarse m (by rw [h.order.1.y.hall]; exact h.house.d) pl.width
      (h.belt ha) ne (by rw [eq]) (by rw [eq]) e
      (fun v => wing.chart.legal (fun _ => v)))

end Startup

-- Now testing through a hush probe, in the
-- `calm` frame.

private structure Night (p : Province) (o : Order) (v : K → K) (x : K → K4) :
    Prop extends Startup p o where
  path : openQuiet o.e.y.b v x

namespace Night
variable {p : Province} {o : Order} {v : K → K} {x : K → K4}
variable (h : Night p o v x) {a b : Take} {d d' : Bool} {i : Bool} {B : Bond K}
include h

private theorem opens (ha : o.Called d a) : openQuiet a.b v x := by
  rw [(h.plays ha).eq]
  exact h.path

private abbrev stamp (y : Slip) : Stamps :=
  softStamp (torch y / 10^51) (torch y)

variable [Ember] [Spark.Theory]

private theorem charged_sky (ha : o.Called d a) (ne : a.role ≠ .fly) :
    Charged o.toll.wide false ((a.booth o.toll).pull (Passport.calm ∘ v)) x
      (stamp o.e.y.b.slip) := by
  have ⟨hv, hx⟩ := softness h.path.1 h.lighting.quiet
  have b := h.budget ha ne
  exact restore ((h.entry ha ne).charged b.wide₀ (h.cheap ha ne) hv hx)
    b.charge (a.costume o.toll).h

private theorem gentle (ha : o.Called d a) (ne : a.role ≠ .fly) :
    Cloaked o.toll ((a.costume o.toll).pull v) x ∧
    Gentle o.toll ((a.costume o.toll).pull v) x := by
  rw [← Costume.pull_sky_calm]
  have ⟨hv, hx⟩ := softness h.path.1 h.lighting.quiet
  have b := h.budget ha ne
  have pos := h.lighting.soft_pos.trans h.lighting.broad
  have rich : 10^49 * (torch o.e.y.b.slip / 10^51) ≤ torch o.e.y.b.slip := by
    linarith only [pos]
  have enough : o.toll.cap ≤ torch o.e.y.b.slip - 10^46*(torch o.e.y.b.slip / 10^51) :=
    (le_mul_of_one_le_left b.cap₀ (by norm_num)).trans b.cap
  have ch := h.charged_sky ha ne
  refine ⟨⟨_, ch, ?_⟩, _, ch, ?_⟩
  · intro e α place
    have q := (h.entry ha ne).quiet (e := e) rich hv hx
      (relocate place (torch o.e.y.b.slip))
    exact ⟨spend hx.2 (show o.toll.cap ≤ _ from by linarith only [enough, pos]),
      fun _ => spend q.head enough, fun _ => spend q.gradient enough⟩
  · intro e α place lit
    have q := (h.entry ha ne).quiet (e := e) rich hv hx
      (relocate place (torch o.e.y.b.slip))
    exact spend (q.dir lit) b.cap

private theorem cloak (ha : o.Called d a) :
    Cloaked o.toll ((a.costume o.toll).pull v) x := by
  by_cases fly : a.role = .fly
  · exact h.finale.quiet h.order.1.y h.warm fly (h.plays ha) v x (h.opens ha)
  · exact (h.gentle ha fly).1

/-- Same day, two cheaply lit. -/
private theorem cheaply (u : Union o d a d b i B) (na : a.role ≠ .fly) (nb : b.role ≠ .fly) :
    Double o.toll.wide ((a.costume o.toll).pull v) ((b.costume o.toll).pull v) i (B.pull v) x := by
  have ha := u.first
  have hb := u.second
  have ⟨hv, hx⟩ := softness h.path.1 h.lighting.quiet
  have pa := h.pays_less ha na
  have pb := h.pays_less hb nb
  have duet : a.Duet b (rebate o.e.y.b.slip o.toll) i B :=
    u.reprice na (by rw [h.same d]; exact pa) (by rw [h.same d]; exact pb)
  have crew := Ember.paired h.province h.order.1.y h.order.1.y pa pb duet.pledge
  have sync := crew.synced (h.entry ha na) (h.entry hb nb) (h.budget ha na).wide₀
    (h.cheap ha na) (h.cheap hb nb) hv hx
  rw [← Costume.pull_sky_calm, ← Costume.pull_sky_calm (b.costume _)]
  refine ⟨_, _, _, h.charged_sky ha na, h.charged_sky hb nb, ?_⟩
  intro e c d pc pd
  exact sync e (relocate pc (torch o.e.y.b.slip)) (relocate pd (torch o.e.y.b.slip))

variable [Unary] [Era]

-- Pairing through poses with the chosen bond. If neither
-- is a glider, can use rebate pricing on both because
-- the bond is good through repricing (`cheaply`).

private theorem double (u : Union o d a d' b i B) :
    Double o.toll.wide ((a.costume o.toll).pull v) ((b.costume o.toll).pull v) i (B.pull v) x := by
  have localDay : d = d' ∧ b.cell < a.cell ∧ a.crop = b.crop ∧ a.short = b.short :=
    u.versus.resolve_right (fun n => Bool.noConfusion (h.solo.symm.trans n.1))
  obtain ⟨rfl, lt, crop, short⟩ := localDay
  have rank : b.role.rank ≤ a.role.rank := Year.Cell.rank_le lt.le
  by_cases fly : a.role = .fly
  · by_cases both : b.role = .fly
    · exact (u.fly fly both).2 rfl (by rw [h.same d]; exact h.warm) v x (h.opens u.first)
    have rim : b.role = .rim := by
      rw [fly] at rank
      generalize b.role = r at *
      cases r
      · rfl
      · exact (both rfl).elim
      all_goals exfalso; revert rank; decide
    rw [u.clear (fun e => both (e.symm.trans fly))]
    exact h.finale.rim h.order.1.y h.warm fly rim (h.plays u.first) (h.plays u.second)
      crop short v x (h.opens u.first) (h.gentle u.second both).2 i
  · by_cases second : b.role = .fly
    · -- No encounters
      obtain ⟨_, qa, _⟩ := h.cloak u.first
      obtain ⟨_, qb, _⟩ := h.cloak u.second
      refine ⟨_, _, _, qa, qb, ?_⟩
      intro e c d pc pd
      have pos := (h.belt u.first).place (t := o.toll) v pc
      have pos' := (h.belt u.second).place (t := o.toll) v pd
      rw [second] at rank pos'
      have rim := (near_role pos pos').resolve_right fly
      rw [rim] at rank
      exact ((by decide : ¬ Role.fly.rank ≤ Role.rim.rank) rank).elim
    · exact h.cheaply u fly second

private theorem tests : Tests o (Passport.calm ∘ v) x := by
  refine tests_calm ?_ h.double
  intro d a ha
  obtain ⟨_, ch, line⟩ := h.cloak ha
  exact ⟨⟨_, _, ch⟩, fun _ => .inr ⟨_, ch, line⟩⟩

end Night

private theorem Run.startup [Cash] {p o} (h : Run p o) (w : o.Warm) : Startup p o :=
  ⟨h, w, Cash.audit h.province h.order.1.y⟩

end

/-! ## Echo probes -/

section
variable [AlmanacTables] [Zoom] [Desk] [Calendar]
variable {p : Province} {o : Order} {a : Take} {d : Bool}
variable (h : Run p o)
include h

private theorem Run.valid (ha : o.Called d a) : a.Valid p :=
  ⟨ha.plays, (o.e.day d).i, (o.e.day d).w, by rw [ha.eq]; exact h.day d⟩

variable [Ember]

private theorem Run.entry_at (ha : o.Called d a) : Entry (a.booth o.toll) :=
  (Ember.dressed h.province (h.day d) ha.pays).entry

-- Echo probes; no need to impose that the observer
-- itself follows an arc.

private theorem Run.echo [RepriseTheory] [Spark.Theory] {v}
    (layers : ∀ d, (o.lot d).All (fun r => Coda (o.e.day d).b r v))
    (x : K4) :
    Tests o v (fun _ => x) := by
  have path {d a} (ha : o.Called d a) : a.Coda v := by
    rw [Take.Coda, ha.eq]
    exact layers d _ ha.outer
  refine ⟨?_, ?_⟩
  · intro d a ha
    have en := h.entry_at ha
    obtain ⟨_, r⟩ := RepriseTheory.single h.province (h.valid ha) en (path ha)
    exact ⟨en.single r _ _, fun _ => .inl ⟨⟨x, rfl⟩, _, r⟩⟩
  · intro d a d' b i B u
    have ea := h.entry_at u.first
    have eb := h.entry_at u.second
    obtain ⟨_, _, e, f, cancel⟩ := RepriseTheory.double h.province
      (h.valid u.first) (h.valid u.second) ea eb u.duet.concord (path u.first) (path u.second)
    have pair := Ember.paired h.province (h.day _) (h.day _)
      u.first.pays u.second.pays u.duet.pledge
    exact pair.double ea eb e f cancel _ _

end

/-! ## Lane probes -/

variable [Grain] [Peaks] [Loom] [Facia] [Keel]

section
variable [AlmanacTables] [Zoom] [Desk] [Calendar]

private abbrev Funded (o : Order) (v : K → K) (x : K → K4) : Prop :=
  ∀ d, Tabs.Solid Tabs.arc (fun u => (o.e.day d).b.nom (v u) (x u))

private structure Parade (p : Province) (o : Order) (j : VenueLane) (z : KV 4 → K) : Prop
    extends Run p o, o.Lane j z

namespace Parade
variable {p : Province} {o : Order} {j : VenueLane} {z : KV 4 → K}
variable {a b : Take} {d d' : Bool}
variable (h : Parade p o j z)
include h

omit [Loom] [Facia] [Keel] in
private theorem zero : o.toll.wide = 0 := by
  rw [Toll.wide, h.fee, zero_mul]

omit [Loom] [Facia] [Keel] in
private theorem chosen (ha : o.Called d a) :
    a.crop = j.crop ∧ 6 ≤ a.role.rank ∧ j.chooses a.role.rank :=
  ⟨ha.crop.trans (h.crop d), h.layers d _ ha.outer⟩

variable [Rally]

private theorem runs : j.Runs o.e.coupon Calendar.slow z :=
  Rally.runs h.province h.order.1 j h.paid

private theorem courses (ha : o.Called d a) :
    j.Courses o.e.coupon Calendar.slow z a o.toll :=
  Rally.courses h.province h.order.1 j h.paid d h.cap ha.toAt
    (h.chosen ha).1 (h.chosen ha).2.2

private theorem boost (ha : o.Called d a) {H} (lo : 0 ≤ H) (hi : H ≤ o.toll.wide) (e : Bool) :
    Boost ⟨fun _ => j.probes o.e.coupon Calendar.slow z⟩ H
      (fun v => Tabs.ruling ((a.stave v).wing e)) := by
  rw [le_antisymm (hi.trans h.zero.le) lo]
  exact fun _ => ⟨_, h.runs.test, .rfl, .rfl, (h.courses ha).works e⟩

-- For pose tests, lean on the strong zero-bandwidth
-- clauses of `Era`. Special case wall vs pole via
-- `Prism` (uses specifics of the probe families).

variable {v : K → K} {x : K → K4} (money : Funded o v x)
  (path : (fun u => (v u, x u)) ∈ j.probes o.e.coupon Calendar.slow z)
include money path

variable [Era]

private theorem gloss (ha : o.Called d a) :
    let c := (a.costume o.toll).pull v
    Charged o.toll.wide false c x (glaze c) := by
  have solid : Tabs.Solid Tabs.arc (fun u => a.b.nom (v u) (x u)) := by
    rw [ha.eq]
    exact money d
  rw [h.zero]
  exact {
    arc := (h.runs.test.arc _ path).snd
    fixed := fun e => Bool.noConfusion e
    nom := solid
    lease := (h.courses ha).lease h.cost _ path
    cut := fun e {_} place => (h.roleAt ha).splendid (h.chosen ha).2.1 h.cap v x e place
  }

private theorem tests [Prism] : Tests o (Passport.calm ∘ v) x := by
  refine tests_calm ?_ ?_
  · intro d a ha
    exact ⟨⟨false, _, h.gloss money path ha⟩, fun low =>
      ((by decide : ¬ (6 : Year.Rank) ≤ 4) ((h.chosen ha).2.1.trans low)).elim⟩
  · intro d a d' b i B u
    refine ⟨_, _, _, h.gloss money path u.first, h.gloss money path u.second, ?_⟩
    rw [h.zero]
    obtain ⟨crop, high, use⟩ := h.chosen u.first
    obtain ⟨crop', high', use'⟩ := h.chosen u.second
    by_cases either : EitherRole a.role b.role .wall .pole
    · have ne : a.role ≠ b.role := by
        rcases either with ⟨e, f⟩|⟨e, f⟩ <;> rw [e, f] <;> decide
      rw [u.clear ne]
      exact Prism.sparkle h.province h.order.1 u.versus either h.cap
        u.first.toAt u.second.toAt j z h.paid use use' crop crop' h.cost _ path i
    · exact u.duet.sparkles high high' either h.cap v x

end Parade
end

/-! ## All the probes -/

variable [Cash] [Ember] [Spark.Theory] [Era] [Unary]
  [RepriseTheory] [Prism] [Rally]

variable [AlmanacTables] [Zoom] [Desk] [Calendar]
variable {p : Province} {o : Order}

private theorem Run.tests (h : Run p o) {a} (extra : o.Extra a) :
    Tests o (fun u => (a u).1) (fun u => (a u).2) := by
  obtain ⟨policy, nom⟩ := extra
  cases policy with
  | awake path => exact h.awake path
  | echo layers => exact h.echo layers _
  | @lane j z b ready path =>
    simp only [Passport.base_calm] at nom
    exact Parade.tests (v := fun u => (b u).1) (x := fun u => (b u).2)
      ⟨h, ready⟩ nom path
  | @hush b w path =>
    simp only [Passport.base_calm] at nom
    exact Night.tests (v := fun u => (b u).1) (x := fun u => (b u).2)
      ⟨h.startup w, path, nom false⟩

variable [Head] [Producer] [LampTheory] [QuietTheory] [ArcTheory]
  [D.Geo.Widget] [T.Disk.Engine]

/-- All the weather alternatives, and motions. -/
private theorem Run.warranty (h : Run p o) : o.Warranty p where
  give cover := by
    apply Producer.give h.province h.order
    apply h.lit
    intro q hq
    obtain ⟨a, ha, eq⟩ := cover q hq
    exact ⟨_, _, h.tests ha, eq⟩
  lane ready := by
    intro d x hx H lo hi e
    obtain ⟨_, ha, _, eq⟩ := Producer.cast h.province h.order hx
    rw [eq]
    exact Parade.boost ⟨h, ready⟩ ha lo hi e
  hush warm q hq := by
    intro d x hx H lo hi e
    obtain ⟨_, ha, _, eq⟩ := Producer.cast h.province h.order hx
    rw [eq]
    exact (h.startup warm).heat ha lo hi hq e

end Theater
end

/-! ## The licensing checks -/

section
namespace Production
open ZoomCalc Stage Silo
open Theater Room.Zones

variable [Request] [Design] [Forecast] [Block]
variable [T.Ridge] [T.Glide.Loop] [T.Glide.Cap] [Aperture] [Vista]
  [T.Bridge.Outlook] [Bell] [Geod.RoundTheory] [Margin] [Rider] [Province.Trust]

private theorem housed [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} (hp : p.OK) :
    House p := by
  have h := hp.depot
  refine ⟨h.d_eq.symm ▸ Calendar.stamp_scale, h.d_small.trans (by norm_num),
    by rw [mul_comm]; exact h.quiet, ?_⟩
  obtain ⟨_, e⟩ := h.echo
  apply e.regular.mono
  apply mul_le_mul_of_nonneg_left _ Calendar.dw_nonneg
  change 1e50 * (s 581 : ℝ) ≤ s 610
  eprice []

variable [PiecerAll] [Press] [Fly.Closing]

private theorem run [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {o : Order}
    (hp : p.OK) (ho : o.OK p) : Run p o :=
  ⟨hp, ho, housed hp, Fly.Closing.finale hp⟩

variable [Cash] [Era] [Unary]

public theorem gaslamp : Gaslamp where
  awake hp ho := (run hp ho).aware

public theorem climate [Grain] [Peaks] [Loom] [Facia] [Keel] [Head]
    [Ember] [Spark.Theory] [RepriseTheory] [Prism] [Rally]
    [Producer] [LampTheory] [QuietTheory] [ArcTheory] : Climate where
  warranty hp ho := (run hp ho).warranty

end Production
end

public section

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Relay.Production.grain
  SmoothBranching.ADS.Ext.Relay.Production.bite
  SmoothBranching.ADS.Ext.Relay.Production.ready_bridge
  SmoothBranching.ADS.Ext.Relay.Production.ready_wall
  SmoothBranching.ADS.Ext.Relay.Production.eligible
  SmoothBranching.ADS.Ext.Relay.Production.peaks
  SmoothBranching.ADS.Ext.Relay.Production.peaks_ok
  SmoothBranching.ADS.Ext.Relay.Production.mounts_bridge
  SmoothBranching.ADS.Ext.Relay.Production.mounts_wall
  SmoothBranching.ADS.Ext.Relay.Production.pieces
  SmoothBranching.ADS.Ext.Relay.Production.fit_rim
  SmoothBranching.ADS.Ext.Relay.Production.fit_fly
  SmoothBranching.ADS.Ext.Relay.Production.fit_arc
  SmoothBranching.ADS.Ext.Relay.Production.fit_bridge
  SmoothBranching.ADS.Ext.Relay.Production.fit_wall
  SmoothBranching.ADS.Ext.Relay.Production.fit_pole
  SmoothBranching.ADS.Ext.Relay.Production.margin
  SmoothBranching.ADS.Ext.Relay.Production.extra_small
  SmoothBranching.ADS.Ext.Relay.Production.fly_small
  SmoothBranching.ADS.Ext.Relay.Production.honor_bridge
  SmoothBranching.ADS.Ext.Relay.Production.honor_wall
  SmoothBranching.ADS.Ext.Relay.Production.invited
  SmoothBranching.ADS.Ext.Relay.Production.fine
  SmoothBranching.ADS.Ext.Relay.Production.unary
  SmoothBranching.ADS.Ext.Relay.Production.era
  SmoothBranching.ADS.Ext.Relay.Production.gaslamp
  SmoothBranching.ADS.Ext.Relay.Production.climate

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay
