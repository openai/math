module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Sampling
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Table
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.ReferenceAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Basket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlForwardRadius
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.Weather
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Waters
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Envelopes
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Radii
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.Cov
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.CameraFacts
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSOutwardHouseTiny
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.PRSControlForwardTravelJacobian
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Setting up the comparison

For PRS III.G.

* Select concrete comparison data for the generic coefficient table.
  We organize this data as a `Course`. Even the part `Course.Start`
  without the metric of the rough problem is useful; it just compares
  two linearizations (pattern, base) and gives the slow wave.
  The additional data in `Run` also compares with the
  linearization at that metric. Its actual fields match the models to negligible
  error in all derivatives (this doesn't require internal smoothness!).
* Apply pattern theory to these data: we can run the table at
  any exterior or box point, with the relevant phases of the leading
  profiles on the apertures. See `Seat`, `Start.observe`.
* Payoff for the reference operator: levels, sizes and full conormal
  estimates (`ReferenceAPI`).
* Set up sweeps for sampling, with a linearized carrier in an exterior
  patch, or with the exact radar beat in a box. This needs a little bit
  of buffer vs. the coefficient estimates!
* Apply sampling to recover the spin cancellation. For this cancellation we don't
  need to exploit detailed profile equations.
* Also apply to low frequency tests against an odd packet. Here we
  only ask for veiled estimates at the finer scales (`Swell`).
  Window placement (`window`) will also be useful on particular tests
  against an even response.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow

section
open Ultra Stab.Laser Stab.Laser.Focus WJ Filter Set EAlg House
open Cyl (Fabric IsCd Echo cdGauge)
open Render (grav VField)
open scoped Real Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

/-! ## Data for the comparison -/

/-- Auxiliary choices for the calibrated coefficient comparison.
`H` is the metric needing rough solve; `r` the chamber rim.
`param` is the model target for the pattern. -/
structure Course extends Theater where
  b : Bool
  pat : Hy Pattern
  radars : Hy (UnitID → Radar)
  param : Hy (X → Reduced.Param)
  H : Hy Fabric
  r : Hy ℝ

namespace Course
variable (c : Course)

def play : Script c.scale Reduced.qform where
  baseP := Boiler.calParam c.b c.site.g c.site.T
  base := outU c.b c.site.g
  p := c.param
  u := c.pat.U
  v := c.pat.V

lemma G [UIdx] : c.play.G = c.pat.g := rfl

lemma G₀ [UIdx] : c.play.G₀ = outA c.b c.site.g := rfl

structure Start : Prop where
  one : Reduced.qform.form 1 = Reduced.form
  envelopes : Envelopes
  radii : Radii
  online : c.Online
  report : c.desk.Report
  canon : Pattern.Canon c.toLoc c.b c.pat
  radar : Radar.All c.toLoc c.b c.pat c.radars
  update (x : Hy X) : Ev (x ∈ Way.field) →
    SmoothJetAt c.scale.sub (c.scale.a ^ 2) (c.param - c.play.baseP) x

namespace Start
variable {c} (h : c.Start)
include h

lemma raw [UIdx] : c.play.raw = outP c.b c.site.g c.site.T := by
  unfold Script.raw
  rw [h.one]
  rfl

lemma drift_eq [UIdx] : c.play.drift = drift c.site c.b := by
  unfold Script.drift
  rw [h.raw]
  rfl

lemma slow [UIdx] : c.play.slow = reference c.site c.b c.pat := by
  rw [Script.slow, h.drift_eq]
  rfl

end Start

structure Run : Prop extends c.Start where
  weight : c.desk.WeightOK c.radius
  gust : c.desk.Gust c.H c.radius
  std : Std 1 c.r
  rim : Ev (c.r ∈ Icc 0.120 0.130)
  physical (x : Hy X) : Ev (x ∈ Way.field) →
    Gone c.scale x (outU c.b c.H - freeze c.pat.U 0) ∧
    Gone c.scale x (Boiler.calParam c.b c.H c.site.T - c.param) ∧
    Ev (Reduced.form.resid (Boiler.calParam c.b c.H c.site.T x, j2 (outU c.b c.H) x) = 0)

lemma Run.comparison {c : Course} {o : Obi c.scale} {A : Hy (X → Ten ℝ × Ten ℝ)}
    (h : c.Run) (hx : Ev (o.x ∈ Way.field)) (s : c.play.Bright o A) :
    Gone c.scale o.x (outP c.b c.H c.site.T - freeze c.play.model 0) ∧
      ‖c.play.error (o.x, 0)‖ ≺[c.scale.poly] 1 := by
  obtain ⟨u, p, v⟩ := h.physical _ hx
  have k := s.matching p u
  rw [h.one] at k
  exact k v

/-! ## The bench data -/

lemma view {x : Hy X} (hx : Ev (x ∈ Way.field)) : Desk.fieldOfView x :=
  hx.mono fun hx => le_trans (le_of_lt hx) (by norm_num)

namespace Bench
variable {D : Desk} (h : D.Report)
include h

private lemma smooth {f : Hy VField} {b : Bool} (hf : Ev (IsCd ∞ f)) (x : Hy X) :
    Ev (ContDiffAt ℝ ∞ (House.outParam b D.d f (grav D.base)) x) := by
  filter_upwards [h.rawOK.cd_d, h.rawOK.cd_base, h.base.good, hf] with i d u g a
  exact contDiffAt_outParam le_rfl (d.contDiffAt (putAt_ne _ _)) (a.contDiffAt (putAt_ne _ _))
    ((Render.grav_isCd g u).contDiffAt (putAt_ne _ _))

private lemma cd_origin : Ev (IsCd ∞ (-gau D.d D.base)) := by
  filter_upwards [h.base.good, h.rawOK.cd_d, h.rawOK.cd_base] with i g d u
  exact (gau_isCd g d u).neg

lemma cal {x : Hy X} (b : Bool) (hx : Desk.fieldOfView x) :
    SmoothJetAt (Budget.level 1) 1 (Boiler.calParam b D.base D.d) x :=
  ⟨h.param le_rfl h.d (fun j => (Tiny.cdn j).neg (h.base.gau h.d j))
     h.base.grav _ hx, fun _ => smooth h (cd_origin h) x⟩

lemma update {x : Hy X} (b : Bool) (hx : Desk.fieldOfView x)
    {β : Hy VField} {A : Hy ℝ} {B : Budget} (l : Budget.level 1 ≤ B)
    (cd : Ev (IsCd ∞ β)) (bound : ∀ j : ℕ, β ≲g[B, cdGauge j] A) :
    SmoothJetAt B A
      (House.outParam b D.d (-gau D.d D.base - β) (grav D.base) -
        Boiler.calParam b D.base D.d) x := by
  have c := cd_origin h
  have t : (1 : ℕ∞ω) ≤ ∞ := by decide
  refine ⟨fun j => h.param_sub l j (h.rawOK.cd_d.mono fun d => d.of_le t)
    (c.mono fun c => c.of_le t) ?_ ?_ ?_ _ hx, fun _ => ?_⟩
  · simp only [sub_self]
    exact (Tiny.cdn _).zero
  · exact ((Tiny.cdn _).neg (bound _)).congr (.of_forall fun [_] => by
      rw [sub_right_comm, sub_self, zero_sub])
  · simp only [sub_self]
    exact (Tiny.cdn _).zero
  · filter_upwards [smooth h (b := b) ((c.and cd).mono fun a => a.1.sub a.2) x,
      (cal h b hx).sm] with _ s t
    exact s.sub t

lemma vacuum : CdNegl D.K (grav D.base) :=
  CdNegl.congr h.fade_negl.grav (h.rawOK.vac_exact.mono fun e => by rw [e, sub_zero])

lemma residual [CovAPI] {B : Budget} {g : Hy Fabric} {x : Hy X}
    (f : D.Film B g) (b : Bool) (hx : Desk.fieldOfView x) :
    Ev (Reduced.form.resid (Boiler.calParam b g D.d x, j2 (outU b g) x) = 0) := by
  filter_upwards [f.slice, hx, (f.cost 2).tiny_isCd, h.rawOK.cd_d] with _ s hx p d
  exact out_resid_zero (s _ _ hx) (p.contDiffAt (putAt_ne _ _))
    ((d.contDiffAt (putAt_ne _ _)).of_le (by decide))

end Bench

private lemma smooth_near (p : Reduced.Param) (u : Ten ℝ) (h : Reduced.Good u) :
    ∀ᶠ z in 𝓝 (p, u), Reduced.qform.Smooth z :=
  ((Reduced.isOpen_good.preimage continuous_snd).eventually_mem h).mono fun _ g =>
    Reduced.qform_smooth g

lemma Start.base {c} (h : Start c) {x : Hy X} (hx : Ev (x ∈ Way.field)) : c.play.Base x := by
  have hx := view hx
  have d := h.report
  obtain ⟨z, e⟩ := d.view hx
  refine ⟨⟨d.base.outU _ hx, fun _ => ?_⟩, Bench.cal d _ hx,
    _, (d.param_base e _).prod (d.base.U e _), ?_⟩
  · filter_upwards [d.rawOK.cd_base, d.base.slice, hx] with i u s x
    exact contDiffAt_outU le_rfl (s _ _ x) (u.contDiffAt (putAt_ne _ _))
  · filter_upwards [d.raw.slice, e.hz] with i s z
    exact smooth_near _ _ (good_outU (s c.b _ z))

section
variable [Envelopes] [Radii] [Reduced.ReducedAPI] [WeatherAPI]

lemma start {w : Theater} (s : w.Online) {b : Bool} {P : Hy Pattern}
    (hp : Pattern.Canon w.toLoc b P) {d : Hy (UnitID → Radar)}
    (hd : Radar.All w.toLoc b P d) :
    Start ⟨w, b, P, d, Boiler.calParam b w.site.g w.site.T, 0, 0⟩ := by
  refine ⟨Reduced.qform_one, inferInstance, inferInstance, s, s.cert.toRawOK.report, hp, hd, fun x _ => ?_⟩
  exact JAt.zero.congr (.of_forall (.of_forall fun _ => sub_self _))

/-- Choosing a course for actual rough solve. Use canonical representation;
let the basket dictate the model gauge target and just take base stress.
The arena phase and profiles will come directly from the pattern. -/
lemma run [CovAPI] {w : Theater} (s : w.Online)
    (weight : w.desk.WeightOK w.radius)
    {G H : Hy Fabric}
    (gust : w.desk.Gust G w.radius)
    (vac : CdNegl w.site.K (grav G)) (basket : Basket w G)
    (per : Ev (Echo w.site.ticks H)) (e : CdNegl w.site.K (H - G))
    (b : Bool)
    {r : Hy ℝ} (std : Std 1 r) (rim : Ev (r ∈ Icc 0.120 0.130))
    (canonical : ∀ P : Hy Pattern, Pattern.Bank w.toLoc b P →
      Pattern.Canon w.toLoc b (P.toCanon w.site b))
    (radar : ∀ P : Hy Pattern, Pattern.Canon w.toLoc b P → ∃ d, Radar.All w.toLoc b P d) :
    ∃ P d p, Run ⟨w, b, P, d, p, H, r⟩ := by
  obtain ⟨g, n, -, a⟩ := basket
  obtain ⟨β, cd, bound, f⟩ := a.gauge
  obtain ⟨P, hp, m⟩ := a.chamber b
  have k := canonical P hp
  obtain ⟨d, hd⟩ := radar _ k
  have t := s.cert.toRawOK.report
  have F := t.gust gust
  refine ⟨_, d, House.outParam b w.desk.d (-gau w.desk.d w.desk.base - β) (grav w.desk.base),
    ⟨Reduced.qform_one, inferInstance, inferInstance, s, t, k, hd, fun _ hx =>
      Bench.update t b (view hx) w.level_le_sub cd bound⟩, weight,
    t.gust_transfer weight.cover gust per e, std, rim, ?_⟩
  intro x hx
  have Xv := view hx
  have E := t.fade F e
  have V := t.fade F n
  have B := t.fade V.left (e.trans n.symm)
  refine ⟨Gone.trans (Gone.of (B.outU b Xv)) (Gone.symm (Gone.of ?_)),
    Gone.symm (Gone.of ?_), Bench.residual t E.left b Xv⟩
  · intro j
    refine ⟨?_, Tiny.strict_one (m x hx j)⟩
    filter_upwards [(V.left.outU b Xv j).cd, (k.edge x hx).smooth] with _ u v
    have l : (j : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
    exact ((freeze_cd (v 0)).of_le l).sub u
  · refine t.param_tiny w.level_le_poly F.d (CdNegl.refl _ _)
      (fun j => (Tiny.cdn j).neg (E.left.gau F.d j)) ?_ ?_ b Xv
    · exact (f.add (B.gau_same F.d)).congr (.of_forall fun [_] => by abel)
    · exact (Bench.vacuum t).sub ((CdNegl.congr (CdNegl.add E.grav vac)
        (.of_forall (sub_add_cancel ..))))

end
end Course

/-! ## Observations -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {σ : Hy (X → X)}

section
variable {b : Budget} {q : Hy (X → ℝ)} {m : Hy ℝ} {f : Hy (Room → E)}

lemma veil_at :
    Veil b σ q m f ↔ ∀ θ : Hy ℝ,
      SmoothJetAt b m (fun z => f (σ z.1, z.2 - q z.1)) (0, θ) := by
  constructor
  · intro h θ
    refine ((h θ).congr_point (.of_forall (neg_add_cancel _).symm)
      |>.comp_add_left (-(0, θ))).congr ?_
    exact .of_forall (.of_forall fun _ => by simp)
  · intro h θ
    refine ((h θ).congr_point (.of_forall (add_zero _).symm)
      |>.comp_add_left (0, θ)).congr ?_
    exact .of_forall (.of_forall fun _ => by simp)

lemma Obi.pan_of {W : Scale} {o : Obi W}
    (h : ∀ θ : Hy ℝ,
      SmoothJetAt W.sub m (fun z => f (o.σ z.1, z.2 - W.K * o.φ (o.σ z.1))) (0, θ))
    (θ : Hy ℝ) : o.Pan θ m f :=
  (Obi.veil_iff (.of_forall (.refl _ _))).mp (veil_at.mpr h) θ
end

namespace Course
variable (c : Course)

abbrev R : Hy (X → ℝ) := c.radius c.b
abbrev pay : Budget := c.scale.sub
abbrev a : Hy ℝ := c.scale.a
abbrev K : Hy ℝ := c.scale.K

abbrev Field (x : Hy X) := Ev (x ∈ Way.field)

structure Distance (x : Hy X) (r : Hy ℝ) : Prop where
  field : Field x
  level : r ≲[Budget.level 1] 1
  pays : c.R x ≲[c.pay] r

/-- A frame in which the table estimates will hold. The chart `σ` is centered at
the physical point `x`. `r` is 1 or the regularized box radius, and controls
the chamber weight there. `A` is the observed leading profile (potentially
zero), `φ` its phase. -/
structure Seat (x : Hy X) (r : Hy ℝ) (σ : Hy (X → X))
    (φ : Hy (X → ℝ)) (A : Hy (X → Ten ℝ × Ten ℝ)) : Prop
    extends c.Distance x r where
  start : c.Start
  env : Envelope c.toLoc c.b c.pat x r σ φ A

/-- Seat with actual lane profile, strong phase and approximate eikonal. -/
structure Leading (x : Hy X) (r : Hy ℝ) (σ : Hy (X → X)) : Prop where
  seat : c.Seat x r σ c.pat.Φ c.pat.A
  chief : Chief c.toLoc c.b c.pat x r σ

variable {c} {x : Hy X} {r : Hy ℝ} {φ : Hy (X → ℝ)} {A : Hy (X → Ten ℝ × Ten ℝ)}

namespace Seat
variable (u : c.Seat x r σ φ A)
include u

def obi : Obi c.scale :=
  ⟨x, r, σ, u.env.mount.choose, φ, u.env.mount.choose_spec⟩

lemma amp : u.obi.Mag r⁻¹ A := u.env.amp

lemma lamp : c.play.Lamp u.obi :=
  ⟨u.start.base u.field, c.level_le_sub, u.level, u.env.mean, Obi.zoom (u.start.update x u.field)⟩

lemma bright : c.play.Bright u.obi A := by
  refine ⟨u.lamp, u.amp.solo, Obi.pan_of ?_, Obi.pan_of ?_⟩
  · intro θ
    simp only [mul_assoc]
    refine (u.env.odd θ).congr (.of_forall (.of_forall fun _ => ?_))
    simp only [solo, sub_add_cancel]
    rfl
  · intro θ
    simp only [mul_assoc]
    exact u.env.even θ

lemma pos : Ev (0 < r) := u.obi.ok.pos
lemma cost : r ≲[c.pay] 1 := u.obi.ok.cost
lemma normal : c.K⁻¹ ≲[c.pay] r := u.obi.ok.normal

end Seat

/-! ## Exterior -/

variable (c) in
abbrev Exterior (x : Hy X) := Ev (x ∈ Way.field ∧ ¬ThinBox c.site c.b x)

variable (c) in
abbrev Hit (x : Hy X) := Ev (Aperture c.site c.b x)

variable (c) in
lemma range : Ev (∀ y, c.K⁻¹ ≤ c.R y ∧ c.R y ≤ 2) := by
  filter_upwards [c.huge.one_lt] with _ hk y
  exact ⟨c.site.inv_le_radius _ _, (c.site.radius_le ..).trans
    ((add_le_add_left (inv_le_one_of_one_le₀ hk.le) 1).trans (by norm_num))⟩

variable (c) in
lemma Rpos (x : Hy X) : Ev (0 < c.R x) := by
  filter_upwards [c.range, c.huge.pos] with _ he hk
  exact (inv_pos.mpr hk).trans_le (he x).1

variable (c) in
lemma Rbound (x : Hy X) : c.R x ≲ 1 := by
  have h : Ev (c.R x ≤ 2) := c.range.mono fun h => (h x).2
  ugrow [h, c.Rpos x]

lemma Distance.one (hx : Field x) : c.Distance x 1 :=
  ⟨hx, .rfl, c.pay.of_bound (c.Rbound _)⟩

namespace Start
variable (s : c.Start)
include s

lemma outside (hx : c.Exterior x) : Outside c.toLoc c.b c.pat x :=
  @Envelopes.outside s.envelopes _ s.online _ _ s.canon _ hx

lemma lead (hx : c.Exterior x) (a : c.Hit x) : c.Leading x 1 (x + ·) :=
  let j := (s.outside hx).hit a
  ⟨⟨.one (hx.mono And.left), s, j.env⟩, j⟩

lemma watch (hx : c.Exterior x) : ∃ φ A, c.Seat x 1 (x + ·) φ A := by
  by_cases a : c.Hit x
  · exact ⟨_, _, (s.lead hx a).seat⟩
  · exact ⟨0, 0, .one (hx.mono And.left), s, (s.outside hx).miss (ev_not.mpr a)⟩

end Start

/-! ## Zoom -/

abbrev Tile (y : Hy X) := Ev (‖y‖ ≤ 0.15)
abbrev Small (y : Hy X) := Ev (‖y‖ ≤ Way.L / 6)

lemma Small.tile {y : Hy X} (h : Small y) : Tile y :=
  h.mono fun h => h.trans (by norm_num [Way.L])

section
variable (c)

abbrev Local (i : Hy UnitID) := Ev (c.site.has i ∧ c.b = i.origin)
abbrev High (y : Hy X) := Ev (FarY c.K y)
abbrev width (y : Hy X) : Hy ℝ := rr c.K y
abbrev χ : Hy (UnitID → X → X) := fun j => (c.radars j).χ c.site.way j
abbrev κ : Hy (UnitID → X → X) := fun j => (c.radars j).κ c.site.way j

structure Chart (i : Hy UnitID) (d : Hy Radar) : Prop where
  start : c.Start
  node : c.Local i
  clear : Radar.Clear c.toLoc c.b c.pat i d

abbrev Station (i : Hy UnitID) := c.Chart i (c.radars i)

lemma width_cost {y : Hy X} (h : Tile y) : c.width y ≲ 1 := by
  have e : Ev (radius y ≤ 2 * 0.15) := h.mono fun h => (BoxKit.radius_bound y).trans (by gcongr)
  unfold width K
  ugrow [rr_size c.scale y, e, c.scale.huge.one_lt]

end

variable {i : Hy UnitID} {y : Hy X}

lemma Start.station (s : c.Start) (hi : c.Local i) : c.Station i :=
  ⟨s, hi, s.radar.clear i hi⟩

namespace Chart
variable {d : Hy Radar} (m : c.Chart i d)
include m

local notation "deskχ" => d.χ c.site.way i

lemma kit : Ev (BoxKit c.site c.b i d) := by
  filter_upwards [m.node, m.start.online.climate.rig.good, m.clear.globe.tuning.pair] with _ n g p
  exact ⟨g, n.1, n.2, p⟩

lemma field (h : Tile y) : Field (deskχ y) :=
  (m.kit.and h).mono fun f => f.1.field f.2

lemma view (h : Tile y) : Radar.View c.toLoc i d y := m.clear.globe.view _ h

lemma distance (h : Small y) : c.R (deskχ y) ≐[c.pay] c.width y := by
  have e : c.R (deskχ y) ≐[Budget.level 1] rr c.K (d.back y) :=
    @Radii.box m.start.radii _ m.start.online.climate _ _ _ (by
      filter_upwards [m.node, m.kit, h] with _ n k h
      exact ⟨n.1, n.2, (BoxKit.close_bound k.pair.back y).trans
        ((mul_le_mul_of_nonneg_left h (by norm_num)).trans (by norm_num [Way.L]))⟩)
  have r : Ev (0.99 * radius y ≤ radius (d.back y) ∧ radius (d.back y) ≤ 1.01 * radius y) :=
    m.kit.mono fun k => k.pair.back.ratio y
  unfold width K at *
  ugrow [e, c.level_le_sub, r, c.scale.K_pos, rr_size c.scale y, rr_size c.scale (d.back y)]

lemma span (h : Small y) : c.Distance (deskχ y) (c.width y) :=
  ⟨m.field h.tile, (Budget.level 1).of_bound (c.width_cost h.tile), (m.distance h).1⟩

lemma far (h : Tile y) (u : ¬ Small y) : c.Exterior (deskχ y) := by
  unfold Small at u
  filter_upwards [m.kit, h, ev_not.mpr u] with _ k h e
  exact ⟨k.field h, fun t => e ((k.thin_only h t).trans (by norm_num [Way.L]))⟩

lemma sharp (h : Small y) (hy : c.High y) : Radar.Sharp c.toLoc c.b c.pat i d y :=
  m.clear.sharp _ ((h.and hy).mono fun e => ⟨e.1.trans (by norm_num [Way.L]), e.2⟩)

lemma zoom_env (h : Small y) : Zoom c.toLoc c.b c.pat i d y :=
  @Envelopes.zoom m.start.envelopes _ m.start.online _ _ m.start.canon _ m.node _ m.clear _ h

local notation "closeIn" => deskχ ∘ zoom 1 (c.width y) y

lemma lead (h : Small y) (hi : c.High y) (a : c.Hit (deskχ y)) :
    c.Leading (deskχ y) (c.width y) closeIn :=
  let j := (m.zoom_env h).hit (hi.and a)
  ⟨⟨m.span h, m.start, j.env⟩, j⟩

lemma dark (h : Small y) (a : ¬(c.High y ∧ c.Hit (deskχ y))) :
    c.Seat (deskχ y) (c.width y) closeIn (fun x => d.κ c.site.way i x 0) 0 :=
  ⟨m.span h, m.start, (m.zoom_env h).miss (ev_not.mpr (mt ev_and.mp a))⟩

lemma watch (h : Small y) :
    ∃ φ A, ∃ u : c.Seat (deskχ y) (c.width y) closeIn φ A, Orbit u.obi deskχ y := by
  by_cases t : c.High y ∧ c.Hit (deskχ y)
  · refine ⟨_, _, (m.lead h t.1 t.2).seat, .of_forall rfl, .of_forall rfl, Or.inr ?_⟩
    have g := ((m.sharp h t.1).carrier t.2).1
    have k : Std 0 (incoming c.site c.b (deskχ y)) :=
      Std.of_mem_finite (.const Set.univ) (.of_forall finite_univ) (.of_forall trivial)
    obtain ⟨j, e⟩ := std_zero_iff.mp k
    refine ⟨j, (g.and e).mono (fun z => z.2 ▸ z.1), ?_⟩
    have w : Ev (1 ≤ c.scale.K * radius y) := by
      filter_upwards [t.1, c.scale.huge.log.one_lt] with _ t k
      exact (one_le_pow₀ k.le).trans t
    ugrow [w]
  · refine ⟨_, _, m.dark h t, .of_forall rfl, .of_forall rfl, Or.inl ?_⟩
    filter_upwards [m.kit, h] with _ k h
    exact (k.left_germ (h.trans_lt (by norm_num [Way.L]))).mono fun _ e => congrFun e 0

end Chart

lemma Seat.recenter (u : c.Seat x r σ φ A) (e : Ev (x = y)) : c.Seat y r σ φ A := by
  have f : Field y := (u.field.and e).mono fun h => by dsimp only; exact h.2 ▸ h.1
  have p := (Budget.Bound.of_ev_eq (e.mono fun h => congrArg c.R h.symm)).trans u.pays
  refine ⟨⟨f, u.level, p⟩, u.start, {u.env with mount := ?_}⟩
  obtain ⟨β, w⟩ := u.env.mount
  exact ⟨β, {w with
    center := (w.center.and e).mono fun h => by dsimp only; exact h.2 ▸ h.1
    right := (w.right.and e).mono fun h => by dsimp only; exact h.2 ▸ h.1
    smooth := (w.smooth.and e).mono fun h => by dsimp only; exact h.2 ▸ h.1
    phase := (w.phase.and e).mono fun h => by dsimp only; exact h.2 ▸ h.1
    offset := w.offset.congr (e.mono fun h => by dsimp only; rw [h]) }⟩

lemma Start.observe (s : c.Start) (h : Field x) : ∃ r σ φ A, c.Seat x r σ φ A := by
  by_cases t : Ev (ThinBox c.site c.b x)
  · obtain ⟨i, d⟩ := ev_exists.mp (t.mono fun t => t.range)
    have m := s.station (d.mono fun d => ⟨d.1, d.2.1⟩)
    have f : Ev (‖c.κ i x‖ ≤ Way.L / 6 ∧ c.χ i (c.κ i x) = x) := by
      filter_upwards [m.kit, d] with _ k t
      have e := k.into t (by norm_num [Way.L])
      exact ⟨e.1.le.trans (by norm_num [Way.L]), e.2⟩
    obtain ⟨_, _, u, -⟩ := m.watch (f.mono And.left)
    exact ⟨_, _, _, _, u.recenter (f.mono And.right)⟩
  · exact ⟨_, _, s.watch (h.and (ev_not.mpr t))⟩

end Course

/-! ## A centered estimate -/

lemma sj_offset {ι : Type} [Fintype ι] [DecidableEq ι] {b : Budget} {m : Hy ℝ}
    {f : Hy ((ι → ℝ) → E)} {x : Hy (ι → ℝ)}
    (cd : Ev (ContDiffAt ℝ ∞ f x))
    (d : ∀ i : ι, SmoothJetAt b m (pd i f) x) :
    SmoothJetAt b m (fun z => f z - f x) x := by
  have c : Ev (ContDiffAt ℝ ∞ (fun z => f z - f x) x) :=
    cd.mono fun e => e.sub contDiffAt_const
  have v : ‖f x - f x‖ ≲[b] m := by simp only [sub_self, norm_zero]; ugrow []
  refine ⟨fun j => ?_, fun _ => c⟩
  cases j with
  | zero => exact JetAt.of_order_zero (c.mono fun e => e.of_le (by decide)) v
  | succ j =>
    refine Tally.of_pd_step (c.mono fun e => e.of_le ?_) v (fun i => ((d i).jet j).congr ?_)
    · simp
    · exact .of_forall (.of_forall fun _ => pd_sub_const ..)

lemma mag_offset {b : Budget} {m n s r : Hy ℝ} {y : Hy X} {f : Hy (X → E)}
    (cd : Ev (ContDiffAt ℝ ∞ f y))
    (g : Magnify b s r y n (grad f)) (hs : s * n ≲[b] m) (hr : r * n ≲[b] m) :
    Magnify b s r y m (fun z => f z - f y) := by
  suffices q : SmoothJetAt b m (fun z => f (zoom s r y z) - f (zoom s r y 0)) 0 by
    simp only [zoom_zero] at q
    exact q
  apply sj_offset (f := f ∘ zoom s r y)
  · exact cd.mono fun d => ContDiffAt.comp 0 (by simpa only [zoom_zero]) (cd_zoom ..).contDiffAt
  intro i
  have e : factor s r i * n ≲[b] m := by
    cases i using Fin.cases <;> simp only [factor, tx_zero, tx_succ] <;> assumption
  have p : SmoothJetAt b m (fun z => factor s r i • grad f (zoom s r y z) i) 0 := by
    fjgrow [e, g]
  refine p.congr (cd.mono fun d => ?_)
  have dz := cd_zoom (n := 1) s r y
  have t := dz.continuous.tendsto 0
  rw [zoom_zero] at t
  filter_upwards [t.eventually ((d.of_le (m := 1) (by decide)).eventually (by decide))]
    with z d
  rw [pd_comp (d.differentiableAt one_ne_zero) (dz.differentiable one_ne_zero z),
    pd_zoom, map_smul]
  rfl

lemma origin_shift {b : Budget} {m : Hy ℝ} {x : Hy X} {f : Hy (X → E)}
    (h : SmoothJetAt b m (fun z => f (x + z)) 0) :
    SmoothJetAt b m f x :=
  ((h.congr_point (.of_forall (neg_add_cancel _).symm)).comp_add_left (-x)).congr
    (.of_forall (.of_forall fun _ => by simp))

namespace Course
variable {c : Course} {x : Hy X} {r : Hy ℝ}

/-! ## The reference estimates -/

namespace Seat
variable {φ : Hy (X → ℝ)} {A : Hy (X → Ten ℝ × Ten ℝ)} (u : c.Seat x r σ φ A)
include u

lemma base_slope : u.obi.Mag 1 (grad (outA c.b c.site.g)) :=
  Obi.zoom ((Tally.gradient (u.start.base u.field).raw.fst).mono_budget c.level_le_sub)

lemma slope_gap :
    u.obi.Mag (c.a ^ 2 / r) (grad c.pat.g - grad (outA c.b c.site.g)) :=
  (u.lamp.G_gap.grad_gap (u.start.base u.field).raw.fst.sm).mono (by
    change c.a ^ 2 * r⁻¹ ≲[c.pay] c.a ^ 2 / r
    ugrow [])

lemma slope :
    u.obi.Mag (1 + c.a ^ 2 / r) (grad c.pat.g) :=
  Tally.via (u.slope_gap.mono (by ugrow [u.pos])) (u.base_slope.mono (by ugrow [u.pos]))

lemma lower_gap : u.obi.Mag (c.a ^ 2 / r)
    (fun z => (reference c.site c.b c.pat z).b - (outP c.b c.site.g c.site.T z).b) := by
  simp only [← @Start.raw _ u.start, ← @Start.slow _ u.start, div_eq_mul_inv]
  exact u.lamp.slow_b_gap

lemma ref_cost :
    u.obi.Mag (1 + c.a ^ 2 / r) (reference c.site c.b c.pat) := by
  have b : u.obi.Mag 1 (outP c.b c.site.g c.site.T) := by
    simp only [← @Start.raw _ u.start]
    exact u.lamp.raw_mag
  have h : u.obi.Mag (1 + c.a ^ 2 / r) (fun z => (reference c.site c.b c.pat z).b) :=
    Tally.via (u.lower_gap.mono (by ugrow [u.pos])) (b.snd.fst.mono (by ugrow [u.pos]))
  exact (u.lamp.G.mono (by ugrow [u.pos])).prodMk (h.prodMk JAt.zero)

end Seat

lemma Start.outer (s : c.Start) (hx : c.Exterior x) : RefOuter c.toLoc c.b c.pat x := by
  obtain ⟨_, _, u⟩ := s.watch hx
  exact ⟨(origin_shift u.ref_cost).mono (by ugrow [c.scale.a_sub]),
    origin_shift u.lamp.G_gap, (origin_shift u.lower_gap).mono (by ugrow [])⟩

namespace Chart
variable {i : Hy UnitID} {d : Hy Radar} {y : Hy X} (m : c.Chart i d)
include m

local notation "deskχ" => d.χ c.site.way i

lemma offset (h : Tile y) :
    Magnify c.pay 1 (c.width y) y 1 (fun z => deskχ z - deskχ y) :=
  mag_offset ((m.view h).cd.mono And.left) (m.view h).grad_χ
    (by ugrow []) (by ugrow [c.width_cost h])

lemma admit_cost {q : Hy ℝ} {f : Hy (X → E)} (h : Tile y)
    (k : SmoothJetAt c.pay q (fun z => f (deskχ y + z)) 0) :
    Magnify c.pay 1 (c.width y) y q (f ∘ deskχ) := by
  refine JAt.comp_centered (f := deskχ ∘ zoom 1 (c.width y) y) ?_ ?_
  · simp only [Function.comp_apply, zoom_zero]
    exact origin_shift k
  · simp only [Function.comp_apply, zoom_zero]
    exact m.offset h

lemma ref_radar (h : Tile y) : RefRadar c.toLoc c.b c.pat i d y := by
  by_cases e : Small y
  · obtain ⟨_, _, u, -⟩ := m.watch e
    exact ⟨u.ref_cost, u.lamp.G, u.slope, u.lamp.G_gap, u.slope_gap, u.lower_gap⟩
  · obtain ⟨_, _, u⟩ := m.start.watch (m.far h e)
    have p : Ev (0 < c.width y) := (rr_size c.scale y).2.mono And.left
    have n : c.a ^ 2 / 1 ≲[c.pay] c.a ^ 2 / c.width y := by ugrow [p, c.width_cost h]
    have t : 1 + c.a ^ 2 / 1 ≲[c.pay] 1 + c.a ^ 2 / c.width y := by ugrow [p, n]
    exact ⟨(m.admit_cost h u.ref_cost).mono t, m.admit_cost h u.lamp.G,
      (m.admit_cost h u.slope).mono t, m.admit_cost h u.lamp.G_gap,
      (m.admit_cost h u.slope_gap).mono n,
      (m.admit_cost (f := fun z => (reference c.site c.b c.pat z).b -
        (outP c.b c.site.g c.site.T z).b) h u.lower_gap).mono n⟩

end Chart

lemma Start.reference_bounds (s : c.Start) : RefBounds c.toLoc c.b c.pat where
  raw _ hx := by
    simp only [← @Start.raw _ s]
    exact (s.base hx).raw
  drift_bound _ hx := by
    simp only [← @Start.drift_eq _ s]
    exact (s.base hx).drift
  smooth := ev_forall.mpr fun x => ev_imp.mpr fun hx => by
    obtain ⟨_, _, _, _, u⟩ := s.observe hx
    exact u.ref_cost.cd.and (.of_forall (Reduced.psym_sym _))
  outer _ hx := s.outer hx
  radar _ h _ hc _ hy := Chart.ref_radar ⟨s, h, hc⟩ hy

end Course

theorem mkReference [Reduced.ReducedAPI] [WeatherAPI] [Radii]
    [Envelopes] [RadarTheory] : ReferenceAPI where
  bounds _ h _ _ p := by
    obtain ⟨_, d⟩ := RadarTheory.exists_radar _ h _ _ p
    exact (Course.start h p d).reference_bounds

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Control.Forward.mkReference

open Ultra Stab.Laser Stab.Laser.Focus WJ Filter Set EAlg
open scoped Real Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {b : Budget} {x : Hy X} {m L : Hy ℝ}

/-! ## Linearizing a carrier -/

lemma linear_mag {f : Hy (X → E)} {x₀ : Hy X} {p d : Hy ℝ}
    (cd : Ev (ContDiffAt ℝ ∞ f x))
    (g : SmoothJetAt b 1 (grad f) x)
    (diff : ‖grad f x - grad f x₀‖ ≲[b] d)
    (pd : p ≲[b] d) (dp : d ≲[b] 1) :
    Magnify b p p x (p * d) (fun z => f z - f x - fderiv ℝ f x₀ (z - x)) := by
  have p1 := pd.trans dp
  have u : Magnify b p p x d (fun z => grad f z - grad f x) :=
    mag_offset g.sm (.of_sj (Tally.gradient g) p1 p1)
      (by ugrow [pd]) (by ugrow [pd])
  let j : Hy (X → E) := f - ⇑(fderiv ℝ f x₀)
  have w : Magnify b p p x d (grad j) := by
    have t : Magnify b p p x d (fun z => (grad f z - grad f x) + (grad f x - grad f x₀)) :=
      u.add (.const diff)
    refine t.local_eq (cd.mono fun c => ?_)
    filter_upwards [(c.of_le (m := 1) (by decide)).eventually (by decide)] with z c
    dsimp only [j]
    rw [sub_add_sub_cancel]
    funext i
    rw [Pi.sub_apply, grad, pd_sub (c.differentiableAt one_ne_zero)
      (fderiv ℝ f x₀).differentiableAt]
    simp only [SmoothBranching.pd, ContinuousLinearMap.fderiv]
    rfl
  refine (mag_offset (cd.mono fun c => c.sub (fderiv ℝ f x₀).contDiff.contDiffAt)
    w .rfl .rfl).local_eq (.of_forall (.of_forall fun _ => ?_))
  dsimp only
  rw [map_sub]
  exact sub_sub_sub_comm ..

variable {v : Hy X} {f : Hy (Room → E)}

/-- Jet cost on parallel lines with a fixed beat. -/
def Sweep (b : Budget) (x v : Hy X) (L m : Hy ℝ) (f : Hy (Room → E)) :=
  ∀ θ : Hy ℝ, SmoothJetAt b m
    (fun z : ℝ × ℝ => f (x + z.1 • v, θ + z.2 - L * z.1)) 0

lemma Veil.sweep {σ : Hy (X → X)} {q : Hy (X → ℝ)} {e : Hy X} (h : Veil b σ q m f)
    (he : ‖e‖ ≲[b] 1)
    (line : Ev (∀ t : ℝ, σ (t • e) = x + t • v))
    (slow : SmoothJetAt b 1 (fun t : ℝ => q (t • e) - q 0 - L * t) 0) :
    Sweep b x v L m f := by
  intro θ
  have i := (sj_id_zero (ℝ × ℝ)).mono_budget (Budget.base_le b)
  have c : SmoothJetAt b 1 (fun _ : ℝ × ℝ => e) 0 := .const he
  have j := (i.fst.smul c).mono (B := 1) (by ugrow [])
  refine (h.along (a := fun z => θ + z.2 - L * z.1 + q (z.1 • e))
    (by exact .of_forall (zero_smul ..)) j ?_).congr ?_
  · refine (i.snd.add (i.fst.comp_left slow)).congr (.of_forall (.of_forall fun _ => ?_))
    simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, zero_smul]
    ring
  · exact line.mono fun g => .of_forall fun _ => by simp [g]

def step (p : ℝ) (i : Fin 4) : X := p • Pi.single i (1 : ℝ)

lemma step_cost (p : Hy ℝ) (i : Fin 4) : ‖step p i‖ ≲ p := by
  unfold step
  vgrow []

lemma zoom_step (x : X) (s r p : ℝ) (i : Fin 4)
    (h : factor s r i ≠ 0) (t : ℝ) :
    zoom s r x (t • step (p / factor s r i) i) = x + t • step p i := by
  ext j
  rw [zoom_apply]
  by_cases a : j = i
  · subst j
    simp [step]
    field_simp
  · simp [step, a]

variable {s r p : Hy ℝ}

lemma mag_step {g : Hy (X → E)} (h : Magnify b s r x m g) (i : Fin 4)
    (c : Ev (factor s r i ≠ 0)) (a : p ≲[b] factor s r i) :
    SmoothJetAt b m (fun t : ℝ => g (x + t • step p i)) 0 := by
  have e : SmoothJetAt b 1 (fun _ : ℝ => step (p / factor s r i) i) 0 :=
    .const ((b.of_bound (step_cost _ _)).trans (by ugrow [a]))
  refine (((((sj_id_zero ℝ).mono_budget (Budget.base_le b)).smul e).mono (by ugrow [])).comp_left
    (h.congr_point (by exact .of_forall (zero_smul ..).symm))).congr ?_
  exact c.mono fun h => .of_forall fun _ => (congrArg _ (zoom_step _ _ _ _ _ h _)).symm

lemma Veil.stepping {Q : Hy (X → ℝ)}
    (h : Veil b (zoom s r x) (Q ∘ zoom s r x) m f) (i : Fin 4)
    (c : Ev (factor s r i ≠ 0)) (a : p ≲[b] factor s r i)
    (tame : SmoothJetAt b 1 (fun t : ℝ => Q (x + t • step p i) - Q x - L * t) 0) :
    Sweep b x (step p i) L m f := by
  refine h.sweep ((b.of_bound (step_cost (p / factor s r i) i)).trans (by ugrow [a]))
    (c.mono fun h => zoom_step _ _ _ _ _ h) (tame.congr ?_)
  exact c.mono fun h => .of_forall fun _ => by simp [zoom_step _ _ _ _ _ h]

variable {W : Scale}

lemma Veil.box
    (k : Veil W.sub (fine W x) (beat W x) m f)
    (a : p ≲[W.sub] h W) :
    Sweep W.sub x (step p 0) (W.K * p) m f := by
  apply k.stepping (Q := fun y => W.K * y 0)
  · simp only [factor, tx_zero]
    exact (h_pay W).1.mono fun p => p.ne'
  · simpa [factor] using a
  · refine JAt.zero.congr (.of_forall (.of_forall fun _ => ?_))
    simp [Forward.step]
    ring

lemma factor_same (s : ℝ) (i : Fin 4) : factor s s i = s := by
  cases i using Fin.cases <;> simp [factor]

lemma Veil.exterior {x₀ : Hy X} {φ : Hy (X → ℝ)} {d : Hy ℝ}
    (k : Veil W.sub (plain W x) (beam W x φ) m f)
    (cd : Ev (ContDiffAt ℝ ∞ φ x))
    (g : SmoothJetAt W.sub 1 (grad φ) x)
    (diff : ‖grad φ x - grad φ x₀‖ ≲[W.sub] d)
    (hp : Ev (p ≠ 0)) (a : p ≲[W.sub] h W)
    (le : p ≲[W.sub] d) (cost : d ≲[W.sub] 1) (curv : W.K * p * d ≲[W.sub] 1)
    (i : Fin 4) :
    Sweep W.sub x (step p i) (W.K * p * grad φ x₀ i) m f := by
  apply k.stepping (Q := fun y => W.K * φ y)
  · simp only [factor_same]
    exact (h_pay W).1.mono fun p => p.ne'
  · simpa only [factor_same]
  · have e := mag_step (p := p) (linear_mag cd g diff le cost) i
      (by simpa only [factor_same]) (by simp only [factor_same]; exact .rfl)
    refine ((Tally.smul W.K e).mono (by ugrow [curv])).congr
      (.of_forall (.of_forall fun _ => ?_))
    simp only [add_sub_cancel_left, step, grad, pd, map_smul, smul_eq_mul]
    ring

/-! ## Sampling on a line -/

/-- Information about the physical angle, for one point. -/
structure Reading (W : Scale) (x : Hy X) (f : Hy (Room → E)) : Prop where
  per : Ev (Function.Periodic (fun θ => f (x, θ)) (2 * π))
  zero : ‖f (x, 0)‖ ≺[W.poly] 1

lemma spin_sample [CompleteSpace E]
    (fast : 1 ≺[W.sub] L)
    (near : ∀ t : Hy ℝ, t ≺[W.sub] 1 →
      Reading W (x + t • v) f ∧ Sweep W.sub (x + t • v) v L 1 f)
    (θ : Hy ℝ) :
    ‖spin f (x, θ)‖ ≺[W.poly] 1 := by
  refine Sampling.negl_of_test fun M hM => ?_
  let g : Hy (ℝ × ℝ → E) := fun z => f (x + z.1 • v, θ + z.2 - L * z.1)
  have h : AllJetAt W.sub M g 0 := by
    apply Sampling.carrier fast (.rfl) _ _ (-θ) _ hM
    · intro z hz
      have k := (near z.1 (by vgrow [hz])).2 (θ + z.2 - L * z.1)
      refine ((k.jet.congr_point (.of_forall (neg_add_cancel _).symm)).comp_add_left (-z)).congr
        (.of_forall (.of_forall fun _ => ?_))
      dsimp only [g, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg]
      rw [add_smul, neg_smul, mul_add, mul_neg]
      congr 2 <;> abel
    · intro t ht
      refine ((near t ht).1.per).mono fun h η => ?_
      dsimp only [g]
      rw [← add_assoc, add_sub_right_comm]
      exact h _
    · intro t ht
      simpa [g, add_left_comm] using (near t ht).1.zero
  have k : AllJetAt W.sub M (fun s => f (x, s)) θ := by
    have a : AllJetAt W.sub 1 (fun t : ℝ => ((0 : ℝ), t)) 0 :=
      (JAt.zero.prodMk ((sj_id_zero ℝ).mono_budget (Budget.base_le _))).jet
    refine (((a.comp_left h).congr_point (.of_forall (neg_add_cancel _).symm)).comp_add_left
      (-θ)).congr (.of_forall (.of_forall fun _ => ?_))
    simp [g]
  unfold spin deriv
  vgrow [k.fderiv.val]

namespace Course
variable {c : Course} {i : Hy UnitID} {y : Hy X}

abbrev Inside (x : Hy X) := Ev (radius x ≤ 0.137)
abbrev Box (y : Hy X) := Ev (‖y‖ ≤ Way.L / 12)

lemma Inside.field (h : Inside x) : Field x :=
  h.mono fun h => h.trans_lt (by norm_num)

lemma Box.small (h : Box y) : Small y := h.mono fun h => h.trans (by norm_num [Way.L])

section
variable (c)

abbrev Near (y x : Hy X) := ‖y - x‖ ≺[c.pay] 1
abbrev Striped (i : Hy UnitID) (x : Hy X) := Ev (Strip c.site c.b i x)
abbrev Lane (i : Hy UnitID) (x : Hy X) := Ev (Along c.site c.b i 9 1 x)

abbrev OpenWater (i : Hy UnitID) (x : Hy X) :=
  Ev (Along c.site c.b i 9 1 x ∧ ¬ThinBox c.site c.b x)

lemma Near.rfl {c : Course} : c.Near x x := by unfold Near; simp only [sub_self, norm_zero]; ugrow []

abbrev Lead (x : Hy X) := c.Leading x 1 (x + ·)

/-- Can use exterior phase in this halo. -/
def Passage (x : Hy X) : Prop :=
  ∀ y : Hy X, c.Near y x → c.Lead y

/-- A packet strip feasible halo: box. -/
structure Harbor (i : Hy UnitID) (x : Hy X) : Prop where
  station : c.Station i
  all (y : Hy X) : c.Near y x → Ev (Cove c.site c.b i y)

/-- A packet strip feasible halo: exterior, specific leg. -/
structure Via (i : Hy UnitID) (x : Hy X) : Prop where
  start : c.Start
  all (y : Hy X) : c.Near y x → Ev (Strait c.site c.b i 9 1 (incoming c.site c.b x) y)

end

lemma Near.norm {u v : ℝ} (n : c.Near y x) (h : Ev (‖x‖ ≤ u)) (hv : u < v) :
    Ev (‖y‖ ≤ v) := by
  filter_upwards [h, Navigate.smaller n (sub_pos.mpr hv)] with _ h e
  linarith only [norm_sub_norm_le y x, h, (abs_lt.mp e).2]

lemma Near.rad {u v : ℝ} (n : c.Near y x) (h : Ev (radius x ≤ u)) (hv : u < v) :
    Ev (radius y < v) := by
  filter_upwards [h, Navigate.smaller n (half_pos (sub_pos.mpr hv))] with _ h e
  have w := rad_add_le (sp (y - x)) (sp x)
  rw [← sp_add, sub_add_cancel] at w
  have q := BoxKit.radius_bound (y - x)
  unfold radius at *
  linarith only [w, q, h, (abs_lt.mp e).2]

lemma Near.field (n : c.Near y x) (h : Inside x) : Field y :=
  n.rad h (by norm_num)

lemma Near.small (n : c.Near y x) (h : Box x) : Small y :=
  n.norm h (by norm_num [Way.L])

lemma Lane.hit (k : c.Lane i x) : c.Hit x := k.mono fun g => g.aperture

lemma OpenWater.lane (k : c.OpenWater i x) : c.Lane i x :=
  k.mono And.left

namespace Start
variable (g : c.Start)
include g

lemma climate : c.Climate := g.online.climate
lemma good : Ev c.site.way.Good := g.climate.rig.good

lemma exterior (w : c.OpenWater i x) : c.Exterior x := by
  filter_upwards [w, g.good] with _ h g
  exact ⟨g.on_field h.1.choose_spec.1, h.2⟩

lemma sea (w : c.OpenWater i x) : c.Lead x := g.lead (g.exterior w) w.lane.hit

lemma harbor (h : Inside x) (k : Halo c.toLoc x (Cove c.site c.b i)) :
    c.Harbor i x :=
  ⟨g.station ((k x h.field (Near.rfl (c := c))).mono fun t => ⟨t.1, t.2.1⟩),
   fun y n => k y (n.field h) n⟩

lemma window (h : Inside x) (k : c.Striped i x) :
    c.Harbor i x ∨ c.Via i x := by
  rcases Navigate.window g.climate k with u|u
  · exact .inl (g.harbor h u)
  · exact .inr ⟨g, fun y n => u y (n.field h) n⟩

lemma split (h : Inside x) (k : c.Lane i x) :
    c.Harbor i x ∨ c.Passage x := by
  rcases Navigate.sample g.climate k with u|u
  · exact .inl (g.harbor h u)
  right
  intro y n
  have ne := n.field h
  have t := u y ne n
  exact g.lead (ne.and ((t.and g.good).mono fun a => a.1.deep a.2))
    (t.mono fun a => a.along.aperture)

end Start

lemma Harbor.into (u : c.Harbor i x) (n : c.Near y x) :
    Box (c.κ i y) ∧ Ev (c.χ i (c.κ i y) = y) := by
  refine ev_and.mp ?_
  filter_upwards [u.station.kit, u.all y n] with _ k a
  exact ⟨(k.cove a).1.trans (by norm_num [Way.L]), (k.cove a).2⟩

lemma Via.water (u : c.Via i x) (n : c.Near y x) : c.OpenWater i y :=
  ((u.all _ n).and u.start.good).mono fun t => ⟨t.1.along, t.1.deep t.2⟩

lemma Via.passage (u : c.Via i x) : c.Passage x :=
  fun _ n => u.start.sea (u.water n)

lemma Lead.slope (k : c.Lead x) : SmoothJetAt c.pay 1 (grad c.pat.Φ) x :=
  origin_shift k.seat.obi.ok.slope

lemma Lead.strong (k : c.Lead x) : ∃ j : Fin 4, 1 ≲[c.pay] grad c.pat.Φ x j := by
  obtain ⟨j, u⟩ := ev_exists.mp (.of_forall fun [UIdx] =>
    Finite.exists_max fun j => |grad c.pat.Φ x j|)
  have hj : Std 0 j := Std.of_mem_finite (.const Set.univ) (.of_forall finite_univ) (.of_forall trivial)
  obtain ⟨i, e⟩ := std_zero_iff.mp hj
  refine ⟨i, k.chief.strong.trans (.of_abs_le ?_)⟩
  filter_upwards [u, e] with _ u e
  rw [abs_norm, ← e]
  exact (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr u

section
variable (c)

structure Length (d : Hy ℝ) : Prop where
  pos : Ev (0 < d)
  waves : c.K⁻¹ ≺[c.pay] d
  small : d ≺[c.pay] 1

/-- Given a scale d for averaging, we can choose a (possibly smaller)
scale p to measure line jets for a sweep. The last bound allows
linearizing the exterior phase: even if d is quite large, we can afford
sweeping at scale p with the slope at the anchor (distance of order d). -/
structure Pace (d p : Hy ℝ) : Prop extends c.Length p where
  length : c.Length d
  short : p ≲[c.pay] h c.scale
  less : p ≲[c.pay] d
  curv : c.K * p * d ≲[c.pay] 1

lemma h_length : c.Length (h c.scale) := ⟨(h_pay _).1, (h_pay _).2.1, (h_pay _).2.2⟩

end

variable {d : Hy ℝ}

lemma Kpos (c : Course) : Ev (0 < c.K) := c.huge.pos

lemma Length.fast (l : c.Length d) : 1 ≺[c.pay] c.K * d := by ugrow [l.waves, c.Kpos]

lemma Length.pace (l : c.Length d) : ∃ p : Hy ℝ, c.Pace d p := by
  have t := c.h_length
  refine ⟨((h c.scale)⁻¹ + d⁻¹ + c.K * d)⁻¹, ⟨?_, ?_, ?_⟩, l, ?_, ?_, ?_⟩ <;>
    ugrow [l.waves, l.small, l.pos, c.Kpos, t.waves, t.pos]

namespace Passage
variable (u : c.Passage x) (k : c.Pace d p)
include u k

lemma fast : ∃ j : Fin 4, 1 ≺[c.pay] c.K * p * grad c.pat.Φ x j := by
  obtain ⟨j, e⟩ := (u x .rfl).strong
  exact ⟨j, by ugrow [k.fast, e]⟩

lemma sweep (near : ‖y - x‖ ≲[c.pay] d) (j : Fin 4)
    (veil : Veil c.pay (plain c.scale y) (beam c.scale y c.pat.Φ) m f) :
    Sweep c.pay y (step p j) (c.K * p * grad c.pat.Φ x j) m f := by
  have n : c.Near y x := near.trans_strict k.length.small
  have w := u y n
  refine veil.exterior w.seat.obi.ok.phase w.slope ?_ (k.pos.mono fun e => e.ne')
    k.short k.less k.length.small.bound k.curv j
  exact (chord_bound fun z hz => (u z (segment_small hz n)).slope).trans near

end Passage

/-! ## Recovering spin -/

lemma Start.period (g : c.Start) :
    Ev (∀ x ∈ Way.field, ∀ θ, c.play.u (x, θ + 2 * π) = c.play.u (x, θ)) :=
  ev_forall.mpr fun x => ev_imp.mpr fun h => (g.canon.edge x h).periodic

lemma Start.period_germ (g : c.Start) (hx : Field x) :
    Ev (∀ᶠ z in 𝓝 x, ∀ θ, c.play.u (z, θ + 2 * π) = c.play.u (z, θ)) :=
  (g.period.and hx).mono fun h => (Way.isOpen_field.eventually_mem h.2).mono h.1

def Sampled (c : Course) (x : Hy X) :=
  ∀ θ : Hy ℝ, ‖spin c.play.error (x, θ)‖ ≺[c.scale.poly] 1

lemma spin_box_sample [CompleteSpace E] (q : Hy (X → X)) (b : Box y)
    (all : ∀ z : Hy X, Small z →
      Reading c.scale (q z) f ∧
      Veil c.pay (q ∘ fine c.scale z) (beat c.scale z) 1 f) (θ : Hy ℝ) :
    ‖spin f (q y, θ)‖ ≺[c.scale.poly] 1 := by
  let p : Hy ℝ := h c.scale
  refine spin_sample (f := fun z => f (q z.1, z.2))
    (x := y) (v := step p 0) c.h_length.fast ?_ θ
  intro t ht
  have n : c.Near (y + t • step p 0) y := by
    unfold Near p
    simp only [add_sub_cancel_left]
    vgrow [c.pay.of_bound (step_cost (h c.scale) 0), c.h_length.small, ht]
  obtain ⟨r, v⟩ := all _ (n.small b)
  exact ⟨⟨r.per, r.zero⟩, Veil.box v .rfl⟩

namespace Run
variable (g : c.Run)
include g

lemma reading (hx : Field x) : Reading c.scale x c.play.error := by
  obtain ⟨_, _, _, _, u⟩ := g.observe hx
  refine ⟨?_, (g.comparison (o := u.obi) hx u.bright).2⟩
  exact (g.period_germ hx).mono fun h θ => c.play.error_same (h.mono fun _ k => k θ)

lemma exterior_sample (u : c.Passage x) : c.Sampled x := by
  obtain ⟨p, k⟩ := c.h_length.pace
  obtain ⟨j, w⟩ := u.fast k
  refine spin_sample (v := step p j) w fun t ht => ?_
  have n : ‖x + t • step p j - x‖ ≲[c.pay] h c.scale := by
    simp only [add_sub_cancel_left]
    vgrow [k.short, c.pay.of_bound (step_cost p j), ht]
  have l := (u _ (n.trans_strict c.h_length.small)).seat
  exact ⟨g.reading l.field, u.sweep k n j
    ((l.obi.plain_closer (.of_forall rfl)).veil l.bright.error)⟩

lemma box_sample (s : c.Station i) (b : Box y) : c.Sampled (c.χ i y) := by
  refine spin_box_sample (c := c) (c.χ i) b ?_
  intro z b
  obtain ⟨_, _, l, o⟩ := s.watch b
  exact ⟨g.reading l.field, o.closer.veil l.bright.error⟩

lemma sample (h : Inside x) (k : c.Lane i x) : c.Sampled x := by
  rcases g.split h k with u|u
  · obtain ⟨b, e⟩ := u.into .rfl
    intro θ
    exact (Budget.Bound.of_ev_eq (e.mono fun v => congrArg
      (fun z => ‖spin c.play.error (z, θ)‖) v.symm)).trans_strict (g.box_sample u.station b θ)
  · exact g.exterior_sample u

end Run

end Course

/-! ## Averaging criterion in sweeping coordinates -/

open MeasureTheory

def Slant (f : Room → E) :=
  ∀ x, Function.Antiperiodic (fun θ => f (x, θ)) π

/-- Averaging a lifted profile with weight w after pulling by the
coordinate map q. We need q, w and quantitative profile estimates only on the
support of w. -/
lemma weighted_sample [CompleteSpace E] {q : Hy (X → X)} {w : Hy (X → ℝ)} {z : Hy X}
    (fast : 1 ≺[W.sub] L)
    (cost : m ≲[W.poly] 1)
    (odd : Ev (Slant f)) (sm : Ev (ContDiff ℝ ∞ f))
    (on : ∀ y : Hy X, Ev (y ∈ tsupport w) →
      Ev (‖y - z‖ ≤ 1 ∧ ContDiffAt ℝ ∞ q y ∧ ContDiffAt ℝ ∞ w y) ∧
      SmoothJetAt W.sub 1 (fun t : ℝ => w (y + t • v)) 0 ∧
      Sweep W.sub y v L m (fun p => f (q p.1, p.2))) :
    ‖∫ y, w y • f (q y, 0)‖ ≺[W.poly] 1 := by
  have e : Ev (∀ y ∈ tsupport w, ‖y - z‖ ≤ 1 ∧ ContDiffAt ℝ ∞ q y ∧ ContDiffAt ℝ ∞ w y) :=
    ev_forall.mpr fun y => ev_imp.mpr fun h => (on y h).1
  refine Sampling.odd_integral (g := fun p => w p.1 • f (q p.1, p.2))
    (x₀ := z) (v := v) volume fast cost ?_ ?_ ?_ ?_
  · filter_upwards [sm, e] with _ sm e
    refine contDiff_iff_contDiffAt.mpr fun p => ?_
    by_cases h : p.1 ∈ tsupport w
    · obtain ⟨-, c, a⟩ := e _ h
      exact (a.comp p contDiffAt_fst).smul
        (sm.comp_contDiffAt p
          ((c.comp p contDiffAt_fst).prodMk contDiffAt_snd))
    · refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_fst.eventually (notMem_tsupport_iff_eventuallyEq.mp h)]
        with x hx
      rw [hx, Pi.zero_apply, zero_smul]
  · filter_upwards [odd] with _ k y θ
    dsimp only
    rw [show f (q y, θ + π) = _ from k (q y) θ, smul_neg]
  · filter_upwards [e] with _ e y θ h
    rw [image_eq_zero_of_notMem_tsupport (fun t => h.not_ge (e _ t).1), zero_smul]
  · intro y θ
    by_cases h : Ev (y ∈ tsupport w)
    · obtain ⟨-, a, s⟩ := on y h
      have i := ((sj_id_zero ℝ).mono_budget (Budget.base_le W.sub)).prodMk
        (JAt.zero (F := ℝ))
      refine ((a.smul (i.comp_left (s θ))).jet.mono (by ugrow [])).congr
        (.of_forall (.of_forall fun _ => ?_))
      simp
    · refine AllJetAt.zero.congr ((ev_not.mpr h).mono fun n => ?_)
      have t : Tendsto (fun t : ℝ => y + t • v) (𝓝 0) (𝓝 y) := by
        simpa using (show Continuous (fun t : ℝ => y + t • v) from by fun_prop).tendsto 0
      filter_upwards [t.eventually (notMem_tsupport_iff_eventuallyEq.mp n)] with _ h
      rw [h, Pi.zero_apply, zero_smul]

/-! ## Volume in charts -/

def jac (q : X → X) (y : X) : ℝ := |(jacmat q y).det|

lemma sj_abs {u : Hy (X → ℝ)} (j : SmoothJetAt b m u x) (h : Ev (u x ≠ 0)) :
    SmoothJetAt b m (fun y => |u y|) x := by
  rcases ev_or.mp (h.mono fun h => lt_or_gt_of_ne h) with n | p
  · refine j.neg.congr ?_
    filter_upwards [j.sm, n] with _ c n
    exact (c.continuousAt.eventually (gt_mem_nhds n)).mono fun _ => abs_of_neg
  · refine j.congr ?_
    filter_upwards [j.sm, p] with _ c p
    exact (c.continuousAt.eventually (lt_mem_nhds p)).mono fun _ => abs_of_pos

lemma mag_jac {q : Hy (X → X)} (j : Magnify b s r x 1 (grad q))
    (ne : Ev ((jacmat q x).det ≠ 0)) : Magnify b s r x 1 (jac q) := by
  refine sj_abs ?_ (by simpa)
  simp only [Matrix.det_apply', Fin.prod_univ_four]
  refine JAt.sum fun σ _ => ?_
  simp only [jacmat_apply]
  unfold grad at j
  fjgrow [j.apply 0, j.apply 1, j.apply 2, j.apply 3]

def disk : Set X := {y | ‖y‖ < 0.15}

lemma disk_open : IsOpen disk := isOpen_lt continuous_norm continuous_const

def translateTest (q : X → X) (w : X → ℝ) : X → ℝ :=
  disk.indicator fun y => jac q y * w (q y)

namespace BoxKit
open SmoothBranching.Extensions
variable {d : Radar} {s₀ : Site} {b₀ : Bool} {i : UnitID}
    (k : BoxKit s₀ b₀ i d)
include k

local notation "χ" => d.χ s₀.way i
local notation "κ" => d.κ s₀.way i

lemma det {y : X} (u : y ∈ disk) : (jacmat χ y).det ≠ 0 := by
  have h : ‖y‖ ≤ 0.15 := le_of_lt u
  have e := jacmat_comp ((k.inv_cd h).differentiableAt (by decide))
    ((k.cd h).differentiableAt (by decide))
  rw [(k.left_germ u).jacmat_eq, jacmat_id] at e
  have a := congrArg Matrix.det e
  rw [Matrix.det_one, Matrix.det_mul] at a
  exact right_ne_zero_of_mul (a ▸ one_ne_zero)

variable {w : X → ℝ}
  (wt : ∀ x ∈ tsupport w, ‖d.κ s₀.way i x‖ ≤ Way.L / 12 ∧
    d.χ s₀.way i (d.κ s₀.way i x) = x)
include wt

lemma test_support {y : X} (h : y ∈ tsupport (translateTest χ w)) : ‖y‖ ≤ Way.L / 12 := by
  refine closure_minimal ?_ (isClosed_le continuous_norm continuous_const) h
  intro z hz
  rw [translateTest, Function.mem_support] at hz
  obtain ⟨dz, p⟩ := Set.indicator_apply_ne_zero.mp hz
  have x := wt (d.χ s₀.way i z) (subset_tsupport _ (right_ne_zero_of_mul p))
  rw [k.left (le_of_lt dz)] at x
  exact x.1

lemma integral_test (f : X → E) :
    (∫ x, w x • f x) = ∫ y, translateTest χ w y • f (χ y) := by
  have dχ : ∀ y ∈ disk, HasFDerivWithinAt χ (fderiv ℝ χ y) disk y :=
    fun y h => ((k.cd (le_of_lt h)).differentiableAt
      (by decide)).hasFDerivAt.hasFDerivWithinAt
  have hi : InjOn χ disk := LeftInvOn.injOn (f₁' := κ) (fun _ h => k.left (le_of_lt h))
  have s : ∀ x ∉ χ '' disk, w x • f x = 0 := by
    intro x h
    have e : w x = 0 := by
      by_contra n
      have t := wt x (subset_tsupport _ n)
      exact h ⟨_, t.1.trans_lt (by norm_num [Way.L]), t.2⟩
    rw [e, zero_smul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero s,
    integral_image_eq_integral_abs_det_fderiv_smul volume disk_open.measurableSet dχ hi,
    ← integral_indicator disk_open.measurableSet]
  refine integral_congr_ae (.of_forall fun y => ?_)
  by_cases h : y ∈ disk <;> simp [h, translateTest, det_jacmat, jac, mul_smul]

end BoxKit

namespace Course
variable {c : Course} {d : Hy ℝ} {i : Hy UnitID} {y : Hy X}

abbrev fleck (c : Course) : Hy ℝ := (c.K ^ 2)⁻¹

lemma fleck_ne (c : Course) : Ev (c.fleck ≠ 0) :=
  c.Kpos.mono fun h => inv_ne_zero (pow_ne_zero _ h.ne')

lemma Length.ne (l : c.Length d) : Ev (d ≠ 0) :=
  l.pos.mono fun h => h.ne'

lemma Length.fleck (l : c.Length d) : c.fleck ≲[c.pay] d := by
  unfold Course.fleck
  ugrow [l.waves, l.small]

lemma narrow (l : c.Length d) {a : Hy (X → E)}
    (h : Magnify c.pay 1 (c.width y) y m a) :
    Magnify c.pay d c.fleck y m a := by
  refine h.shrink (.of_forall one_ne_zero)
    ((rr_size c.scale y).2.mono fun g => g.1.ne') l.small.bound ?_
  unfold fleck width K
  ugrow [rr_size c.scale y, c.scale.huge.one_lt]

lemma sj_via {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {z : Hy G}
    {a : Hy (X → E)} {g : Hy (G → X)} {d : Hy ℝ} (p : Ev (d ≠ 0))
    (h : Magnify b d d x m a) (e : Ev (g z = x))
    (off : SmoothJetAt b d (fun y => g y - x) z) :
    SmoothJetAt b m (a ∘ g) z :=
  h.via p p e (off.apply 0) (sj_sp off)

namespace Station
variable (g : c.Station i) (l : c.Length d)
include g l

lemma offset (t : Tile y) :
    Magnify c.pay d c.fleck y d (fun z => c.χ i z - c.χ i y) :=
  mag_offset ((g.view t).cd.mono And.left) (narrow l (g.view t).grad_χ)
    (by ugrow []) (by ugrow [l.fleck])

lemma pull (t : Tile y) {a : Hy (X → E)} (j : Magnify c.pay d d (c.χ i y) m a) :
    Magnify c.pay d c.fleck y m (a ∘ c.χ i) :=
  sj_via l.ne j (.of_forall (congrArg _ (zoom_zero ..))) (g.offset l t)

lemma weight (t : Box y) {w : Hy (X → ℝ)} (j : Magnify c.pay d d (c.χ i y) 1 w) :
    Magnify c.pay d c.fleck y 1 (translateTest (c.χ i) w) := by
  have u : Ev (y ∈ disk) := t.mono fun h => h.trans_lt (by norm_num [Way.L])
  have v := t.small.tile
  have k := narrow l (mag_jac (g.view v).grad_χ ((g.kit.and u).mono fun h => h.1.det h.2))
  have m : Magnify c.pay d c.fleck y 1 (fun z => jac (c.χ i) z * w (c.χ i z)) :=
    (k.mul (g.pull l v j)).mono (by ugrow [])
  exact m.local_eq (u.mono fun h => (disk_open.eventually_mem h).mono fun _ a => indicator_of_mem a _)

end Station

/-! ## Low-frequency tests and odd averaging -/

section
variable (c)

/-- Vanishing (up to negligible error) against local tests
on all power-intermediate scales. -/
def Misses (f : Hy (X → E)) : Prop :=
  ∀ (d : Hy ℝ), Ev (0 < d) → c.K⁻¹ ≺[c.pay] d → d ≺[c.pay] 1 →
  ∀ (x : Hy X) (w : Hy (X → ℝ)), Ev (ContDiff ℝ ∞ w) →
    Ev (∀ y ∈ tsupport w, ‖y - x‖ ≤ d) →
    (∀ y : Hy X, Magnify c.pay d d y 1 w) →
    ‖∫ y, w y • f y‖ ≺[c.scale.poly] 1

structure Test (d : Hy ℝ) (x : Hy X) (w : Hy (X → ℝ)) : Prop extends c.Length d where
  smooth : Ev (ContDiff ℝ ∞ w)
  supp : Ev (∀ y ∈ tsupport w, ‖y - x‖ ≤ 2 * d)
  mag (y : Hy X) : Magnify c.pay d d y 1 w

/-- Veiled on the finer two kinds of seats for this packet,
with single (polynomial) crude price. -/
structure Swell (i : Hy UnitID) (m : Hy ℝ) (f : Hy (Room → E)) : Prop where
  cost : m ≲[c.scale.poly] 1
  sea (x : Hy X) : c.OpenWater i x →
    Veil c.pay (plain c.scale x) (beam c.scale x c.pat.Φ) m f
  bay (_ : c.Station i) (y : Hy X) : Box y →
    Veil c.pay (c.χ i ∘ fine c.scale y) (beat c.scale y) m f

end

lemma Misses.of {a : Hy (X → E)}
    (h : ∀ (d : Hy ℝ) (x : Hy X) (w : Hy (X → ℝ)),
      c.Test d x w → Ev (a x ≠ 0) →
      ‖∫ y, w y • a y‖ ≺[c.scale.poly] 1) :
    c.Misses a := by
  intro d p l s z w u b m
  by_cases e : Ev (∃ x ∈ tsupport w, a x ≠ 0)
  · obtain ⟨x, e⟩ := ev_exists.mp e
    refine h d x w ⟨⟨p, l, s⟩, u, ?_, m⟩ (e.mono And.right)
    filter_upwards [b, e] with _ b e y hy
    linarith only [norm_sub_le_norm_sub_add_norm_sub y z x, b y hy, b x e.1, norm_sub_rev x z]
  have zero : Ev ((∫ y, w y • a y) = 0) := by
    filter_upwards [ev_not.mpr e] with _ e
    have t (y) : w y • a y = 0 := by
      by_cases b : w y = 0
      · rw [b, zero_smul]
      · push Not at e
        rw [e y (subset_tsupport _ b), smul_zero]
    simp [t]
  vgrow [zero]

variable {w : Hy (X → ℝ)}

lemma Test.close (t : c.Test d x w) (h : Ev (y ∈ tsupport w)) :
    ‖y - x‖ ≲[c.pay] d := by
  ugrow [(t.supp.and h).mono fun z => z.1 _ z.2]

lemma Test.near (t : c.Test d x w) (h : Ev (y ∈ tsupport w)) : c.Near y x :=
  (t.close h).trans_strict t.small

lemma Harbor.covers (u : c.Harbor i x) (t : c.Test d x w) :
    Ev (∀ y ∈ tsupport w, ‖c.κ i y‖ ≤ Way.L / 12 ∧ c.χ i (c.κ i y) = y) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun h => ev_and.mpr (u.into (t.near h))

lemma Pace.mag {r : Hy ℝ} (l : c.Pace d p) {y : Hy X} (j : Fin 4)
    (k : Ev (factor d r j = d)) (a : Magnify c.pay d r y 1 w) :
    SmoothJetAt c.pay 1 (fun t : ℝ => w (y + t • step p j)) 0 :=
  mag_step a j ((k.and l.length.ne).mono fun h => h.1.symm ▸ h.2)
    (by ugrow [l.less, k])

namespace Swell
variable [CompleteSpace E] (a : c.Swell i m f) (odd : Ev (Slant f)) (sm : Ev (ContDiff ℝ ∞ f))
include a odd sm

lemma outer (u : c.Via i x) (t : c.Test d x w) :
    ‖∫ y, w y • f (y, 0)‖ ≺[c.scale.poly] 1 := by
  obtain ⟨p, l⟩ := t.pace
  obtain ⟨j, fast⟩ := u.passage.fast l
  refine weighted_sample (v := step p j) (z := x) (q := id) fast a.cost odd sm fun y h => ?_
  have n := t.near h
  refine ⟨?_, l.mag j (.of_forall (factor_same ..)) (t.mag y),
    u.passage.sweep l (t.close h) j (a.sea y (u.water n))⟩
  filter_upwards [Navigate.smaller n one_pos, t.smooth] with _ n sm
  exact ⟨(abs_lt.mp n).2.le, contDiffAt_id, sm.contDiffAt⟩

lemma inner (u : c.Harbor i x) (t : c.Test d x w) :
    ‖∫ y, w y • f (y, 0)‖ ≺[c.scale.poly] 1 := by
  have ku := u.station.kit.and (u.covers t)
  refine (Budget.Bound.of_ev_eq (ku.mono fun h => congrArg norm
    (h.1.integral_test h.2 (fun y => f (y, 0))))).trans_strict ?_
  obtain ⟨p, l⟩ := t.pace
  refine weighted_sample (v := step p 0) (z := 0) l.fast a.cost odd sm fun y h => ?_
  have b : Box y := (ku.and h).mono fun h => h.1.1.test_support h.1.2 h.2
  have mag := u.station.weight t.toLength b (t.mag _)
  refine ⟨?_, l.mag 0 (.of_forall (tx_zero ..)) mag, Veil.box (a.bay u.station y b) l.short⟩
  filter_upwards [b, (u.station.view b.small.tile).cd, mag.cd t.ne c.fleck_ne] with _ b cd cw
  rw [sub_zero]
  exact ⟨b.trans (by norm_num [Way.L]), cd.1, cw⟩

lemma misses (g : c.Start)
    (support : ∀ x : Hy X, Ev (f (x, 0) ≠ 0) → Inside x ∧ c.Striped i x) :
    c.Misses (freeze f 0) := by
  refine .of fun d x w t n => ?_
  obtain ⟨h, k⟩ := support x n
  rcases g.window h k with u | u
  · exact a.inner odd sm u t
  · exact a.outer odd sm u t

end Swell

end Course

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward
