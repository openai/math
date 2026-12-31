module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen.Split
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice

/-!
# Parameterizing the outgoing rays by level

Level increases along these rays. We invert, compute the new velocity,
and obtain all geometry needed for the front of a conormal solve,
including plot estimates when varying frequency. Near the calibration
aim we have sharper information on where we hit the screen and
localization to the prism for points en route.

Inputs as in Split. Two coordinate systems for an event
(`Route` in both cases): a ray (spatial foot and slice direction)
plus time or plus level. See also `Studio` for definitions.
All on the print patch; rays near the reference.

* Identities (`Trace`) for the conormal data (`Seat.front`) at an event,
  in terms of the time coordinates (`path`). First just the algebra,
  for the nominal operator (no perturbation).
* Level transversality and the inverse chart: `hit` computes
  an event from the level coordinates of this seat.
* The `Ret.Setup` conditions for the wave solve (allowing perturbation),
  using `hit` for the front's ray map. This and later steps are for
  a good seat and a frequency in its wide band (`Seated.setup`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen

set_option autoImplicit false

public section
noncomputable section

open scoped Dominance Est EvRW

open Ep (K l)
open ER Packet Canon PS
open scoped Matrix Matrix.Norms.Elementwise
open scoped Accelerate EstAuto
open Ret (grad)
open scoped Topology

-- Useful when restricting to a ray segment.

theorem segment_bound {d : ℝ} {x y : ℋ ℝ} (hy : K.Bd d y) (h : Ev (x ∈ Set.uIcc 0 y)) :
    K.Bd d x :=
  hy.mono_left (h.mono fun hi => by
    simpa only [sub_zero, Real.norm_eq_abs] using Set.abs_sub_left_of_mem_uIcc hi)

variable [Epoch]

/-- Foot/direction and a parameter: time or level. -/
abbrev Route := Ray.Phase 3 × ℝ
abbrev start : Route := (post, 0)

variable {c : Tint}

@[expose] section
variable [Cur]

def form (c : Tint) (p : Route) := (metric c (event c p)).inv

namespace Seat

variable (q : Seat c)

def normal (p : Route) := grad q.s (event c p)

/-- Level derivative with respect to affine time. -/
def rise (p : Route) := (form c p).bil (mom c p) (q.normal p)

/-- Metric square of level differential. -/
def square (p : Route) := (form c p).bil (q.normal p) (q.normal p)

/-- Level derivative with respect to coordinate time. -/
def slope (p : Route) := q.rise p / raised c p 0

/-- The b coefficient in the conormal solve. -/
def bAt (p : Route) := (form c p 0 0)⁻¹ * (2 * q.rise p)

/-- Velocity in level parameterization. -/
def speed (p : Route) := (q.rise p)⁻¹ • raised c p

/-- Route in level to route in time. -/
def passage (p : Route) := (p.1, q.moment p)

end Seat
end

/-- Ray and time through event x, for the k-direction. -/
@[expose] def path [Cur] (c : Tint) (k : X 3) (x : X 4) : Route :=
  through c (Aim.dir k, x)

/-- Take an event x and level a; keep the ray, use a instead of time. -/
@[expose] def lane [Cur] (c : Tint) (k : X 3) (z : X 4 × ℝ) : Route :=
  ((path c k z.1).1, z.2)

theorem front_ray [Cur] (q : Seat c) (k : X 3) (z : X 4 × ℝ) :
    (q.front k).ray z = q.hit (lane c k z) := rfl

/-- Identities at x with time coordinates p. -/
structure Trace [Cur] (q : Seat c) (k : X 3) (x : X 4) (p : Route) : Prop where
  path_eq : path c k x = p
  event_eq : event c p = x
  cov : grad (q.front k).phase x = mom c p
  wave : ((q.front k).q x).ell = (form c p 0 0)⁻¹ • form c p
  eik : ((q.front k).q x).ell.bil (grad (q.front k).phase x) (grad (q.front k).phase x) = 0
  b : (q.front k).b x = q.bAt p
  divisor (η : ℝ) : (q.front k).divisor x η =
    (form c p 0 0)⁻¹ * (2*q.rise p + η*q.square p)
  speed : (q.front k).velocity x = q.speed p

omit [Epoch] in
private theorem inv_cap₀ {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
    {f : ℋ (E → ℝ)} {x : ℋ E} {d : ℝ}
    (hf : K.Sym d 0 f x) (h : K.Mag 0 (f x)) : K.Sym d 0 (fun y => (f y)⁻¹) x := by
  have g := hf.inv (by dominance only [h]) h.2.ne_zero
  est [g]

/-! ## Identities along a path

No use yet of split geometry or even `Seated`. Algebraic identities;
`speed` will give the velocity once we change coordinates. -/

variable [ShortRoutes]
variable {q : ℋ (Seat c)} {p : ℋ Route}

theorem event_here (c : Tint) (hp : Around start p) : Here (event c p) :=
  ((event_sends c).go hp).here

variable [Ep.Photo]

theorem form_cap (c : Tint) (hp : Around start p) :
    K.Sym Ep.z 0 (form c) p :=
  ((metric_inv_sends c).comp (event_sends c) |>.glide hp).cap
    (metric_inv_bd c (event_here c hp))

theorem form_mag (c : Tint) (hp : Around start p) :
    K.Mag 0 (form c p 0 0) :=
  metric_00 c (event_here c hp)

variable [Ladder]
variable {k : ℋ (X 3)} {x : ℋ (X 4)} {a : ℋ ℝ}

theorem trace_event (q : ℋ (Seat c)) (hp : Around start p) (hk : Ev (Aim.dir k = p.1.2)) :
    Ev (Trace q k (event c p) p) := by
  evt [hk, through_event c hp, grad_phi_event c hp, metric_temporal c (event_here c hp),
    (flight c hp).null, (form_mag c hp).2.ne_zero] with hk pathAt covAt temp null nz
  have cov : grad (q.front k).phase (event c p) = mom c p := by
    unfold Seat.front
    simp only [hk]
    exact covAt
  have wave : ((q.front k).q (event c p)).ell = (form c p 0 0)⁻¹ • form c p := by
    change (Wave.wpOf (tensor (Ep.nom c.sender).g _)).ell = _
    rw [nom_metric]
    exact temp.ell_wpOf
  have n : grad (q.front k).s (event c p) = q.normal p := rfl
  have b : (q.front k).b (event c p) = q.bAt p := by
    rw [Ret.Front.b, cov, wave, n, Mat.smul_bil, smul_eq_mul, mul_left_comm]
    rfl
  refine ⟨?_, rfl, cov, wave, ?_, b, ?_, ?_⟩
  · rwa [path, hk]
  · rw [cov, wave, Mat.smul_bil, form, null, smul_zero]
  · intro η
    rw [Ret.Front.divisor, b, wave, n, Mat.smul_bil, smul_eq_mul]
    unfold Seat.square Seat.bAt
    ring
  · rw [Ret.Front.velocity, b, wave, cov, Mat.smul_mv, smul_smul]
    have e : 2 / q.bAt p * (form c p 0 0)⁻¹ = (q.rise p)⁻¹ := by
      unfold Seat.bAt
      field_simp
    rw [e]
    rfl

namespace Wide

variable {s : ℋ (Canvas c)} (hk : Wide s k)
include hk

theorem path_sends : Sends (path c k) 0 start :=
  (through_sends c).comp ((Sends.const hk.dir_here).pair (Sends.id _))

theorem lane_sends : Sends (lane c k) (0, 0) start := by
  have i := Sends.id ((0 : X 4), (0 : ℝ))
  exact ((hk.path_sends.comp i.fst).fst.pair i.snd :)

theorem path_ball (hx : Here x) : Around start (path c k x) :=
  hk.path_sends.go hx.around

theorem lane_ball (hx : Here x) (ha : Here a) : Around start (lane c k (x, a)) :=
  hk.lane_sends.go (hx.around.pair ha.around)

theorem lane_near {d : ℝ} (hx : NearOut s x) (ha : K.Bd d a) (hd : -c.h ≤ d) :
    K.Bd d (lane c k (x, a) - (s.aim.origin, (0 : ℝ))) :=
  ((((hk.near_foot hx).bd.prodMk hk.angle).mono hd).prodMk (ha.sub .zero) :)

theorem trace (q : ℋ (Seat c)) (hx : Here x) : Ev (Trace q k x (path c k x)) := by
  have g := trace_event q (k := k) (hk.path_ball hx) (Ev.all rfl)
  have h : Ev (event c (path c k x) = x) := event_through c (hk.dir_here.pair hx.around)
  evrw [h] at g
  exact g

end Wide

/-! ## The level derivative -/

variable [Anchor] [Ep.TiltKit] [Ep.SightKit]

namespace Seated
open scoped Price VDom

variable (hq : Seated q)
include hq

theorem normal_cap (hp : Around start p) : K.Sym Ep.z 0 q.normal p :=
  ((event_sends c).glide hp).kthen (hq.grad_s (event_here c hp))

theorem rise_cap (hp : Around start p) : K.Sym Ep.z 0 q.rise p := by
  have g := flight c hp
  unfold Seat.rise
  est [form_cap c hp, g.mom_glide.cap g.mom_bd, hq.normal_cap hp]

theorem square_cap (hp : Around start p) : K.Sym Ep.z 0 q.square p := by
  unfold Seat.square
  est [form_cap c hp, hq.normal_cap hp]

theorem bAt_cap (hp : Around start p) : K.Sym Ep.z 0 q.bAt p := by
  have h : K.Sym Ep.z 0 (fun p => form c p 0 0) p := by est [form_cap c hp]
  unfold Seat.bAt
  est [inv_cap₀ h (form_mag c hp), hq.rise_cap hp]

private theorem gap_center :
    K.Mag 0 (q.square q.place) ∧
    Ev (0 < q.square q.place ∧ 100*q.square q.place < 2*q.rise q.place) := by
  have e : Ev (q.square q.place = q.trio.dot (q.part false) (q.part false) ∧
      q.rise q.place = q.trio.dot q.trio.k (-q.part false)) := by
    have n : Ev (q.normal q.place = -q.part false) := hq.grad_center
    evt [n]
    unfold Seat.square Seat.rise
    rw [n, Mat.bil_neg_left, Mat.bil_neg_right, neg_neg]
    exact ⟨rfl, rfl⟩
  refine ⟨(hq.self_mag false).congr (e.mono fun h => h.1.symm), ?_⟩
  evt [e, hq.separation_center] with e g
  rwa [e.1, e.2]

/-- Gap between square and rise at the center persists throughout the patch. -/
private theorem gap (hp : Around start p) :
    K.Mag 0 (q.square p) ∧ Ev (0 < q.square p ∧ 20*q.square p < 2*q.rise p) := by
  have a := cap_close hp hq.place_ball (fun _ h => hq.square_cap h)
  have b := cap_close hp hq.place_ball (fun _ h => hq.rise_cap h)
  exact ⟨by dominance only [a, hq.gap_center.1], by vdom [a, b, hq.gap_center]⟩

theorem rise_mag (hp : Around start p) : K.Mag 0 (q.rise p) := by
  vdom [hq.gap hp, (hq.rise_cap hp).kval]

theorem rise_pos (hp : Around start p) : Ev (0 < q.rise p) := by vdom [hq.gap hp]

theorem bAt_mag (hp : Around start p) : K.Mag 0 (q.bAt p) := by
  unfold Seat.bAt
  dominance +defeq only [hq.rise_mag hp, form_mag c hp]

theorem slope_mag (hp : Around start p) : K.Mag 0 (q.slope p) := by
  unfold Seat.slope
  dominance +defeq only [hq.rise_mag hp, (flight c hp).mag]

theorem speed_time (hp : Around start p) :
    Ev (0 < q.speed p 0) ∧ K.Mag 0 (q.speed p 0) := by
  simp only [Seat.speed, Pi.smul_apply, smul_eq_mul]
  constructor
  · evt [hq.rise_pos hp, (flight c hp).pos] with g h
    exact mul_pos (inv_pos.mpr g) h
  · dominance +defeq only [hq.rise_mag hp, (flight c hp).mag]

/-! ### Using the level as coordinate -/

theorem level : Sends q.level start 0 :=
  hq.s_sends.comp (event_sends c)

theorem level_time (hp : Around start p) :
    Ev (∀ r, Tangent q.level p (0, r) (q.slope p * r)) := by
  have hx := event_here c hp
  evt [event_velocity c hp, (hq.s_sends.glide hx.around).diff, metric_temporal c hx]
    with v d g
  intro r
  have h := (v r).push d
  have e : q.slope p * r =
      fderiv ℝ q.s (event c p) ((r / raised c p 0) • raised c p) := by
    rw [map_smul, smul_eq_mul, ← grad_dot]
    unfold Seat.slope Seat.rise Seat.normal form raised
    rw [g.lorentz.symm.inv.bil, Mat.bil_eq_dot]
    ring
  rw [e]
  exact h

/-- Time as a function of ray and level. -/
theorem moment : ShearInv q.level q.moment start 0 := by
  refine hq.level.unshear hq.place_ball (hq.slope_mag hq.place_ball) ?_
  exact (hq.level_time hq.place_ball).mono fun h r => (h r).eqn

theorem passage : Sends q.passage start start :=
  (Sends.id start).fst.pair hq.moment.toSends

theorem hit : Sends q.hit start 0 :=
  (event_sends c).comp hq.passage

theorem hit_s (hp : Around start p) : Ev (q.s (q.hit p) = p.2) :=
  hq.moment.right hp

theorem hit_level (hp : Around start p) :
    Ev (q.hit (p.1, q.level p) = event c p) := by
  evt [hq.moment.left hp] with h
  unfold Seat.hit
  rw [h]
  rfl

theorem moment_center : Ev (q.moment (q.aim.origin, 0) = q.time) := by
  have h := hq.moment.left hq.place_ball
  have g : Ev (q.level q.place = 0) := Ev.all (s_center q)
  evrw [g] at h
  exact h

theorem hit_center : Ev (q.hit (q.aim.origin, 0) = q.center) := by
  evt [hq.moment_center] with h
  unfold Seat.hit
  rw [h]
  rfl

/-- Level velocity of events. -/
theorem hit_speed (hp : Around start p) :
    Ev (Tangent q.hit p (0, 1) (q.speed (q.passage p))) := by
  have ht := hq.passage.go hp
  have germ : Ev ((fun z => q.hit (z.1, q.level z)) =ᶠ[𝓝 (q.passage p)] event c) :=
    ht.germ (fun _ h => hq.hit_level h)
  evt [germ, hq.moment.right hp, hq.level_time ht, (hq.hit.glide hp).diff, event_velocity c ht,
    (hq.slope_mag ht).2.ne_zero, (flight c ht).mag.2.ne_zero] with germ rr h d v m n
  let z := q.passage p
  let r := (q.slope z)⁻¹
  -- A time increment r corresponds to level increment 1;
  -- apply the chain rule for hit ∘ change of coordinates = event.
  have e : (z.1, q.level z) = p := Prod.ext rfl rr
  have a : Tangent (fun z => (z.1, q.level z)) z (0, r) (0, 1) := by
    rw [← mul_inv_cancel₀ m]
    exact (Tangent.id z _).fst.pair (h r)
  replace d := Tangent.atPoint d (0, 1)
  have b := (a.seq (by rw [e]; exact d)).unique (v r) germ
  rw [b] at d
  have hr : r / raised c (q.passage p) 0 = (q.rise (q.passage p))⁻¹ := by
    dsimp only [r, z, Seat.slope]
    rw [inv_div]
    field_simp
  rw [hr] at d
  exact d

/-! ## The front

Now check the divisor (by the gap inequality) and ray identities. -/

section
variable (hk : Wide q.page k)
include hk

theorem b_mag (hx : Here x) : K.Mag 0 ((q.front k).b x) :=
  (hq.bAt_mag (hk.path_ball hx)).congr ((hk.trace q hx).mono fun h => h.b.symm)

theorem b_close (hx : Here x) :
    K.Bd (-0.7*l) ((q.front k).b x - (q.front q.aim.ξ).b q.center) := by
  have b := cap_close (hk.path_ball hx) hq.place_ball (fun _ h => hq.bAt_cap h)
  have g := trace_event q (k := q.aim.ξ) hq.place_ball (Ev.all rfl)
  refine b.congr ?_
  evt [hk.trace q hx, g] with h g
  rw [← h.b, ← g.b]
  rfl

private theorem divisor (hx : Here x) {η : ℋ ℝ} (hη : Ev (|η| ≤ 10)) :
    K.Lo 0 ((q.front k).divisor x η) := by
  have hp := hk.path_ball hx
  have h : K.Lo 0 (2*q.rise (path c k x) + η*q.square (path c k x)) := by
    have e : Ev (-(10*q.square (path c k x)) ≤ η*q.square (path c k x)) := by
      evt [(hq.gap hp).2, hη] with g h
      rw [← neg_mul]
      exact mul_le_mul_of_nonneg_right (abs_le.mp h).1 g.1.le
    vdom [e, hq.gap hp]
  suffices u : K.Lo 0 ((form c (path c k x) 0 0)⁻¹ *
      (2*q.rise (path c k x) + η*q.square (path c k x))) from
    u.congr ((hk.trace q hx).mono fun h => (h.divisor _).symm)
  dominance +defeq only [form_mag c hp, h]

theorem front_sends : Sends (q.front k).ray (0, 0) 0 :=
  hq.hit.comp hk.lane_sends

variable (hx : Here x) (ha : Here a)
include hx ha

theorem ray_s : Ev (q.s ((q.front k).ray (x, a)) = a) :=
  hq.hit_s (hk.lane_ball hx ha)

theorem ray_trace :
    Ev (Trace q k ((q.front k).ray (x, a)) (q.passage (lane c k (x, a)))) :=
  (trace_event q (k := k) (hq.passage.go (hk.lane_ball hx ha)) (Ev.all rfl) :)

theorem ray_foot :
    Ev (foot c (Aim.dir k, (q.front k).ray (x, a)) = foot c (Aim.dir k, x)) := by
  evt [hq.ray_trace hk hx ha] with h
  exact congrArg (fun z => z.1.1) h.path_eq

theorem ray_comp :
    Ev (∀ b, (q.front k).ray ((q.front k).ray (x, a), b) = (q.front k).ray (x, b)) := by
  evt [hq.ray_trace hk hx ha] with h
  intro b
  rw [front_ray]
  unfold lane
  rw [h.path_eq]
  rfl

omit ha in
theorem ray_self :
    Ev ((q.front k).ray (x, q.s x) = x) := by
  evt [hq.hit_level (hk.path_ball hx), hk.trace q hx] with h g
  have s : q.level (path c k x) = q.s x := congrArg q.s g.event_eq
  rw [s, g.event_eq] at h
  exact h

theorem ray_vel :
    Ev (pd (.inr ()) (q.front k).ray (x, a) = (q.front k).velocity ((q.front k).ray (x, a))) := by
  evt [(hk.path_sends.glide hx.around).diff, hq.ray_trace hk hx ha,
    hq.hit_speed (hk.lane_ball hx ha)] with d g v
  have i := Tangent.id (x, a) (0, 1)
  have t := i.fst.push d
  simp only [map_zero] at t
  have u : Tangent (lane c k) (x, a) (0, 1) (0, 1) := t.fst.pair i.snd
  rw [g.speed, pd, axis_inr]
  exact (u.seq v).eqn

end

/-! ## Setup -/

section
variable {E : Type} [NormedAddCommGroup E]

omit [Epoch] hq in
private theorem exact_negl {x : ℋ E} (h : Ev (x = 0)) : K.Negl x :=
  Scale.Negl.zero.congr (h.mono fun h => h.symm)

omit [Epoch] hq in
private theorem sub_negl {x y : ℋ E} (h : Ev (x = y)) : K.Negl (x-y) :=
  exact_negl (h.mono fun e => sub_eq_zero.mpr e)

end

/-- Conormal geometry for wide-band frequency k on a good seat. -/
theorem setup (hk : Wide q.page k)
    {ι : Type} [Fintype ι] {u : ℋ (Wave.LinearEq ι)}
    (hu : Ret.Good u) (hn : Ret.Good (Ep.nom c.sender).p)
    (close : ∀ x : ℋ (X 4), Here x →
      K.Bd (-0.1) ((u x).p - (Ep.nom c.sender).p.prin x)) :
    Ret.Setup c.x c.h u (q.front k) where
  toGood := hu
  slow := by price only [gaps c]
  fast := by price only [gaps c]
  cap := by price only [gaps c]
  freq := hk.ell_mag
  pos := hk.ell_pos
  center := hq.center_bd
  time := by
    evt [hq.schedule] with h
    change event c q.place 0 ∈ _
    rwa [event_time]
  screen := by
    change K.Bd _ (q.s q.center)
    simp only [s_center]
    exact Scale.Bd.zero
  qreg := hn.principal
  close := close
  sreg _ hx := hq.s_sends.gentle (Here.around hx)
  phase _ hx := ⟨(phase_sends c hk.dir_here).gentle (Here.around hx),
    ((grad_sends c hk.dir_here).glide (Here.around hx)).gentle (grad_bd c hk.dir_here hx)⟩
  eik _ hx := exact_negl ((hk.trace q hx).mono fun h => h.eik)
  root _ hx _ hη := hq.divisor hk hx hη
  velocity x hx := by
    have h : Ev ((q.front k).velocity x = q.speed (path c k x)) :=
      (hk.trace q hx).mono fun h => h.speed
    evrw [h]
    obtain ⟨pos, mag⟩ := hq.speed_time (hk.path_ball hx)
    exact ⟨pos, mag.2⟩
  ray _ hx _ ha := by
    have g := hq.front_sends hk
    have h := (Here.around hx).pair (Here.around ha)
    exact ⟨(g.go h).here, g.gentle h⟩
  ray_s _ hx _ ha := sub_negl (hq.ray_s hk hx ha)
  ray_vel _ hx _ ha := sub_negl (hq.ray_vel hk hx ha)
  ray_self _ hx := sub_negl (hq.ray_self hk hx)
  ray_comp _ hx _ ha _ _ := sub_negl ((hq.ray_comp hk hx ha).mono fun h => h _)

/-! ## Varying frequency

As in `Tune.phase_plot`. Geometry depends only on direction; we apply
the `Sends` calculus to its very small variation. -/

section
variable {m : PlotKind} {κ : ℋ (ℝ → X 3)}

private theorem ray (hx : Here x) (ha : Here a) :
    Sends (fun w => q.ray ((w, x), a)) pole 0 := by
  have i := (through_sends c).comp ((Sends.id _).pair (Sends.const hx.around))
  exact (hq.hit.comp (i.fst.pair (Sends.const ha.around)) :)

variable (hk : Tune q.page m κ)
include hk

theorem b_inv_plot (hx : Here x) :
    K.Plot m (fun t => ((q.front (κ t)).b x)⁻¹) := by
  have g : K.Plot m (fun t => (q.bAt (path c (κ t) x))⁻¹) := by
    refine hk.at_dir (fun w => (q.bAt (through c (w, x)))⁻¹) ?_
    intro w hw
    have i := (through_sends c).comp ((Sends.id _).pair (Sends.const hx.around))
    exact ((i.glide hw).kthen (inv_cap₀ (hq.bAt_cap (i.go hw)) (hq.bAt_mag (i.go hw))) :)
  exact g.congr fun t ht => ((hk.wide t ht).trace q hx).mono fun h => congrArg _ h.b.symm

theorem ray_plot (hx : Here x) (ha : Here a) :
    K.Plot m (fun t => (q.front (κ t)).ray (x, a)) :=
  hk.at_dir_sends (hq.ray hx ha)

theorem ray_shift :
    ∃ d > c.h, ∀ t : ℋ ℝ, K.PlotDom m t → ∀ (x : ℋ (X 4)), Here x → ∀ (a : ℋ ℝ), Here a →
      K.Bd (-d) ((q.front (κ t)).ray (x, a) - (q.front (κ 1)).ray (x, a)) := by
  obtain ⟨d, hd, g⟩ := hk.angle
  refine ⟨d, hd, fun t ht _ hx _ ha => ?_⟩
  exact ((hq.ray hx ha).lip (hk.wide t ht).dir_here hk.base.dir_here (g t ht) :)

end

/-! ## Screen and segment localization -/

section
variable (hk : Wide q.page k)
include hk

theorem screen_here (hx : Here x) : Here ((q.front k).screen x) :=
  ((hq.front_sends hk).go (hx.around.pair Around.refl)).here

/-- At screen hit the payload argument is the slice foot. -/
theorem screen_target (hx : Here x) :
    Ev (q.target (Aim.dir k, (q.eye true).Y ((q.front k).screen x)) =
      foot c (Aim.dir k, x)) := by
  have g := hq.target_screen (w := Aim.dir k) (hq.screen_here hk hx) (hq.ray_s hk hx here_zero)
  evt [g, hq.ray_foot hk hx here_zero] with g h
  exact g.trans h

variable (hx : NearOut q.page x)
include hx

theorem screen_near :
    K.Bd (-c.h) ((q.front k).screen x - q.center) := by
  evrw [← hq.hit_center]
  exact (hq.hit.lip (hk.lane_ball (hx.here hk.toReady) here_zero)
    (hk.origin_ball.pair Around.refl) (hk.lane_near hx .zero le_rfl) :)

omit hk in
theorem exit_level_bd : K.Bd (-l) (q.s x) := by
  have d := hq.s_sends.lip (hx.here hq.toReady).around hq.center_here.around
    ((hx.prism hq.toReady).bd.sub hq.center_bd)
  simpa only [s_center, sub_zero] using d

/-- For x near exit, between x and screen the ray stays in the prism. -/
theorem segment_prism (ha : Ev (a ∈ Set.uIcc 0 (q.s x))) :
    Ep.Prism ((q.front k).ray (x, a)) := by
  have hb := segment_bound (hq.exit_level_bd hx) ha
  have hare := short_here hb
  -- Thus time of this intermediate level is close to center time.
  have g := hq.moment.toSends.lip (hk.lane_ball (hx.here hk.toReady) hare)
    (hk.origin_ball.pair Around.refl) (hk.lane_near hx hb (by price only [height c]))
  evrw [hq.moment_center] at g
  have ht : K.Bd (-l) (q.moment (lane c k (x, a))) := by vdom [g, hq.time_bd]
  exact (event_prism (hk.near_box hx) ht :)

theorem screen_prism : Ep.Prism ((q.front k).screen x) :=
  hq.segment_prism hk hx (Ev.all Set.left_mem_uIcc)

end

/-! At the exact aim. -/

omit [Anchor] [Ep.TiltKit] [Ep.SightKit] in
theorem ray_exit :
    Ev (∀ a, (q.front q.aim.ξ).ray (q.page.exit, a) = q.hit (q.aim.origin, a)) := by
  evt [foot_slice c hq.w_here hq.z_here] with h
  intro a
  change q.hit ((foot c (q.aim.w, q.page.exit), q.aim.w), a) = _
  rw [h]
  rfl

theorem screen_exit :
    Ev ((q.front q.aim.ξ).screen q.page.exit = q.center) := by
  evt [hq.ray_exit, hq.hit_center] with g h
  exact (g _).trans h

theorem ray_exit_level (ha : Here a) :
    Ev ((q.front q.aim.ξ).ray (q.page.exit, q.level (q.aim.origin, a)) =
      event c (q.aim.origin, a)) := by
  have hp : Around start (q.aim.origin, a) := hq.origin_ball.pair ha.around
  evt [hq.ray_exit, hq.hit_level hp] with g h
  exact (g _).trans h

end Seated

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen
