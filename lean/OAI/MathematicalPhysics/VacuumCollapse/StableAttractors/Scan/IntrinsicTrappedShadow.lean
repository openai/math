module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SecondFoundryInstalled
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdFillBase
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan.FourthRaysTravel -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan.FourthRaysRedshift -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LinValid -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthSegment -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Bounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Change -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneRadialDepth

-- internal

/-!
# Sharp scanner shadowing on rays that are trapped for all time

Part of the additional intrinsic-emitter argument;
`trappedShadow` gives a relative flow comparison as input to the redshift gap.

An all-time trap precludes bursts; otherwise the scanner itinerary bounds
would constrain the remaining duration. Then use the quiet shadow estimate
with launch-dependent allowance, from small depth near the mark.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan

set_option autoImplicit false

open Ep (K H station)
open Cyl

/-- Any normalized trapped ray shadows the station flow on bounded intervals,
with error small even relative to initial distance to the station mark plus
a floor at `H^(-0.02)`. -/
@[expose] public def TrappedShadow [Epoch] : Prop :=
  ∀ {g : ℋ GField} {a b : ℋ ℝ} {z : ℋ (Ray.Phase 3)},
    (∀ x : ℋ (X 4), Ev (x ∈ Ep.work 4) →
      K.Bd (-1000 * Ep.p) (tape 1 g x - tape 1 (ER.tensor Ep.gStar) x)) →
    Ev (Ray.freq z = 1 ∧ ∀ t, Ray.Segment g a t z (Ep.work 4)) →
    ordinary.Dom (b - a) 1 →
    Ev (Ray.Segment (station.G .inner) a b z (tube 1)) ∧
      Cv ((H.val ^ (-0.02 : ℝ) + dist z (Ray.dir (station.mark.z a)))⁻¹ •
        (Ray.flow g 0 a b z - Ray.flow (station.G .inner) 0 a b z)) 0

-- begin internal

section
open scoped Dominance EvRW VDom VPrice
open scoped Accelerate
open Real (log)
open Brew (Pantry recipe)

local notation "I" => (Region.interior)
variable [Epoch]

/-- Interior cruises forced quiet by forward extension.
A burst puts us at a knot (to power accuracy), but by scanning for another
large multiple of `log K` we'd have to get a free prefix too long to start at a knot. -/
private lemma quiet [AtlasDay] {A : ℋ Atmosphere} {z : ℋ Route} {a b : ℋ ℝ}
    (all : ∀ s t : ℋ ℝ, Cruise A I s t z) (dur : ordinary.Dom (b - a) 1) :
    Quiet A I a b z := by
  refine ⟨all a b, dur, ?_⟩
  intro s _ on
  obtain ⟨T, pos, big⟩ : ∃ T : ℝ, 0 < T ∧ 2.06 * Ep.b < T :=
    (exists_gt (max 0 _)).imp fun _ => max_lt_iff.mp
  let t : ℋ ℝ := s + T * log K.val
  have c := all s t
  obtain ⟨l, burst⟩ := (c.fly .left).good.loud on
  have met : Meets (z s) (.bend l) :=
    ⟨burst.ok, show ¬ K.Lo 0 ((z s).pt - l.pt) from by vdom [burst.near, shutter_small]⟩
  have wt : Weight ((z t).t - (z s).t) T := by
    evrw [(c.fly .right).time, (c.fly .left).time]
    simpa only [t, add_sub_cancel_left, mul_one] using Weight.logK.exp_mul T
  have st : Ev (s ≤ t) :=
    (K.large_log 0).mono fun h => le_add_of_nonneg_right (mul_nonneg pos.le h)
  have reach := c.scan st (by simp only [t, add_sub_cancel_left]; dominance only [K.log_mag])
  obtain ⟨x, d, free, paid, bound, _⟩ := AtlasDay.paid_head reach wt
  have zero := paid.unique (Weight.zero (AtlasDay.exit free met))
  linarith only [zero, big, (le_max_right _ _).trans bound.1]

omit [Epoch] in
private lemma event_le (t : ℝ) (z w : Ray.Phase 3) :
    dist (Ray.event t z) (Ray.event t w) ≤ dist z w := by
  rw [Ray.event, Ray.event, dist_eq_norm, ← X.cons_sub, X.norm_cons]
  vprice only

local notation "W" => (station.wide Side.inner)
variable {a b : ℋ ℝ} {z : ℋ (Ray.Phase 3)}

/-- A wide station endpoint stays within the launch distance to the mark
(up to subpower loss). -/
private lemma axis [Stage] (unit : Ev (Ray.freq z = 1)) (short : ordinary.Dom (b - a) 1) :
    K.g.Dom (dist (Ray.event b (Ray.flow W 0 a b z)) (station.orbit.ray b))
      (dist z (Ray.dir (station.mark.z a))) := by
  obtain ⟨C, reg⟩ := Stage.regular I
  obtain ⟨B, _, lip⟩ := Ray.segment_lipschitz 3 C
  have fac := K.mag_exp_zero (show ordinary.Dom (B * |b - a|) 1 from by vdom [short])
  suffices Ev (dist (Ray.event b (Ray.flow W 0 a b z)) (station.orbit.ray b) ≤
      Real.exp (B * |b - a|) * dist z (Ray.dir (station.mark.z a))) by
    vdom [this, fac]
  have surface : Ev (∀ t, gap (station.H .inner) (station.mark.x t) = 0) :=
    Ev.forall_iff.mpr Stage.print_gap
  evt [reg, unit, Stage.wide_flows (σ := .inner) unit a b, Stage.good,
    surface, Stage.wide_eq] with r u f g surface eqn
  change Ray.Regular W C at r

  -- The station mark itself propagates exactly under W.
  obtain ⟨_, ns, _⟩ := g.geo.ns
  let p := station.mark.orbit
  have seg : Ray.Segment (station.G .inner) a b (p.p a) (tube 1) := by
    refine ⟨ns.north.flows a b, fun t _ => ?_⟩
    unfold p
    rw [ns.north.flow]
    change station.mark.x t ∈ tube 1
    rw [tube_mem, sub_eq_zero.mp (surface t)]
    exact ((g.geo.horizon .inner).range _ trivial).2.le.trans (by norm_num)
  obtain ⟨segW, arrive, _⟩ := seg.congr (tube_uniqueDiffOn zero_lt_one)
    (fun x _ => (r x).1) (eqn _).symm

  have l := lip W Set.univ convex_univ (fun x _ => r x) a b z (p.p a)
    ⟨f, fun _ _ => trivial⟩ ⟨segW.flows, fun _ _ => trivial⟩
  rw [Ray.dir_of_freq u, show Ray.dir (p.p a) = Ray.dir (station.mark.z a) from
    Ray.dir_dil (Real.exp_pos _) _] at l
  rw [← g.mark_ray]
  change dist (Ray.event b (Ray.flow W 0 a b z)) (Ray.event b (p.p b)) ≤ _
  rw [← ns.north.flow a b, arrive]
  exact (event_le b (Ray.dflow W a b z) (Ray.dflow W a b (p.p a))).trans
    ((le_add_of_nonneg_right (abs_nonneg _)).trans l)

open Ep (diffB)

/-- Use radial depth to sharpen the quiet charge bound near the station axis. -/
private lemma radial [Pantry] [Ladder] (rd : Ep.RadialDepth)
    {x : ℋ (X 4)} (hx : Ev (x ∈ (I).chamber)) (off : ¬ Ev ((recipe I).burst x)) :
    K.g.Dom (𝒟 ((recipe I).charge I) x)
      (H.val ^ (-0.03 : ℝ) +
        (H.val ^ (-0.55 : ℝ) + dist x (station.orbit.ray (x 0))) * diffB ^ (-0.1 : ℝ)) := by
  apply Brew.quiet_charge hx off (Ev.all (add_nonneg (Real.rpow_nonneg H.pos.le _) dist_nonneg))
  intro l q tape
  refine rd (l := l) (w := q) ⟨tape.ok, tape.mem, tape.place⟩ ?_
  apply Scale.Bd.of_dom
  simp only [Real.rpow_zero]
  exact (tape.valid.d_size tape.inside.time).2

local notation "gain" => (diffB ^ (-0.05 : ℝ))
local notation "floor₀" => (H.val ^ (-0.02 : ℝ))

/-- Form needed for Gronwall: bare big-O (no subpower loss); cost is current
phase error plus an allowance small even relative to floor plus launch distance. -/
private lemma charge [Pantry] [Stage] (rd : Ep.RadialDepth) {y : ℋ (Ray.Phase 3)}
    (hx : Ev (Ray.event b y ∈ (I).chamber)) (off : ¬ Ev ((recipe I).burst (Ray.event b y)))
    (unit : Ev (Ray.freq z = 1)) (short : ordinary.Dom (b - a) 1) :
    ordinary.Dom (𝒟 ((recipe I).charge I) (Ray.event b y))
      (gain * (floor₀ + dist z (Ray.dir (station.mark.z a))) + dist y (Ray.flow W 0 a b z)) := by
  have := Stage.ladder'
  have h := radial rd hx off
  change K.g.Dom _ (_ + (_ + dist _ (station.orbit.ray b)) * _) at h
  have d : K.g.Dom (dist (Ray.event b y) (station.orbit.ray b))
      (dist z (Ray.dir (station.mark.z a)) + dist y (Ray.flow W 0 a b z)) := by
    vdom [axis unit short, Ev.all (event_le b y (Ray.flow W 0 a b z))]
  simp only [dist_eq_norm] at h d ⊢
  dominance only [h, d]

private theorem finish [Day] [Pantry] (rd : Ep.RadialDepth) : TrappedShadow := by
  intro g a b z near tr short
  have := Stage.ladder'
  have unit := tr.mono fun h => h.1
  let y : ℋ Route := trail g a z
  have sub : Ev (Ep.work 4 ⊆ Ep.work 58) := Stage.rim.deltaPos.mono fun h _ hx =>
    ⟨hx.1, hx.2.trans (mul_le_mul_of_nonneg_right (by norm_num) h.le)⟩
  have here (t : ℋ ℝ) : Ev ((y t).pt ∈ Ep.work 58) :=
    (tr.and sub).mono fun ⟨h, s⟩ => s (h.2 t).mem

  -- Metric first-jet accuracy and all-time trap imply a cruise on every interval.
  have q : Quiet (recipe I) I a b y := by
    refine quiet (fun _ _ => ⟨Brew.sound_recipe, ?_⟩) short
    intro t _
    exact (Day.passage Brew.sound_recipe sub near (tr.mono fun h => h.2 t)).cruise.fly .right
  have start [Cur] : y a = (a, z) := by simp only [y, trail, Ray.flow_self]
  have flow_id [Cur] (t : ℝ) : flow (I).scene.g t (y a) = (t, Ray.flow W 0 a t z) := by
    rw [start]; rfl
  have trim : Trim (y a) := by
    simp only [start]
    exact .unit unit

  -- Stay in the station tube by the coarse quiet shadow.
  have stays : Ev (∀ t ∈ Set.uIcc a b, Ray.event t (Ray.flow W 0 a t z) ∈ tube 1) := by
    refine Ev.forall_iff.mpr fun t => Ev.imp_iff.mpr fun ht => ?_
    have near' := (q.sub .left ht).shadow trim
    simp only [flow_id] at near'
    have inside : Ev (Node.pt (t, Ray.flow W 0 a t z) ∈ Ep.work 60) := by
      refine Margin.star (here t) ?_
      vdom [near', node_sub (y t) (t, Ray.flow W 0 a t z)]
    exact inside.mono fun h => h.1

  have raw : Ev (Ray.Segment (station.G .inner) a b z (tube 1) ∧
      Ray.flow W 0 a b z = Ray.flow (station.G .inner) 0 a b z) := by
    evt [Stage.wide_flows (σ := .inner) unit a b, stays,
      Ep.StationBounds.good, Stage.good] with flows stays bound gd
    exact Stage.raw Stage.far2 bound gd.pos gd.geo.periodic ⟨flows, stays⟩
  refine ⟨raw.mono (fun h => h.1), ?_⟩

  -- Retain the launch scale in `Quiet.shadow_bound`.
  let d : ℋ ℝ := gain * (floor₀ + dist z (Ray.dir (station.mark.z a)))
  have bound := q.shadow_bound (δ := d) trim
    (by simp only [d, dist_eq_norm]; dominance only)
    (by
      intro t ht
      simp only [flow_id]
      simp only [y, trail, ← dist_eq_norm, dist_prod_same_left]
      exact charge rd (Margin.star.here (here t)) (q.off ht) unit (q.sub .left ht).short)
  simp only [flow_id] at bound
  evrw [raw.mono fun h => h.2] at bound
  have last : ordinary.Dom (Ray.flow g 0 a b z - Ray.flow (station.G .inner) 0 a b z) d :=
    bound.mono_left (Ev.all (le_max_right _ _))
  apply cv_zero_iff.mpr
  simp only [d, dist_eq_norm] at last ⊢
  dominance only [last]

end

-- end internal

public theorem trappedShadow : Usually TrappedShadow := /-impl-/ by
  refine ((Day.usually.and Brew.Pantry.usually).and Ep.radialDepth).mono ?_
  rintro _ ⟨⟨day, pantry⟩, rd⟩
  exact finish rd

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan
