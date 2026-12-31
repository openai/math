module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan.FourthRaysPrelude
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRaysAtmosphere
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Climate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthRaysInstalledGeometry
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeWorkshopAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeCalibrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Install
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthExteriorMarkers
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LinValid
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.ThirdLensTurn
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcChord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Fixed
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorPullAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthTick
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Ixt

/-!
# Where tape encounters can occur

Internal installation package.
* chart bounds, horizon crossings, short-generator secants
* burst location near the fan guide, away from either exterior chamber

Throughout: x world point, q tape point, l lens.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open scoped Accelerate FastAdditive

namespace Scan.Brew
open scoped Epoch EvRW

open Ep Cyl Ribbon
open Kit (Lens)
open Region (exterior)
open Region renaming interior → insideR

epoch_bundle Pantry where
  stage := Stage.usually
  workshop' := workshop
  cal := calibration
  force' := realForce
  installed := Fill.installed
  climate := Fill.climate
  markers := markersX

attribute [scoped instance] Pantry.stage

variable [Epoch]

def guide [Cur] (R : Region) (l : Lens) (u : ℝ) :=
  R.roster.place R.tapes l (ixt u 0 0)

def Hot (s : Span) (q : X 4) :=
  ‖xx q‖ ≤ s.ℓ ^ (0.995 : ℝ) ∧ |q 3| ≤ s.B ^ (-0.1 : ℝ)

variable {R : Region} {x y q : ℋ (X 4)} {l : ℋ Lens}

section
open scoped Dominance
variable [Pantry]

lemma get (h : Ev (x ∈ R.seen)) : ∃ l q, TapeAt R x l q :=
  TapeAt.get h (Pantry.installed R) Pantry.force'

lemma clearance : Ev (∀ z ∈ exterior.seen, 0.19 ≤ rad z) := by
  rw [Ev.forall_iff]
  intro z; rw [Ev.imp_iff]
  intro hz
  obtain ⟨_, _, a⟩ := get hz
  exact (a.clearance Pantry.cal)

omit [Epoch] [Pantry] in
lemma cross_drift (hx : Ev (x ∈ tube 1)) (p : Ev (0.1 ≤ rad x)) :
    ordinary.Drift ⊤ (cross .outer) x (fun _ => 1) 1 := by
  exact Fixed.cross_drift (l := 0.1) (r := 1) _ (by norm_num) (p.and hx)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.TapeAt.master (a : TapeAt R x l q) (tube : Ev (x ∈ tube 1)) :
    ordinary.Drift ⊤ R.master x (fun _ => 1) 1 := by
  cases R
  · exact .id
  · exact .id
  · exact cross_drift tube ((a.clearance Pantry.cal).mono fun h => le_trans (by norm_num) h)

/-! Near the station exterior horizon. By `rad_line`, we're in the part
of the rail covered by the outer line: thus `Crosses`, and an ordinary
argument gives depth comparable to one.

Two sufficiently close crossings therefore come from the same lens, by
segregation. So the generator-secant estimate can be transferred as is. -/

section
open scoped Price VDom
variable (a : TapeAt exterior x l q) (cx : Crossing exterior x)
include a cx

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.TapeAt.slot : Ev (∃ t ∈ l.lineTimes .outer, stamp l .outer t = q 3) := by
  have h : Ev (gap (station.H .outer) x ≤ 0.01) :=
    cx.2.eventually (ge_mem_nhds (by norm_num))
  unfold gap at h
  obtain ⟨_, _, s⟩ := Pantry.cal.schedule
  evt [h, Stage.good, s, a.ok, a.footprint.range, a.rad_line] with h g s ok rg line
  apply (s _ ok).cover _ rg
  change 0.5 ≤ rad ((exterior.path l).line (q 3))
  price only [h, line, ((g.geo.horizon .outer).range x trivial).2]

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.TapeAt.crosses : Crosses l (exterior.path l) (exterior.tapes l) q := by
  refine ⟨a.inside, a.slot cx, ?_⟩
  exact cx.2.congr' (a.trace.mono fun h => congrArg _ h.symm)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.TapeAt.depth : Ev (1 ≤ (exterior.test l).s.d (q 3)) ∧
    ordinary.Dom ((exterior.test l).s.d (q 3)) 1 := by
  have tag := Pantry.workshop'.per a.ok
  obtain ⟨C, c, s⟩ := Pantry.cal.schedule
  have p : Ev (0 ≤ q 3) := by
    evt [s, a.ok, a.slot cx, tag.terminal] with s ok tick j
    obtain ⟨t, h, e⟩ := tick
    have m := (s _ ok).increasing .outer l.entry t ⟨le_rfl, h.1.trans h.2⟩ h h.1
    price only [c, h.1, j.2, e, m.1, (s _ ok).entry]
  refine ⟨?_, ?_⟩
  · evt [a.valid.κ_pos, p] with h p
    exact Real.one_le_exp (mul_nonneg h.le p)
  have t : ordinary.Dom (q 3) 1 := by
    have h : Ev (q 3 ≤ (xAlbum l).hi) := a.footprint.range.mono fun h => h.2
    dominance only [p, h, tag.bounded]
  have b : ordinary.Dom ((exterior.test l).s.κ * q 3) 1 := by
    dominance only [t, a.valid.good.κ_bound]
  obtain ⟨_, z⟩ := b.exists_cv
  exact Cv.dom z.rexp

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.TapeAt.same {l' : ℋ Lens} {q' : ℋ (X 4)} (b : TapeAt exterior y l' q')
    (hx : Ev (x ∈ tube 1)) (hy : Ev (y ∈ tube 1)) (h : ¬ K.Lo 0 (y - x)) : Ev (l = l') := by
  have d : Ev (‖y - x‖ ≤ 0.01) := by dominance only [h, show (0 : ℝ) < 0.01 by norm_num]
  have m : ordinary.Dom (exterior.master y - exterior.master x) ‖y - x‖ := by
    refine Gauge.Dom.self_norm.one_segment fun z hz => ?_
    have hz' : Ev (z ∈ tube 1) := by
      evt [hx, hy, hz]
      exact (tube_convex _).segment_subset hx hy hz
    refine (cross_drift hz' ?_).lower le_top
    evt [hz, d, a.clearance Pantry.cal] with hz d r
    price +defeq only [norm_sub_le_of_mem_segment hz, d, r, Fixed.rad_lip z x]
  apply (Pantry.workshop'.xSegregated.fan a.ok b.ok a.footprint b.footprint ?_ ?_).1
  · unfold Frost
    rw [not_not]
    change K.g.Dom (1 : ℋ ℝ) ((exterior.test l).s.d (q 3))
    dominance only [a.depth cx |>.1]
  · unfold Fleck
    evrw [a.place, b.place]
    vdom [m, h]

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.TapeAt.pair {l' : ℋ Lens} {q' : ℋ (X 4)} (b : TapeAt exterior y l' q')
    (hx : Ev (x ∈ tube 1)) (hy : Ev (y ∈ tube 1)) (cy : Crossing exterior y)
    (h : ¬ K.Lo 0 (y - x)) (sec : GeneratorSecant x y) :
    ordinary.Dom (y - x) (max ‖xx q‖ ‖xx q'‖) := by
  have e := a.same cx b hx hy h
  have b' : TapeAt exterior y l q' := by
    refine ⟨?_, a.tape⟩
    evrw [e]; exact b.sight
  evrw [← a.trace, ← b'.trace]
  apply a.tape.sky.pair (a.crosses cx) (b'.crosses cy)
  change GeneratorSecant (traceEmb l (exterior.tapes l) exterior.rulingSide q)
    (traceEmb l (exterior.tapes l) exterior.rulingSide q')
  constructor
  · evrw [a.trace, b'.trace]; exact sec.1
  · let r : ℋ (X 4 → X 4 → X 4) := fun v w => (w 0 - v 0)⁻¹ • (w - v) - exteriorGen v
    change Cv (r _ _) 0
    exact sec.2.congr' ((a.trace.and b'.trace).mono fun ⟨ex, ey⟩ => congrArg₂ r ex.symm ey.symm)
end

omit [Pantry] in
lemma chamber_tube (R : Region) : Ev (R.chamber ⊆ tube 1) := by
  cases R
  · exact Ev.all fun h => h.1
  · exact Ev.all fun h => h.1
  · exact Ev.all fun h => h

lemma chamber_zone (R : Region) : Ev (R.chamber ⊆ R.scene.zone) := by
  cases R
  · evt [Stage.rim.deltaPos] with p
    rintro z ⟨ht, hr⟩
    exact ⟨ht, hr.trans (by linarith)⟩
  · obtain ⟨_, _, m⟩ := Pantry.markers.point
    evt [m]
    rintro x ⟨t, r⟩
    rw [m.start_annulus, le_div_iff₀ m.delta_pos] at r
    exact ⟨t, r⟩
  · exact Ev.all fun h => h

/-! In a burst. Use waist calibration for location (thus necessarily
interior) and alignment. For the sharper location `guided` we need
the small size of the hot zone in longitudinal and transverse
coordinates: compare by MVT to the guide across the waist. -/

section
variable (a : TapeAt R x l q) (hot : Ev (Hot (R.test l).s q))
include a hot

omit [Pantry] in
lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.TapeAt.tiny : Ev (|q 3| ≤ shutter ^ 20) := by
  unfold Hot at hot
  rw [Ev.and_iff] at hot
  simp only [← @Region.test_r _ R l]
  dominance +defeq only [hot.2, a.valid.sep]

omit [Pantry] in
lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.TapeAt.tracks : TraceAt l (R.tapes l) q .inner l.t True :=
  (a.tape.calibration.waist a.on (a.tiny hot) a.tape.sharp).2

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.TapeAt.close : K.g.Dom (R.master x - l.pt) shutter := by
  have h : K.g.Dom
      ((R.tapes l).emb q + (album l).offset - Ray.event l.t (l.line .inner l.t)) shutter :=
    ((a.tracks hot).track trivial).1
  evrw [← a.place, ← (Stage.start_lens a.ok).mono (fun h => h.1)]
  simp only [Album.place, roster_offset]
  exact h

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.TapeAt.inner [Ladder] (hx : Ev (x ∈ R.chamber)) : R = .interior := by
  have n : ¬ K.Lo 0 (R.master x - l.pt) := by
    have h := a.close hot
    dominance only [h]
  have p := Stage.knot_clear (k := .bend l) a.ok n
  cases R
  · rfl
  · have f := chamber_zone .annulus
    have d : Ev False := by
      evt [hx, f, p, Stage.rim.deltaPos] with hx f p pos
      have le := ((f hx).2).trans p.1.2
      linarith
    exact d.exists.elim fun _ h => h.elim
  · have d : Ev False := by
      evt [hx, p, a.projects] with hx p proj
      have u : rad (cross .outer x) ≤ 0.3 := p.2
      rw [rad_cross proj] at u
      change rad x ≤ 1 at hx
      linarith
    exact d.exists.elim fun _ h => h.elim

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.TapeAt.aligned :
    let v : ℋ (X 4) := pd 3 (R.tapes l).emb q
    ordinary.Dom (1 : ℋ ℝ) (v 0) ∧ K.g.Dom (v - v 0 • l.bend.vel) shutter := by
  have tr := a.tracks hot
  have h : Ev (pd 3 (traceEmb l (R.tapes l) .inner) q = pd 3 (R.tapes l).emb q) := by
    evt []
    change pd 3 (fun v => (R.tapes l).emb v + (album l).offset) q = _
    simp [pd]
  refine ⟨?_, ?_⟩
  · evrw [← h]; exact tr.speed.2.2
  · evrw [← h, ← (Stage.start_lens a.ok).mono (fun h => h.2)]
    exact (tr.track trivial).2
end

lemma waist {u : ℋ ℝ} (ok : Ev l.Ok) (hu : Ev (|u| ≤ 8 * shutter)) :
    On (insideR.path l) (ixt u 0 0) := by
  have t := (Pantry.workshop'.per ok).terminal
  have w := (Pantry.force' .interior _ ok).valid.width_pos
  simp only [On, Span.Box, Set.mem_ofPred_eq, Span.Cross, ixt_zero, ixt_last, xx_ixt, norm_zero]
  evt [hu, t, w]
  refine ⟨⟨hu, w.le⟩, ?_, t.2.le⟩
  change -(Real.log K.val) ^ 2 ≤ 0
  exact neg_nonpos.mpr (sq_nonneg _)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.TapeAt.guided (a : TapeAt insideR x l q)
    (hot : Ev (Hot (insideR.test l).s q)) :
    ∃ u : ℋ ℝ, Ev (|u| ≤ 8 * shutter) ∧
      K.g.Dom (x - guide insideR l u) (diffB ^ (-0.08 : ℝ)) := by
  let z : ℋ (X 4) := ixt (q 0) 0 0
  refine ⟨q 0, a.inside.label, ?_⟩
  have w := waist a.ok a.inside.label
  have e : Ev (insideR.roster.place insideR.tapes l q = x) := a.place
  evrw [← e]
  simp only [guide, Album.place, add_sub_add_right_eq_sub]
  change (insideR.test l).K.g.Dom
    ((insideR.tapes l).emb q - (insideR.tapes l).emb z) ((insideR.test l).s.B ^ (-0.08 : ℝ))
  refine Gauge.Dom.one_segment (.pi fun i => ?_) fun y hy => ?slope
  case slope =>
    refine (a.tape.product.drawn.slope ?_).of_ordinary
    change Ev (_)
    evt [a.on, w, hy] with o w hy
    exact (Span.box_convex _ _).segment_subset w o hy
  change Gauge.Dom _ (q i - z i) _
  unfold Hot at hot
  rw [Ev.and_iff] at hot
  cases i using tx_cases <;>
    simp only [Pi.zero_apply, z, ixt_zero, ixt_tx, ixt_last, sub_zero, sub_self]
  · exact .zero
  · rename_i i
    change Gauge.Dom _ ((xx q) i) _
    dominance +defeq only [hot.1, a.valid.sep, Ev.all (norm_le_pi_norm (xx q) i)]
  · dominance +defeq only [hot.2, a.valid.sep]

lemma guide_tangent {u : ℋ ℝ} (ok : Ev l.Ok) (hu : Ev (|u| ≤ 8 * shutter)) :
    Ev (DifferentiableAt ℝ (guide insideR l) u) ∧
      ordinary.Dom (deriv (guide insideR l) u) 1 ∧ InFan l (deriv (guide insideR l) u) := by
  have w := waist ok hu
  have f := Pantry.force' insideR l ok
  have d : ordinary.Drift 1 (insideR.tapes l).emb (ixt u 0 0) (fun _ => 1) 1 :=
    f.product.drawn.slope w
  have h : Ev (HasDerivAt (guide insideR l) (pd 0 (insideR.tapes l).emb (ixt u 0 0)) u) := by
    evt [d.uc.diff le_rfl] with dh
    exact (dh.hasFDerivAt.comp_hasDerivAt u (hasDerivAt_ixt_u u 0 0)).add_const _
  refine ⟨h.mono fun h => h.differentiableAt, ?_⟩
  unfold InFan
  evrw [h.mono fun h => h.deriv]
  exact ⟨by simpa using (d.pd 0 (l := 0) (by simp)).val, (f.calibration.waist w
    (by evt []; rw [ixt_last, abs_zero]; positivity) f.sharp).1⟩

end

/-! ## Assembly of the carrier and indicators

The covector k for the correction is only needed where the carrier
has nonzero germ. We will need it smooth there, so we select
the local phase covector from the same tape and rely on the taper
to be in its interior whenever using it.
-/

open Filter Topology ER
open scoped Classical
open Region (frameMap decode graft render combined projected_off off_value)
section
variable [Cur] (R : Region) (l : Lens)

def normal (x : X 4) : X 4 :=
  ((R.roster l).s.d (decode R l x 3)) ^ 10 • jac (decode R l) x 0

def width (q : X 4) : ℝ :=
  (R.roster l).s.ℓ + ‖xx q‖

def select {E : Type} (v : E) (f : Lens → E) (x : X 4) : E :=
  if h : ∃ j q, TapeSight R x j q then f h.choose else v

/-- Carrier contribution in tape frame. -/
def carrier (q : X 4) :=
  (R.fields l).h (q, q 0 / (R.roster l).s.lam)

def recipe : Atmosphere where
  h := graft R (carrier R)
  k x := select R 0 (fun j => normal R j x) x
  width x := select R 1 (fun j => width R j (decode R j x)) x
  burst x := select R False (fun j => Hot (R.roster j).s (decode R j x)) x
  guide := guide R

variable {R l}

lemma read_select {E : Type} {x q : X 4}
    (s : TapeSight R x l q) (v : E) (f : Lens → E) : select R v f x = f l := by
  unfold select
  have he : ∃ j q, TapeSight R x j q := ⟨_, _, s⟩
  rw [dite_eq_left he]
  exact congrArg f (he.choose_spec.choose_spec.unique s)

lemma off_select {E : Type} {x : X 4} (off : x ∉ R.seen) (v : E) (f : Lens → E) :
    select R v f x = v :=
  dite_eq_right (fun ⟨_, _, s⟩ => off s.seen)

variable (R)

lemma render_both (l : Lens) (x : X 4) :
    render R l (combined R l) x = render R l (R.fields l).p x + render R l (carrier R l) x := by
  rw [render, combined, add_zero]
  rw [render, render, ← smul_add, ← Mat.add_pull]
  rfl

end

section

variable (a : TapeAt R x l q)
include a

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.TapeAt.carrier_read : Ev ((recipe R).h =ᶠ[𝓝 x] render R l (carrier R l)) := by
  exact a.sight.mono fun s => s.read_graft _

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.TapeAt.edge_read :
    Ev (tensor R.playback - (recipe R).h =ᶠ[𝓝 x] render R l (R.fields l).p) := by
  evt [a.carrier_read, a.playback] with g h
  filter_upwards [g, h] with y u v
  rw [Pi.sub_apply]
  rw [u, v, render_both, add_sub_cancel_right]

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.TapeAt.k_value : Ev ((recipe R).k x = normal R l x) := by
  exact a.sight.mono fun h => read_select h 0 (fun j => normal R j x)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.TapeAt.k_read (on : ¬ Ev ((recipe R).h =ᶠ[𝓝 x] 0)) :
    Ev ((recipe R).k =ᶠ[𝓝 x] normal R l) := by
  rw [← Ev.not_iff] at on
  evt [on, a.sight] with on h
  filter_upwards [h.local_sight (p := carrier R) on] with y hy
  exact read_select hy 0 (fun j => normal R j y)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.TapeAt.width_value : Ev ((recipe R).width x = (R.test l).s.ℓ + ‖xx q‖) := by
  evt [a.sight, a.address] with h d
  refine (read_select h 1 (fun j => width R j (decode R j x))).trans ?_
  rw [width, d]
  simp only [@roster_s _ R l]

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.TapeAt.burst_iff : Ev ((recipe R).burst x) ↔ Ev (Hot (R.test l).s q) := by
  have h : Ev ((recipe R).burst x = Hot (R.test l).s q) := by
    evt [a.sight, a.address] with h d
    refine (read_select h False (fun j => Hot (R.roster j).s (decode R j x))).trans ?_
    simp only [d, @roster_s _ R l]
  evrw [h]
  rfl

end

variable [Pantry]

lemma off (hx : Ev (x ∈ tube 1)) (off : Ev (x ∉ R.seen)) :
    Ev ((recipe R).h =ᶠ[𝓝 x] 0) ∧ Ev (tensor R.playback =ᶠ[𝓝 x] 0) ∧
    Ev ((recipe R).k x = 0) ∧ Ev ((recipe R).width x = 1) ∧ Ev (¬ (recipe R).burst x) := by
  simp only [← Ev.and_iff]
  evt [hx, off, (Pantry.installed R).sound, clearance] with t o s c
  suffices h : ∀ p, graft R p =ᶠ[𝓝 x] 0 by
    refine ⟨h _, h (combined R), ?_⟩
    simp [recipe, off_select o]
  intro p
  by_cases hp : R.projects x
  · exact projected_off _ s hp o p
  cases R
  · exact (hp trivial).elim
  · exact (hp trivial).elim
  change rad x ≤ 1 at t
  have b : rad x < 0.19 := by
    by_contra! b
    exact hp ⟨by linarith, by linarith⟩
  filter_upwards [continuous_rad.continuousAt.eventually (gt_mem_nhds b)] with y h
  exact off_value _ s (fun z => h.not_ge (c y z)) p

private def channels [Cur] (R : Region) (x : X 4) :=
  ((recipe R).h x, (recipe R).k x)

omit [Pantry] in
private lemma echo_channels [Cur] {x q : X 4} {l k : Lens} (j : ℤ) :
    let R := Region.exterior
    TapeSight R x l q → k.Ok → k.track = l.track → k.t = l.t + mark j →
    (R.roster k).hi = (R.roster l).hi → R.tapes k = R.tapes l ∧ R.fields k = R.fields l →
    channels R (echo .outer (mark j) x) = channels R x := by
  intro R vx ok track t hi eq
  obtain ⟨tp, fd⟩ := eq
  let φ := echo .outer (mark j)
  have span u : (R.roster u).s = ribbonSpan (lensPrice u.track) := rfl
  have ss : (R.roster k).s = (R.roster l).s := by rw [span, span, track]
  have oo : (R.roster k).offset = (R.roster l).offset + X.cons (mark j) 0 := by
    rw [Case.offset, Case.offset, offset_time, offset_time, t]
    simp [← X.cons_add]
  have mx (y : X 4) : R.master (φ y) = R.master y + X.cons (mark j) 0 := cross_echo .outer _ _
  have vk : TapeSight R (φ x) k q := by
    refine ⟨?_, ok, ?_, ?_, vx.sound⟩
    · change 0 < rad (φ x) ∧ rad (φ x) < 1.5
      simpa only [φ, rad_echo] using! vx.projects
    · rw [mx, ← vx.place, Album.place, tp, oo, ← add_assoc]; rfl
    · rw [Case.box, ss, hi]; exact vx.mem
  have d (y : X 4) : decode R k (φ y) = decode R l y := by
    rw [decode, tp, mx, oo, add_sub_add_right_eq_sub]
    rfl
  have jm : jac R.master (φ x) = jac R.master x := cross_jac_echo .outer _ _
  have jd : jac (decode R k) (φ x) = jac (decode R l) x := by
    funext i j'
    rw [jac, jac, ← show _ = decode R l from funext d]
    simp only [φ, echo, fderiv_comp_add_right]
  apply Prod.ext
  · change graft R (carrier R) (φ x) = graft R (carrier R) x
    rw [(vk.read_graft _).eq_of_nhds, (vx.read_graft _).eq_of_nhds]
    simp only [render, frameMap, carrier, Case.tape, Case.openTape, d, jm, ss, tp, fd, hi]
  · change select R 0 (fun u => normal R u (φ x)) (φ x) = select R 0 (fun u => normal R u x) x
    rw [read_select vk, read_select vx]
    simp only [normal, ss, d, jd]

lemma reflect :
    Ev (Periodic Region.exterior.sun Δ ∧ Periodic (recipe .exterior).h Δ ∧
      Periodic (recipe .exterior).k Δ) := by
  let R := Region.exterior
  evt [Stage.atlas, (Pantry.installed R).echo, (Pantry.installed R).sound, Pantry.workshop'.echo,
    (Pantry.climate.temper R).actual.periodic] with a ep s c p
  refine ⟨fun x => congrArg unpack (p.time x), ?_⟩
  have tr (x : X 4) (m : x ∈ R.seen) (j : ℤ) :
      channels R (echo .outer (mark j) x) = channels R x := by
    obtain ⟨l, q, vx⟩ := TapeSight.get m s
    have ok := vx.ok
    have lk := a.lens_echo ok j
    exact echo_channels j vx lk.ok rfl (congrFun lk.pt 0) (c _ ok j).2.2.2 (ep _ ok j)
  have h0 (x : X 4) (m : x ∉ R.seen) : channels R x = 0 :=
    Prod.ext (off_value _ s m _) (off_select m 0 (fun u => normal R u x))
  have per : Periodic (channels R) Δ := by
    intro x
    by_cases m : x ∈ R.seen
    · simpa [mark, echo] using tr x m (-1)
    by_cases n : x + X.cons Δ 0 ∈ R.seen
    · symm
      simpa [mark, echo, add_assoc, ← X.cons_add] using tr _ n 1
    rw [h0 x m, h0 _ n]
  exact ⟨fun _ => congrArg Prod.fst (per _), fun _ => congrArg Prod.snd (per _)⟩

end Scan.Brew

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
