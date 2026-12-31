module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LeadingFrame.Session
import OAI.Analysis.AsymptoticField.MovingDomain.CompositionBounds

/-!
# From session to performance

A chamber walk (possibly just a prefix) in a prepared session.
At each slot we choose a shot; keep the spin books; and
replay to certify the geometry, the cost, and solution identities
throughout the walk (within the island).
-/

@[expose] public noncomputable section

open OAI.Analysis.AsymptoticField GaugeSpace
open SeparatedParameters
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LeadingFrame

open Analysis.AsymptoticField Set HarmonicTransfer
open scoped FastCol Matrix Matrix.Norms.Elementwise

open ApertureScript NonlinearStack MovingDomain

variable [Scale] {I : Type} [Fintype I] [DecidableEq I]
variable {J n : ℕ} {w : World I}

/-!
## Choosing shots

Read an aimed shot at each site; note there need not be
any chart and k needn't be nonzero at dormant sites.
We assign a weak shot when there's no tag; no continuity
of shot type is required and this suffices for the pair tests.

Price, stability, and gain readiness are checked here.
-/

section

variable [Params]

namespace Session

variable (s : Session w J n)

/-! ### The shot at each site -/

section
variable (x : Rack I J) (q : Cue) (z : Venue I)

abbrev turn := (s.bo q).reed.turn (x (s.slot q)) z

open Classical in
/-- Shot data: strong on tag (except probe), weak otherwise.
Tag, if present, is unique under the session checks. -/
def shot : Shot where
  k := (s.bo q).k z
  v := s.turn x q z * (s.bo q).dv z
  beam := if h : ∃ t, t.cue = q ∧ s.ear z t ∧ q ≠ .probe then
      some (s.rig.chart h.choose z.1)
    else none

end

variable {s} {q : Cue} {z : Venue I}

lemma probe_beam (s : Session w J n) (x z) :
    (s.shot x .probe z).beam = none := dite_eq_right (by simp)

omit [Params] in
lemma no_σ {a : Shot} (e : a.beam = none) : a.σ = 0 := by rw [Shot.σ, e]

lemma beaming {x} (e : (s.shot x q z).beam ≠ none) :
    ∃ t, t.cue = q ∧ s.ear z t ∧ q ≠ .probe :=
  by_contradiction (fun h => e (dite_eq_right h))

lemma room {x} (e : (s.shot x q z).beam ≠ none) :
    (before q).flex := by
  obtain ⟨_, _, _, ne⟩ := beaming e
  exact flex_before ne

namespace OK

variable (h : s.OK)
include h

lemma loud (x) (u : s.Uses q) (ne : q ≠ .probe) (z) :
    (s.shot x q z).v = (s.bo q).dv z := by
  change s.turn _ _ _ * _ = _
  rw [turn, h.strong u ne, Pi.one_apply, one_mul]

lemma muted (x) (u : s.Uses q) (hz : z ∈ s.b.S) (off : ¬s.Active q z) :
    (s.shot x q z).v = 0 := mul_eq_zero_of_right _ (h.quiet u hz off)

section

variable (x : Rack I J) {t : Tag n} (hz : z ∈ s.b.S)
    (ear : s.ear z t) (ne : t.cue ≠ .probe)
include hz ear ne

lemma beam :
    (s.shot x t.cue z).beam = some (s.rig.chart t z.1) := by
  have e : ∃ i, i.cue = t.cue ∧ s.ear z i ∧ t.cue ≠ .probe := ⟨_, rfl, ear, ne⟩
  have eq := (h.here hz).unique e.choose_spec.2.1 ear e.choose_spec.1
  unfold shot
  simp only [dite_eq_left e, eq]

lemma amp :
    Stroke.amp (s.rig.chart t z.1) (s.shot x t.cue z).k (s.shot x t.cue z).g =
      s.signal t.cue z := by
  rw [Shot.g, (h.guise hz ear).amp (k := (s.shot x t.cue z).k) (h.pitch hz ear ne),
    h.loud x (h.use hz ear) ne, h.costumes.strength]
  rfl

lemma axis :
    Stroke.Axis (s.rig.chart t z.1) (s.shot x t.cue z).k (s.shot x t.cue z).g :=
  (h.guise hz ear).axis (h.pitch hz ear ne) h.costumes.factor _

lemma cross :
    (s.shot x t.cue z).k ⨯₃ (s.shot x t.cue z).g = s.signal t.cue z • (s.rig.chart t z.1).d :=
  (h.guise hz ear).cross (h.axis x hz ear ne) (h.amp x hz ear ne)

end

lemma strength (x) (u : s.Uses q) (ne : q ≠ .probe) (hz : z ∈ s.b.S) :
    (s.shot x q z).σ = s.signal q z := by
  by_cases e : (s.shot x q z).beam = none
  · have off : ¬s.Active q z := by
      intro on
      obtain ⟨_, rfl, ear⟩ := h.tag u hz on
      rw [h.beam x hz ear ne] at e
      contradiction
    rw [no_σ e, signal, RegistrationParameters.signal, h.quiet u hz off, mul_zero]
  · obtain ⟨_, rfl, ear, _⟩ := beaming e
    rw [Shot.σ, h.beam x hz ear ne]
    exact h.amp x hz ear ne

variable {x : Rack I J}

variable [FarApart]

lemma aimed (u : s.Uses q) (hz : z ∈ s.b.S) (turn : ‖s.turn x q z‖ = 1) :
    (s.shot x q z).Aimed s.m.b (s.m.c (before q)) s.m.e where
  strong beam := by
    obtain ⟨_, rfl, ear, ne⟩ := beaming (beam.trans_ne (by simp))
    rw [Option.some.inj (beam.symm.trans (h.beam x hz ear ne))]
    exact ⟨((h.guise hz ear).more (s.m.cap _).1).toTilt, h.axis x hz ear ne⟩
  weak weak := by
    by_cases on : s.Active q z
    swap
    · rw [h.muted _ u hz on, norm_zero, mul_zero]
      exact s.m.tiny.1
    obtain ⟨tag, rfl, ear⟩ := h.tag u hz on
    have e : tag.cue = .probe := by
      by_contra ne
      rw [h.beam x hz ear ne] at weak
      contradiction
    cases tag <;> cases e
    change ‖(s.bo .probe).k z‖ * ‖s.turn _ _ _ * _‖ ≤ _
    rw [norm_mul, turn, one_mul, h.probe hz ear]
    have cost := (h.guise hz ear).probe s.m.tilt.le (s.m.c_le _)
      (h.costumes.slope _ ((h.here hz).probe ear).index)
    have price := (h.here hz).price
    rw [h.source] at price
    exact (Bound.prod cost price).trans s.m.probe

/-- Stability between sites. Needn't have simultaneous activation. -/
lemma near (x) {z'} (u : s.Uses q) (m : s.Match z z') :
    (s.shot x q z).Near (s.shot x q z') (s.m.δ (before q)) := by
  have tiny := s.m.precision (before q)
  by_cases e : q = .probe
  · subst q
    left
    rw [no_σ (probe_beam ..), no_σ (probe_beam ..), norm_zero]
    exact ⟨tiny, tiny⟩
  have fee : ‖(s.shot x q z').σ - (s.shot x q z).σ‖ ≤ s.m.δ (before q) := by
    rw [h.strength x u e m.right, h.strength x u e m.left]
    exact (h.grip.pair m.left m.right m.cap m.wind _ u e).trans
      (by rw [h.source]; exact (s.m.fine _).1)
  by_cases on : s.Active q z
  · obtain ⟨t, rfl, ear⟩ := h.tag u m.left on
    have ear' := h.grip.expand m.left m.right m.cap ear (h.mask u m.left on)
    exact Or.inr ⟨fee, _, _, h.beam x m.left ear e, h.beam x m.right ear' e,
      (h.costumes.near m.left.1 m.cap t u).trans (s.m.slack _),
      (h.guise m.right ear').tilt.trans (h.guise m.left ear).tilt.symm⟩
  · have off : (s.shot x q z).σ = 0 := by
      rw [h.strength x u e m.left, signal, RegistrationParameters.signal, h.quiet u m.left on, mul_zero]
    left
    rw [off, norm_zero]
    exact ⟨tiny, by rwa [off, sub_zero] at fee⟩

end OK

/-! ### Pricing and calibration -/

variable [FarApart] {x : Rack I J}

/-- Calibration survives at the actual shot strengths.
In dry sessions, at clock use actual lengths from root. -/
lemma Playing.safe (h : s.Playing) (hz : z ∈ s.b.S)
    (g : s.route.Garb (before q) (s.entry x q z)) :
    ‖(s.shot x q z).σ‖ ≤ s.m.amp q ∧
      (s.shot x q z).Ready s.route.river (s.entry x q z) (afterCue q).flex := by
  by_cases e : (s.shot x q z).beam = none
  · rw [no_σ e, norm_zero]
    refine ⟨s.m.amp_nonneg _, fun f beam => ?_⟩
    rw [e] at beam; contradiction
  obtain ⟨tag, rfl, ear, ne⟩ := beaming e
  have b := h.beam x hz ear ne
  have u := h.use hz ear
  have strength := h.strength x u ne hz
  have length {t} (ht : t ∈ w.U) := PaidRoute.D_le g (h.guise hz ear).toTilt ht
  by_cases clk : tag.cue = .clock
  · cases tag <;> cases clk
    obtain ⟨zone, _, a, key, le⟩ := (h.here hz).clock ear
    have fee := (h.sound hz _ zone a key).turn ((congrArg abs strength).trans_le le)
    refine ⟨fee.loud, ?_⟩
    intro f beam
    rw [Option.some.inj (beam.symm.trans b)]
    intro t ht v hv
    refine ⟨fee.gain _ ht _ hv _ (length ht) ?_, False.elim⟩
    intro dry
    rw [Tag.cue, h.clock_entry dry x hz ht]
    rfl
  · obtain ⟨eq, fee⟩ : s.m.amp tag.cue = price 330.2 ∧ ‖s.signal tag.cue z‖ ≤ price 330.2 := by
      cases tag
      · exact ⟨rfl, ((h.here hz).clearance u).1⟩
      · exact ⟨rfl, ((h.here hz).clearance u).2⟩
      · exact (clk rfl).elim
      · exact (ne rfl).elim
    rw [← strength] at fee
    refine ⟨fee.trans_eq eq.symm, ?_⟩
    intro f beam
    rw [Option.some.inj (beam.symm.trans b)]
    intro t ht v hv
    have cost := PaidRoute.gain_soft h.route h.narrow (fee.trans s.m.quiet) ht hv (length ht)
    exact ⟨cost.1, fun _ => cost.2⟩

end Session

end

/-!
## Spin bookkeeping

Through the session the material spin is always horizontal
and static along the label trajectory. At tag settings we track it
more precisely:

* the first clearance can go through with a tiny transverse error;
* the second clearance can wipe out the residual exactly;
* at the clock there is no spin left beforehand, and
* at the probe, the spin is in the clock direction.

No clearance zone is required for the general spin recurrence;
the more precise tracking to clock and probe tags exploits that
earlier slots there are active exactly at plateau strength.
Session checks guarantee that on each active aperture there is a tag, so
this is enough for licensing the tangential solves.
-/

lemma Static.beta {D p v} (h : Static D p v) {t} (ht : t ∈ D) :
    DifferentialLayer.beta (p t) = crossHat v := by
  rw [hat_beta, h _ ht]

lemma Static.congr {D p v} (h : Static D p v) {p'} (e : EqOn p' p D) :
    Static D p' v :=
  fun _ ht => (congrArg ω (e ht)).trans (h _ ht)

/-- Change of material spin through a step. -/
def Turn (D : Set 𝓡) (p p' : Path) (a : Shot) : Prop :=
  ∀ t ∈ D, ω (p' t) = ω (p t) + a.k ⨯₃ a.g

lemma Turn.static {D p p' a v} (h : Turn D p p' a) (hs : Static D p v) :
    Static D p' (v + a.k ⨯₃ a.g) := by
  intro t ht; rw [h t ht, hs t ht]

/-! ### Alignment by stage -/

namespace Session

variable (s : Session w J n)

abbrev residual (z : Venue I) :=
  clinker z.1 (s.spin z) • PolarPhase.Polar.R z.1

variable [Params]

abbrev First := s.rig.First s.b s.bo s.spin
abbrev Both := s.rig.Both s.b s.bo s.spin

def Setting (z : Venue I) (p : Path) : Age → Prop
  | .one => Static w.U p (s.spin z)
  | .two => s.First z → Static w.U p (s.residual z)
  | .clock => ∀ i, s.ear z (.clock i) → Static w.U p 0
  | .probe => ∀ i a j, s.ear z (.probe i a j) →
      Static w.U p (s.signal .clock z • (s.rig.lane i z.1).d)
  | .done => True

structure Alignment (z : Venue I) (p : Path) (j : Age) : Prop where
  horizontal : ∃ v, Static w.U p v ∧ v 2 = 0
  setting : s.Setting z p j

namespace OK

variable {s} (h : s.OK) {z : Venue I} (hz : z ∈ s.b.S)
include h hz

lemma aligned (x) : s.Alignment z (s.path x s.ch.start z) (before s.first) := by
  obtain ⟨v, stat, flat, spin, bare⟩ := h.charged hz
  have stat' := stat.congr (h.initial x hz)
  refine ⟨⟨v, stat', flat⟩, ?_⟩
  rw [first]
  cases e : s.rinse
  · intro i ear
    rw [bare e ((h.here hz).shore ear)] at stat'
    exact stat'
  · rw [spin e] at stat'
    exact stat'

lemma decompose (r : s.rinse) :
    s.spin z + clapper z.1 (s.spin z) • (s.rig.chart .one z.1).d = s.residual z := by
  obtain ⟨_, _, flat, spin, _⟩ := h.charged hz
  exact h.costumes.carve r _ hz.1 _ (spin r ▸ flat)

omit h hz in
private lemma second :
    s.residual z = -clinker z.1 (s.spin z) • (s.rig.chart .two z.1).d := by
  rw [RegistrationParameters.chart, Carve.axis_two, neg_smul, smul_neg, neg_neg]

lemma hammer (r : s.rinse) (first : s.First z) :
    s.Active .one z ∧ s.ear z .one := by
  have u : s.Uses .one := r
  have on := (h.onAir u).mp first.active
  obtain ⟨t, e, ear⟩ := h.tag u hz on
  cases t <;> cases e
  exact ⟨on, ear⟩

lemma chisel (r : s.rinse) (both : s.Both z) :
    s.Active .two z ∧ s.ear z .two := by
  have u : s.Uses .two := r
  have on := (h.onAir u).mp both.active
  obtain ⟨t, e, ear⟩ := h.tag u hz on
  cases t <;> cases e
  exact ⟨on, ear⟩

lemma calls {i a j} (ear : s.ear z (.probe i a j)) :
    s.Active .clock z ∧ s.ear z (.clock i) :=
  have g := (h.here hz).probe ear
  ⟨(h.onAir (q := .clock) trivial).mp g.active, g.same⟩

variable {x : Rack I J} {p p' : Path} {q : Cue}

private lemma static_step {t : Tag n} {v} (ear : s.ear z t)
    (ne : t.cue ≠ .probe)
    (step : Turn w.U p p' (s.shot x t.cue z))
    (at_p : Static w.U p v) :
    Static w.U p' (v + s.signal t.cue z • (s.rig.chart t z.1).d) := by
  rw [← h.cross x hz ear ne]
  exact step.static at_p

lemma alignment_step (u : s.Uses q)
    (a : s.Alignment z p (before q))
    (step : Turn w.U p p' (s.shot x q z)) :
    s.Alignment z p' (afterCue q) where
  horizontal := by
    obtain ⟨_, at_p, flat⟩ := a.horizontal
    exact ⟨_, step.static at_p, by rw [Pi.add_apply, flat, zero_add]; exact cross_up ..⟩
  setting := by
    cases q
    · intro first
      obtain ⟨_, ear⟩ := h.hammer hz u first
      have st := static_step h hz ear (by simp) step a.setting
      rw [← h.decompose hz u, ← first.plateau]
      exact st
    · intro i ear
      have both := ((h.here hz).clock ear).2.1 u
      obtain ⟨_, heard⟩ := h.chisel hz u both
      have st := static_step h hz heard (by simp) step (a.setting both.first)
      rw [second, ← both.plateau, neg_smul] at st
      rw [Tag.cue, signal, neg_add_cancel] at st
      exact st
    · intro i b j ear
      obtain ⟨_, heard⟩ := h.calls hz ear
      have st := static_step h hz heard (by simp) step (a.setting i heard)
      rw [zero_add] at st
      exact st
    · exact trivial

/-! ### Tangential proxy on the active aperture -/

end OK

/-- Representative for spin on the tag, up to a multiple of d. -/
def proxy (z : Venue I) : Cue → AsymptoticVector3
  | .one => s.residual z
  | .two | .clock | .probe => 0

namespace OK

variable {s} (h : s.OK) {z : Venue I} (hz : z ∈ s.b.S)
include h hz

variable {q : Cue}

lemma proxy_matrix (u : s.Uses q) :
    (s.bo q).small z = crossHat (s.proxy z q) := by
  rw [(h.here hz).skew q u]
  cases q
  · rfl
  all_goals exact crossHat_zero.symm

lemma flat (u : s.Uses q) (late : q ≠ .one) :
    (s.bo q).small z = 0 := by
  rw [(h.here hz).skew q u]
  exact ite_eq_right late

lemma normal_spin (u : s.Uses q) (on : s.Active q z)
    {p} (a : s.Alignment z p (before q)) {t} (ht : t ∈ w.U) :
    (s.bo q).k z ⬝ᵥ s.proxy z q = (s.bo q).k z ⬝ᵥ ω (p t) := by
  obtain ⟨tag, rfl, ear⟩ := h.tag u hz on
  cases tag
  · have st : ω (p t) = s.spin z := a.setting t ht
    rw [st, Tag.cue, proxy, ← h.decompose hz u, dotProduct_add, dotProduct_smul]
    have e := (h.pitch hz ear (by simp)).d
    rw [Tag.cue] at e
    rw [e, smul_zero, add_zero]
  · have st : ω (p t) = s.residual z := a.setting ((h.here hz).two ear) t ht
    rw [st, second, dotProduct_smul, (h.pitch hz ear (by simp)).d, smul_zero, Tag.cue, proxy,
      dotProduct_zero]
  · have st : ω (p t) = 0 := a.setting _ ear t ht
    rw [st]; rfl
  · rename_i i b j
    have st : ω (p t) = s.signal .clock z • (s.rig.lane i z.1).d := a.setting _ _ _ ear t ht
    rw [st, Tag.cue, dotProduct_smul, (h.pitch_probe hz ear).d, smul_zero, proxy, dotProduct_zero]

lemma plane (u : s.Uses q) (on : s.Active q z)
    {p} (a : s.Alignment z p (before q)) {t} (ht : t ∈ w.U)
    {v v'} (hv : (s.bo q).k z ⬝ᵥ v = 0) (hv' : (s.bo q).k z ⬝ᵥ v' = 0) :
    v ⬝ᵥ ((s.bo q).small z *ᵥ v') = v ⬝ᵥ (DifferentialLayer.beta (p t) *ᵥ v') := by
  rw [h.proxy_matrix hz u, hat_beta]
  exact tangent_same (h.live u hz on) (h.normal_spin hz u on a ht) hv hv'

end OK
end Session

/-!
## Session replay

The main induction. Given a chamber walk, even partway through,
we know the session state at each visited node: we have rotated,
paid the frame fees, and passed all pair tests.

The pose paths here use absolute rates (even if the chamber
uses relative rates). We pay using the actual strokes, even at
dormant settings where their frequencies might be zero.
-/

variable [Params]

namespace Session

variable (s : Session w J n)

omit [Params] in
private lemma hasLineExtensionBound_ready {l : Pantry w} {V : DifferentialLayer.Vec w.Sym} {z}
    (ok : l.OK) (ready : DifferentialLayer.VPred l.Ready V)
    {t} (ht : (t,z) ∈ w.S) {v} (hv : v ∈ l.ledger.clock.width t) :
    MovingDomain.HasLineExtensionBound MovingDomain.solo (fun r => w.pathV z V (t + r*v)) := by
  have f := LineExtensionBound.pi_jetMax (fun i => (ready i).filed.loan)
  exact (f.time_fare (p := (t,z)) ok.epoch.ok (ok.dom.symm ▸ ht) hv).filed

omit [Params] in
lemma rate (x i z t) :
    (s.path x i z t).2 = s.ch.speed x i z t + s.T (t,z) * (s.path x i z t).1 := by
  let v := s.ch.speed x i z t
  let F := s.ch.path x i z t
  change s.correction.elim v _ = v + (s.correction.getD 0) (t,z) * F
  cases s.correction
  · exact (by simp : v = v + 0 * F)
  · rfl

/-! ### Following the walk -/

/-- The invariant at a node. -/
structure State (x : Rack I J) (j : Age) (i : NonlinearStack.Node J) : Prop extends s.OK where
  garb {z} : z ∈ s.b.S → s.route.Garb j (s.path x i z)
  alignment {z} : z ∈ s.b.S → s.Alignment z (s.path x i z) j
  fine {z z' t} : s.Match z z' → t ∈ w.U → s.Nearby z z' t →
    s.route.NearAt j (s.path x i z) (s.path x i z') t
  deep {z z' t} : z ∈ s.b.S → z' ∈ s.b.S → t ∈ w.U → s.route.High t →
    Tracks (s.root z t) (s.root z' t) → Tracks (s.path x i z t) (s.path x i z' t)

abbrev frame (x q) := s.ch.frame x (s.src q)

/-- At the gate to a slot. -/
structure Present (x : Rack I J) (q : Cue) : Prop extends s.State x (before q) (s.src q) where
  used : s.Uses q
  symm : ∀ p ∈ w.S, (s.T p).transpose = s.T p

/-- A completed step. -/
structure Action (x : Rack I J) (q : Cue) : Prop extends s.Present x q where
  plays : s.Playing
  walked : ∃ k, s.dst q ≤ k ∧ s.Walk x k

/-- All slot actions. -/
def Album (x) := ∀ q, s.Uses q → s.Action x q

variable {s} {x : Rack I J} {k : NonlinearStack.Node J} {q : Cue}

lemma state_present (h : s.State x (before q) (s.src q))
    (walk : s.Walk x k) (u : s.Uses q) (le : s.src q ≤ k) :
    s.Present x q where
  toState := h
  used := u
  symm := (walk.follows _ (h.order.lo u) le).symm

lemma State.tracks [FarApart] {j i} (h : s.State x j i)
    {z z' t} (m : s.Match z z') (ht : t ∈ w.U) (now : s.Now z z' t) :
    Tracks (s.path x i z t) (s.path x i z' t) := by
  rcases now with near | ⟨hi, tracks⟩
  · have d := (h.fine m ht near).inflate h.route ht (s.m.fine j).2
    have hp := h.garb m.left
    exact d.tracks s.m.tilt.le (h.route.one_le t ht)
      ((hp.seed h.route (s.m.cap j).2).shape t ht).toBill (hp.det t ht)
      (s.m.nonneg _) (s.m.precision _) s.m.worst
  · exact h.deep m.left m.right ht hi tracks

namespace Present

variable (p : s.Present x q) {z : Venue I}
include p

/-- Relative and absolute spins agree. -/
lemma spin {i t} (m : (t,z) ∈ w.S) :
    DifferentialLayer.beta (w.pathF z (s.ch.frame x i) t) =
      DifferentialLayer.beta (s.path x i z t) := by
  change _ = DifferentialLayer.beta ((s.path x i z t).1, (s.path x i z t).2)
  rw [rate, Chamber.beta_rel _ _ (p.symm _ m)]
  rfl

lemma tangent {t} (m : (t,z) ∈ w.S) (on : s.Active q z)
    {u v} (hu : (s.bo q).k z ⬝ᵥ u = 0) (hv : (s.bo q).k z ⬝ᵥ v = 0) :
    u ⬝ᵥ ((s.bo q).small z *ᵥ v) =
      u ⬝ᵥ (DifferentialLayer.beta (w.pathF z (s.frame x q) t) *ᵥ v) := by
  have hz := p.fits.mem m
  rw [frame, p.spin m]
  exact p.plane hz p.used on (p.alignment hz) m.1 hu hv

end Present

/-! ### Through an action -/

namespace Action

variable (a : s.Action x q) {z : Venue I}
include a

lemma fixed : s.ch.rest (s.src q) = s.frame x q := by
  obtain ⟨_, le, walk⟩ := a.walked
  exact walk.rest _ (a.order.lo a.used) le

variable (hz : z ∈ s.b.S)
include hz

lemma record : s.ch.Step s.b x (s.slot q) z := by
  obtain ⟨_, le, walk⟩ := a.walked
  exact walk.step _ (a.order.lo a.used) le _ (a.world hz)

local notation "tool" => s.stroke x q z
local notation "pace" => s.ch.speed x (s.src q) z
local notation "bullet" => s.shot x q z

lemma F : (tool).F = fun t => (s.entry x q z t).1 := (a.record hz).F

lemma k_eq : (tool).k = (bullet).k := (a.record hz).k

private lemma beta {t} : (tool).B pace t = DifferentialLayer.beta (w.pathF z (s.frame x q) t) := by
  rw [Stroke.B, (a.record hz).F]
  rfl

lemma proxy (on : s.Active q z) {t} (ht : t ∈ w.U)
    {u v} (hu : (tool).k ⬝ᵥ u = 0) (hv : (tool).k ⬝ᵥ v = 0) :
    u ⬝ᵥ ((s.bo q).small z *ᵥ v) = u ⬝ᵥ ((tool).B pace t *ᵥ v) := by
  rw [a.beta hz]
  rw [(a.record hz).k] at hu hv
  exact a.tangent (a.point hz ht) on hu hv

lemma tested : (tool).Tangent w.U w.start pace (fun _ => (bullet).g) (tool).n :=
  (a.record hz).tangent

private lemma speed_after {t} (ht : t ∈ w.U) :
    s.ch.speed x (s.dst q) z t = (tool).rate w.start pace t :=
  (a.record hz).rate ht

private lemma relative {t} (ht : t ∈ w.U) :
    w.pathF z (s.ch.frame x (s.dst q)) t =
      ((tool).child w.start t, (tool).rate w.start pace t) :=
  Prod.ext ((a.record hz).child ht) (a.speed_after hz ht)

lemma turn : Turn w.U (s.entry x q z) (s.exitPath x q z) bullet := by
  intro t ht
  have m := a.point hz ht
  exact spin_advance ht (a.tested hz)
    ((a.beta hz).trans ((a.spin (i := s.src q) m).trans (hat_beta _)))
    ((hat_beta _).symm.trans ((a.spin (i := s.dst q) m).symm.trans
      (congrArg DifferentialLayer.beta (a.relative hz ht))))
    (a.k_eq hz)

/-! ### Payment -/

private lemma pose {t} (ht : t ∈ w.U) :
    s.exitPath x q z t = ((tool).child w.start t,
      (tool).rate w.start (fun u => (s.entry x q z u).2) t) := by
  have f : (s.path x (s.dst q) z t).1 = (tool).child w.start t := (a.record hz).child ht
  refine Prod.ext f ?_
  simp only [exitPath, rate, a.speed_after hz ht, f]
  symm
  apply Chamber.rate_rel
  rw [a.F hz]

private lemma launch {t} (ht : t ∈ w.U) :
    (tool).n t = (tool).L t *ᵥ ((bullet).g - (s.bo q).small z *ᵥ (tool).l w.start t) := by
  have g := (a.record hz).good
  by_cases on : s.Active q z
  · have tang := a.tested hz
    exact (Stroke.tangent_iff (small := fun _ => (s.bo q).small z)
      g.ord a.route.start g.det tang.reg
      (fun _ ht _ _ => a.proxy hz on ht)).mp tang _ ht
  · obtain ⟨n, g₀⟩ := (a.record hz).dormant on
    have l : (tool).l w.start t = 0 :=
      intervalIntegral_eq_zero_of_uIcc (fun _ hu => n (g.ord.uIcc_subset a.route.start ht hu))
    rw [show (bullet).g = 0 from g₀, l, Matrix.mulVec_zero, sub_zero, Matrix.mulVec_zero]
    exact n ht

lemma paid [FarApart] [StepAPI] :
    s.route.Pass q (s.entry x q z) (s.exitPath x q z) bullet (tool).n := by
  obtain ⟨amp, ready⟩ := a.plays.safe hz (a.garb hz)
  have e : (bullet).stroke (s.entry x q z) (tool).n = tool := by
    rw [Shot.stroke, ← a.k_eq hz, ← a.F hz]
  refine PaidRoute.step a.route ?_ amp ready
  refine {
    toWear := a.garb hz
    toAimed := a.aimed a.used hz (a.record hz).rotation
    gap := s.m.gap amp
    en := s.m.tiny.1
    tiny := s.m.tiny.2
    room := room
    good := by rw [e]; exact (a.record hz).good
    equation := ?_
    filed := ?_
    step := fun _ ht => by rw [e]; exact a.pose hz ht }
  · have price := a.price a.used
    rw [e]
    exact ⟨_, (price.small hz).trans a.small, fun _ _ => price.block hz, fun _ => a.launch hz⟩
  · obtain ⟨_, le, walk⟩ := a.walked
    exact fun _ ht _ hv =>
      hasLineExtensionBound_ready a.heading.pantry (walk.nReady _ (a.order.lo a.used) le)
        (a.point hz ht) (a.widths ▸ hv)

end Action

/-! ### Induction through all the slots -/

variable [FarApart] [StepAPI]

lemma OK.init (h : s.OK) (x) : s.State x (before s.first) s.ch.start where
  toOK := h
  garb hz := (h.welcome hz).begin h.route (h.initial x hz) _ (opening_flex _)
  alignment hz := h.aligned hz _
  fine m ht near := by
    rw [PaidRoute.NearAt, h.initial x m.left ht, h.initial x m.right ht]
    exact near.inflate h.route ht (s.m.fine _).1
  deep l r ht _ := by rw [h.initial x l ht, h.initial x r ht]; exact id

namespace Action

variable (a : s.Action x q)
include a

omit a in
lemma faint (probe : s.Action x .probe) {z} (hz : z ∈ s.b.S) {t} (ht : t ∈ w.U) :
    ‖DifferentialLayer.beta (s.entry x .probe z t) -
      DifferentialLayer.beta (s.exitPath x .probe z t)‖ ≤ s.m.e := by
  rw [norm_sub_rev, hat_beta, hat_beta, ← crossHat_sub, probe.turn hz t ht, add_sub_cancel_left,
    norm_crossHat]
  refine (norm_crossProduct_le ..).trans ?_
  rw [Shot.g, norm_smul, norm_asymptoticUnitVec, mul_one]
  exact (probe.paid hz).cast.weak (probe_beam ..)

lemma pair {z z' t} (m : s.Match z z') (ht : t ∈ w.U) (near : s.Nearby z z' t) :
    s.route.NearAt (afterCue q) (s.exitPath x q z) (s.exitPath x q z') t ∧
    s.route.Drift (s.entry x q z t) (s.exitPath x q z t)
      (s.entry x q z' t) (s.exitPath x q z' t) :=
  (a.paid m.left).pair a.route (a.paid m.right) (a.near x a.used m)
    (fun u hu low => a.fine m hu (m.low u hu low)) ht (a.fine m ht near)

lemma advance : s.State x (afterCue q) (s.dst q) where
  toOK := a.toOK
  garb hz := (a.paid hz).next
  alignment hz := a.alignment_step hz a.used (a.alignment hz) (a.turn hz)
  fine m ht near := (a.pair m ht near).1
  deep l r ht hi tracks :=
    have det := (a.garb l).det _ ht
    have d := ((a.paid l).high ht hi).symm det ((a.paid l).next.det _ ht)
    (d.trans det (a.deep l r ht hi tracks)).trans ((a.garb r).det _ ht) ((a.paid r).high ht hi)

end Action

namespace Playing

variable (h : s.Playing) (walk : s.Walk x k)
include h walk

omit [FarApart] [StepAPI] in
private lemma play (u : s.Uses q) (le : s.dst q ≤ k)
    (st : s.State x (before q) (s.src q)) :
    s.Action x q where
  toPresent := state_present st walk u (Fin.castSucc_lt_succ.le.trans le)
  plays := h
  walked := ⟨_, le, walk⟩

theorem present (u : s.Uses q) (le : s.src q ≤ k) :
    s.Present x q := by
  refine state_present ?_ walk u le
  refine h.order.through (fun j i => i ≤ k → s.State x j i)
    (fun _ => h.init x) ?_ q u le
  intro p use ih through
  exact (play h walk use through (ih (Fin.castSucc_lt_succ.le.trans through))).advance

theorem act (u : s.Uses q) (le : s.dst q ≤ k) :
    s.Action x q :=
  play h walk u le (h.present walk u (Fin.castSucc_lt_succ.le.trans le)).toState

end Playing

theorem Playing.replay (h : s.Playing) (walk : s.Walk x s.last) :
    s.Album x :=
  fun _ u => h.act walk u (h.order.hi u)

namespace Album

variable (a : s.Album x)
include a

omit [FarApart] [StepAPI] in section

lemma first (u : s.rinse) : s.Action x .one := a _ u

lemma second (u : s.rinse) : s.Action x .two := a _ u

lemma clock : s.Action x .clock := a _ trivial

lemma probe : s.Action x .probe := a _ trivial

end

lemma finish : s.State x .done s.last := a.probe.advance

lemma visit (lo : s.ch.start ≤ k) (hi : k ≤ s.last) :
    ∃ j, s.State x j k := by
  rcases hi.eq_or_lt with rfl | hi
  · exact ⟨_, a.finish⟩
  let i : Slot J := ⟨k.val, lt_of_lt_of_le hi (Fin.le_last s.last)⟩
  obtain ⟨q, u, e⟩ := a.clock.order.covers (i := i) lo hi
  have s₀ := (a q u).toState
  rw [src, e] at s₀
  exact ⟨_, s₀⟩

end Album

end Session

end OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LeadingFrame
