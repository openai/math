module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.Course.AxisReplay
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.Bearing.Bearing
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneSmooth
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.ThirdWedgeUncutAlbumAPI
import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcJetError

/-!
# Tape sites

We make sites for EOpt, including the genuinely through-ribbon ones:
the office protocol at sites with `Clearance`.

* Active site: axis curves come from exact tape replay at given label
  and exact outer time (`AxisReplay`), with extra gloss for genuine
  smoothness. Motion, normalization, estimates.
* Passing through the tape: the tests of `Pass`. Use the venue point
  clearance to send *any* tape encounter into the correct ticket.
  Use the transition estimates (`Transitions`) to get quantitative
  control of this reading.
* Final implementation: sites, axis and venue(s) in all three cases
  of `Office` (regular, narrow, sector). In particular we get to
  use the clearance at the actual axis points as needed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Dominance EvRW Price VDom

open Set Function Filter
open Ep Wedge Cyl Kit Ribbon
open scoped Topology Accelerate

variable [Epoch] {R : Region} {j : Task}

namespace Course

/-! ## Active sites -/

namespace Ticket
variable [Cur] (b : Ticket R j)

def start (x : X 4) := b.raw (x 0, x 3)

/-- Gloss at negligible scale on the two axis variables. -/
def beam := gloss b.start ∘ spine

def site : Site where
  a := b.a
  dummy := false
  active := true
  lens := b.i
  ν := if j.tail then j.N / b.D else 1
  ray := Function.curry b.beam
  y := b.y
  ℓ := b.s.ℓ
  width := Pass.width R j b.a false

end Ticket

variable {b : ℋ (Ticket R j)} {u t : ℋ ℝ}

lemma bulk [Season] (j : Task) : Margin j.N := by
  cases e : j.mild <;> simp only [Task.N, e, Bool.false_eq_true, ↓reduceIte]
  · exact ⟨by dominance only, Ev.all one_pos⟩
  · exact ⟨Season.rim.widthMag, Season.rim.widthPos.mono (lt_of_lt_of_le one_pos)⟩

lemma shrink [Cur] {u : ℝ} (h : innerRange u) : range u :=
  le_trans h (by gcongr; exact shutter_pos.le; norm_num)

lemma zero_range : Ev (range 0) :=
  Ev.all (by intro; unfold range; rw [abs_zero]; have := shutter_pos; positivity)

lemma label [Cur] {u : ℝ} (h : range u) : Label u :=
  lt_of_le_of_lt h (by gcongr; exact shutter_pos; norm_num)

/-- Time and coordinate in the slightly shrunken shutter range. -/
structure Flash (b : ℋ (Ticket R j)) (u t : ℋ ℝ) : Prop extends Hour b t where
  here : Ev (range u)

lemma Flash.scene (h : Flash b u t) : Scene b u t :=
  ⟨h.toHour, h.here.mono label⟩

lemma real_shutter : ¬ K.Negl shutter := by
  unfold shutter
  dominance only

omit [Epoch] in
lemma sub_event (q : X 4) (z : Ray.Phase 3) :
    q - Ray.event (q 0) z = X.cons 0 (q.tail - z.1) :=
  X.ext_tail (sub_self _) rfl

/-- Placement regularity around any axis point. -/
lemma Scene.neighbor [Season] (h : Scene b u t) (z : ℋ (X 4))
    (d : ordinary.Dom (z - b.axis (u, t)) 1) :
    ordinary.Dom z.tail 1 ∧ ordinary.Drift 3 (j.place b.a) z 1 1 := by
  have s : ordinary.Dom z.tail 1 :=
    (d.tail.add h.space).congr (Ev.all (sub_add_cancel ..))
  have a : ordinary.Dom (z 0 - t) 1 :=
    (d.coord 0).congr (h.time.mono fun f => congrArg (z 0 - ·) f)
  exact ⟨s, place_low s ((d_equiv a).1.trans h.bounded)⟩

lemma Scene.lip [Season] (h : Scene b u t) {q r : ℋ (X 4)}
    (d : ordinary.Dom (q - b.axis (u, t)) 1)
    (e : ordinary.Dom (r - b.axis (u, t)) 1) :
    ordinary.Dom (j.place b.a q - j.place b.a r) ‖q - r‖ :=
  secant (by decide) fun z hz => (h.neighbor z (.on_segment e d hz)).2

/-! ## Gloss -/

namespace Flash
variable [Season] (h : Flash b u t)
include h

lemma start (x : ℋ (X 4)) (n : K.Negl (x - spine (u, t))) :
    K.g.Sym ⊤ b.start x (fun _ => light R) 1 := by
  have a : K.Negl (x 0 - u) := fun c => (n c).coord 0
  have d : K.Negl (x 3 - t) := fun c => (n c).coord 3
  have e : Ev (|x 0 - u| < shutter / 5) := by
    dominance only [a, real_shutter, Ev.all shutter_pos]
  have s : Scene b (x 0) (x 3) := by
    refine ⟨h.shift (.of_not_lo (by dominance only [d])), ?_⟩
    evt [h.here, e] with p a
    unfold range at p
    unfold Label
    price only [p, a]
  exact s.high.comp (f := fun y : X 4 => (y 0, y 3)) (Level.high.coasts
    ((Gauge.Drift.id.apply 0).prodMk (Gauge.Drift.id.apply 3))).fits_inv

/-- Gloss via artificial extra variables. -/
lemma polished : Ev (CAt ⊤ (gloss b.start) (spine (u, t))) ∧
    Evap ⊤ (gloss b.start - b.start) (spine (u, t)) :=
  Evap.dry_smooth (fun x n => ⟨_, light_moderate R, h.start x n⟩) gloss_smooth gloss_negl

lemma smooth : Ev (CAt ⊤ b.beam (u, t)) := by
  evt [h.polished.1] with p
  exact p.comp _ (by
    rw [show spine = _ from funext fun z => spine_eq z.1 z.2]
    fun_prop)

/-- On restriction error remains negligible through all jets. -/
lemma error : Evap ⊤ (b.beam - b.raw) (u, t) :=
  Evap.of_power fun r => (h.polished.2.power r).comp spine_drift.of_ordinary.fits_one

lemma close : K.Negl (b.beam (u, t) - b.raw (u, t)) :=
  h.error.bound [] le_top

lemma near_axis : K.Negl (Ray.event t (b.site.ray u t) - b.axis (u, t)) := by
  intro c
  exact .pi (Fin.cases
    (.congr .zero (h.scene.time.mono fun g => (sub_eq_zero.mpr g.symm).symm))
    (fun i => (h.close c).fst.coord i))

lemma locate (warm : K.Mag 0 (b.d t)) :
    K.g.Dom (j.place b.a (Ray.event t (b.site.ray u t)) - b.ruling.pt t) shutter := by
  have lip := h.scene.lip (q := Ray.event t (b.site.ray u t)) (r := b.axis (u, t))
    (by dominance only [h.near_axis]) (by vdom)
  vdom [h.near_axis, lip, h.scene.located warm, real_shutter]

lemma momentum : K.Negl ((b.beam (u, t)).2 - (b.raw (u, t)).2) :=
  fun a => (h.close a).snd

lemma diff : Ev (DifferentiableAt ℝ b.beam (u, t)) :=
  h.smooth.mono fun p => p.diff le_top

lemma pd_close (i) : K.Negl (pd i b.beam (u, t) - pd i b.raw (u, t)) := by
  apply (h.error.bound [i] le_top).congr
  evt [h.diff, h.scene.high.uc.diff le_top] with p s
  exact pd_sub i p s

lemma pd_spatial (i) : K.Negl ((pd i b.beam (u, t)).1 - (pd i b.raw (u, t)).1) :=
  fun a => (h.pd_close i a).fst

variable {G : Gauge}

lemma low (c : Clarity b t G) : G.Sym 1 b.beam (u, t) 1 1 := by
  have e := h.error.ord (s := 1) (by dominance only)
  exact sym_of_error (e.of_ordinary.lower le_top) (h.scene.low c)

lemma mild (c : Clarity b t G) : MildAxis b.site G u t := by
  refine ⟨h.low c, ?_⟩
  change G.Dom _ ‖(b.beam (u, t)).2‖
  apply Gauge.Dom.of_ordinary
  dominance only [h.momentum, h.scene.amplitude]

lemma high : K.g.Sym ⊤ b.beam (u, t) (fun _ => light R) 1 :=
  sym_of_error (Level.high.vanish h.error (by dominance only)) h.scene.high

lemma time_deriv : Ev (deriv (b.site.ray u) t = pd vert b.beam (u, t)) := by
  evt [h.diff] with p
  exact ((pd_inr _ p).trans (pd_real ..)).symm

lemma label_deriv :
    Ev (deriv (fun z => b.site.ray z t) u = pd horiz b.beam (u, t)) := by
  evt [h.diff] with p
  exact ((pd_inl _ p).trans (pd_real ..)).symm

/-! ## Contact and motion

Contact through the gloss by bilinear expansion.
Motion needs actual placement clearance as well: we get to use
`Bearing` to predict the time derivative. -/

omit [Epoch] [Season] h in
lemma dot_negl {n : ℕ} {p p' x x' : ℋ (X n)}
    (hp : K.g.Dom p' 1) (hx : K.g.Dom x' 1)
    (dp : K.Negl (p - p')) (dx : K.Negl (x - x')) :
    K.Negl (p ⬝ᵥ x - p' ⬝ᵥ x') := by
  intro c
  have q : K.g.Dom p 1 := by dominance only [hp, dp]
  have e₁ := q.dot (Scale.bd_iff_dom.mp (dx c))
  have e₂ := (Scale.bd_iff_dom.mp (dp c)).dot hx
  simp only [dotProduct_sub, sub_dotProduct, one_mul, mul_one] at e₁ e₂
  exact Scale.bd_iff_dom.mpr ((e₁.add e₂).congr (Ev.all (sub_add_sub_cancel ..)))

lemma raw_deriv (i) : K.g.Dom (pd i b.raw (u, t)) 1 :=
  pd_dom (h.scene.low .plain).drift le_rfl i

lemma contact :
    K.Negl ((b.beam (u, t)).2 ⬝ᵥ (pd horiz b.beam (u, t)).1 + 1) := by
  have d := dot_negl (h.scene.low .plain).val.snd (h.raw_deriv horiz).fst
    h.momentum (h.pd_spatial horiz)
  evrw [h.scene.contact] at d
  simpa only [sub_neg_eq_add] using d

lemma row (w : ℋ (X 4)) (hw : K.g.Dom w 1) :
    K.Negl (Front.contact b.site u t w - b.normal (b.axis (u, t)) ⬝ᵥ w) := by
  unfold Front.contact
  evrw [h.time_deriv, ← h.scene.contact_row w]
  refine dot_negl (h.scene.low .plain).val.snd ?_ h.momentum ?_
  · refine hw.tail.sub ?_
    dominance only [hw.coord 0, (h.raw_deriv vert).fst]
  · simp only [sub_sub_sub_cancel_left, ← smul_sub]
    vdom [hw.coord 0, h.pd_spatial vert]

variable (s : Clearance.Stage R j b.a (b.axis (u, t)))
include s

lemma test : Bearing.Test R j b.site u t (b.curve u) (b.tick u) := by
  have ret := returnable s.toPermit
  refine ⟨h.ok, h.scene.address.box, ?_, ?_, Ev.all (place_time _), ?_,
    ret.det.1, ret.det.2, ?_⟩
  · evt [h.scene.curve_deriv, h.scene.tick_diff, h.scene.tick_speed.1, h.scene.replay]
      with a b c d
    exact ⟨a.differentiableAt, b, c, d⟩
  · exact s.visible.and h.scene.address.there.projects
  · intro x n
    change K.Negl (x - b.axis (u, t)) at n
    exact (h.scene.neighbor x (by dominance only [n])).2
  · change K.Mag 0 ‖(b.raw (u, t)).2‖
    dominance only [(h.scene.low .plain).val.snd, h.scene.amplitude]

lemma accurate (law : Bearing.Alignment) :
    Bearing.Accurate R j b.site t (b.curve u) (b.beam (u, t)) :=
  law _ _ _ _ _ _ _ (h.test s) _ h.close

lemma motion (law : Bearing.Alignment) :
    K.Negl (deriv (b.site.ray u) t - j.field b.a R (t, b.beam (u, t))) := by
  have m := (h.accurate s law).flow
  change K.Negl (deriv (fun v => b.raw (u, v)) t - _) at m
  have e : Ev (deriv (fun v => b.raw (u, v)) t = pd vert b.raw (u, t)) := by
    evt [h.scene.high.uc.diff le_top] with a
    exact ((pd_inr _ a).trans (pd_real ..)).symm
  evrw [e] at m
  evrw [h.time_deriv]
  exact ((h.pd_close vert).add m).congr (Ev.all (sub_add_sub_cancel ..))

lemma track (e : j.tail = false) (law : Bearing.Alignment) :
    K.g.Dom ((b.beam (u, t)).1 - b.ruling.x t) shutter ∧
    K.g.Dom ((Ray.dir (b.beam (u, t))).2 - b.ruling.dir t) shutter := by
  constructor
  · have p : K.g.Dom (Ray.event t (b.site.ray u t) - b.ruling.pt t) shutter := by
      vdom [h.near_axis, real_shutter, h.scene.near_ruling e]
    exact p.tail
  · have z := (returnable s.toPermit).tube
    simp only [place_regular e, id_eq] at z
    obtain ⟨r, a, d, v⟩ := h.scene.directed e
    exact (((h.accurate s law).direction e z r a v).add d).congr
      (Ev.all (sub_add_sub_cancel ..))

end Flash

/-! ## Tail normalization

At fixed time, vary the label. We already have the exact replay
estimates; longitudinal slope is D up to small error, angular
velocity is very small. These survive the gloss. Thus contact
forces longitudinal momentum strictly negative and of unit size. -/

section
variable [Season] {G : Gauge} {k : ℕ∞} {L : ℋ ℝ}

namespace Flash
variable (h : Flash b u t) (e : j.tail = true)
include h e

lemma angular (l : Level R G k @L) :
    G.Sym k (fun z => X.tail (b.beam (z, t)).1 - b.y) u
      (fun _ => L) (b.d t ^ (0.67 : ℝ)) := by
  have err := (l.vanish h.error (h.weight 0.67)).fst.clm (X.tailL 2)
  exact (err.add (h.scene.angular e l)).curryL.congr
    (Ev.all (Eventually.of_forall fun _ => (sub_add_sub_cancel ..).symm))

lemma longitudinal :
    ∃ ε : ℋ ℝ, ¬ ordinary.Dom (1 : ℋ ℝ) ε ∧
      ordinary.Drift 1 (fun z => (b.beam (z, t)).1 0 - b.D * z) u 1 ε := by
  refine ⟨b.d t ^ slip, ?_, ?_⟩
  · dominance only [cv_zero_iff.mp (h.decay e), slip_pos, Ev.all (Ticket.dpos b t)]
  · have err := (Level.low.vanish (R := R) h.error (h.weight slip)).fst.apply 0
    have moved := (err.add (h.scene.longitudinal e)).curryL
    refine (moved.drift.add (.const (b.D * b.seed.z))).congr ?_
    refine .all (.of_forall fun z => ?_)
    change _ - _ * z = ((b.beam (z, t)).1 0 - (b.raw (z, t)).1 0 +
      ((b.raw (z, t)).1 0 - b.D * (b.seed.z + z))) + _
    ring

omit e in
lemma tangent :
    Ev (HasDerivAt (fun z => (b.beam (z, t)).1) (pd horiz b.beam (u, t)).1 u) := by
  evt [h.diff] with g
  rw [pd_inl () g, pd_real]
  exact (ContinuousLinearMap.fst ℝ _ _).hasFDerivAt.comp_hasDerivAt u
    (g.comp (f := fun z => (z, t)) u
      (differentiableAt_id.prodMk (differentiableAt_const t))).hasDerivAt

lemma length :
    ¬ ordinary.Dom (1 : ℋ ℝ) ((pd horiz b.beam (u, t)).1 0 - b.D) := by
  obtain ⟨ε, tiny, hε⟩ := h.longitudinal e
  intro h'
  refine tiny (h'.trans ?_)
  apply (pd_dom hε le_rfl ()).congr
  evt [h.tangent] with g
  rw [pd_real]
  exact ((hasDerivAt_pi.mp g 0).sub (by simpa using (hasDerivAt_id' u).const_mul b.D)).deriv

lemma angle : ordinary.Dom (X.tail (pd horiz b.beam (u, t)).1) (b.d t ^ (0.67 : ℝ)) := by
  apply (pd_dom (h.angular e .low).drift le_rfl ()).congr
  evt [h.tangent] with g
  rw [pd_real]
  exact ((((X.tailL _).hasFDerivAt).comp_hasDerivAt u g).sub_const _).deriv

lemma sign :
    Ev ((b.beam (u, t)).2 0 < 0) ∧ ordinary.Dom (1 : ℋ ℝ) ((b.beam (u, t)).2 0) := by
  let p : ℋ (X 3) := (b.beam (u, t)).2
  let w : ℋ (X 3) := (pd horiz b.beam (u, t)).1
  have hp : ordinary.Dom p 1 := (h.low (.tail e)).val.snd
  have d : ordinary.Dom (p.tail ⬝ᵥ w.tail) (1 * (b.d t ^ (0.67 : ℝ))) :=
    hp.tail.dot (h.angle e)
  have n : K.Negl (p 0 * w 0 + p.tail ⬝ᵥ w.tail + 1) := by
    simpa only [← X.dot_tail] using h.contact
  have c : ¬ ordinary.Dom (1 : ℋ ℝ) (w 0 - b.D) := h.length e
  have tiny : ¬ ordinary.Dom (1 : ℋ ℝ) (p 0 * b.D + 1) := by
    have eq : Ev (p 0 * b.D + 1 =
        (p 0 * w 0 + p.tail ⬝ᵥ w.tail + 1) - p.tail ⬝ᵥ w.tail - p 0 * (w 0 - b.D)) :=
      .all (by intro; ring)
    evrw [eq]
    dominance only [n, d, cv_zero_iff.mp (h.decay e), Ev.all (Ticket.dpos b t),
      hp.coord 0, c]
  have pos : Ev (0 < b.D) := Ev.all (by intro; exact Real.exp_pos _)
  change Ev (p 0 < 0) ∧ ordinary.Dom _ (p 0)
  constructor <;> vdom [tiny, pos, (h.checked.ratio e).1]

end Flash
end

/-! ## Cleared timing -/

/-- Precisely what is needed of the clearance along the axis. -/
structure Times (b : ℋ (Ticket R j)) (T : ℋ (Set ℝ)) : Prop extends Checked b where
  hour (t : ℋ ℝ) : Ev (t ∈ T) → Hour b t
  stage (u t : ℋ ℝ) : Ev (t ∈ T) → Ev (range u) → Clearance.Stage R j b.a (b.axis (u, t))

lemma Ticket.ν_regular [Cur] (b : Ticket R j) (e : j.tail = false) : b.site.ν = 1 :=
  ite_eq_right (by simp [e])

lemma Ticket.ν_tail [Cur] (b : Ticket R j) (e : j.tail = true) :
    b.site.ν = j.N / b.D := ite_eq_left e

lemma Checked.quality [Season] (c : Checked b) : Quality b.site := by
  refine ⟨?_, Ticket.scale b⟩
  cases e : j.tail
  · simp only [Ticket.ν_regular, e]
    exact ⟨by dominance only, Ev.all one_pos⟩
  · simp only [Ticket.ν_tail, e]
    obtain ⟨m, p⟩ := bulk j
    obtain ⟨u, l⟩ := c.ratio e
    constructor
    · dominance only [m, u, l]
    · exact p.mono fun n => div_pos n (Real.exp_pos _)

namespace Times
variable {T : ℋ (Set ℝ)}

lemma flash (c : Times b T) (a : Ev (range u)) (d : Ev (t ∈ T)) : Flash b u t :=
  ⟨c.hour _ d, a⟩

variable [Season]

lemma axis (c : Times b T) (law : Bearing.Alignment) : AxisOK R j b.site T where
  smooth := Ev.forall_iff.mpr fun _ => Ev.forall_iff.mpr fun _ =>
    Ev.imp_iff.mpr fun a => Ev.imp_iff.mpr fun d => (c.flash a d).smooth
  flow u t _ a d := (c.flash a d).motion (c.stage _ _ d a) law
  contact u t a d := by
    evrw [(c.flash a d).label_deriv]
    exact (c.flash a d).contact
  high u t a d := (c.flash a d).high.curryL

lemma deep {b : ℋ (Ticket .interior j)} (c : Times b T)
    (e : j.tail = true) (law : Bearing.Alignment) : TailAxis j b.site T where
  toAxisOK := c.axis law
  ratio := by
    simp only [Ticket.ν_tail, e]
    obtain ⟨u, l⟩ := c.ratio e
    constructor <;> dominance only [u, l]
  dive u t a d :=
    ⟨((c.flash a d).low (.tail e)).curryL, (c.flash a d).sign e⟩
  intercept u t a d := by
    have eq : Ev (j.N / b.site.ν = b.D) := by
      evt [(bulk j).2] with p
      rw [Ticket.ν_tail b e, div_div_eq_mul_div, mul_div_cancel_left₀ _ p.ne']
    evrw [eq]
    exact (c.flash a d).longitudinal e
  angular u t a d := ⟨(c.flash a d).angular e .low, (c.flash a d).angular e .high⟩

end Times

/-! ## Reading the tape

First the contact stencil and the aperture in terms of our actual
transitions (for points on the tape). Then the allocation of tape
encounters by spot. -/

variable [Season] {x q : ℋ (X 4)}

/-- Read at a near-axis event. -/
lemma Flash.stencil (h : Flash b u (q 0))
    (n : K.Negl (q.tail - (b.site.ray u (q 0)).1)) :
    K.Negl (b.read q 0 - u) ∧ K.Negl (xx (b.read q)) ∧
    ∀ w : ℋ (X 4), K.g.Dom w 1 →
      K.Negl (fderiv ℝ b.read q w 0 + Front.contact b.site u (q 0) w) := by
  have m : K.Negl (q - Ray.event (q 0) (b.site.ray u (q 0))) := by
    simp only [sub_event]
    exact fun a => .cons .zero (n a)
  have g := (m.add h.near_axis).congr (Ev.all (sub_add_sub_cancel ..))
  obtain ⟨r, d⟩ := h.scene.address.read_negl g
  refine ⟨fun a => (r a).coord 0, fun a => .pi fun i => ?_, ?_⟩
  · have p := (r a).coord (tx i)
    simpa only [Pi.sub_apply, Ticket.address, comp_apply, spine, ixt_tx,
      Pi.zero_apply, sub_zero, xx] using p
  · intro w hw
    have drop : K.Negl
        ((jac b.read q 0 - jac b.read (b.axis (u, q 0)) 0) ⬝ᵥ w) := by
      intro a
      have p := ((d a).coord 0).dom.dot hw
      simp only [mul_one] at p
      exact .of_dom p
    refine (drop.add (h.row w hw)).congr (.all ?_)
    intro
    rw [← jac_mv, Ticket.normal, sub_dotProduct, neg_dotProduct]
    rw [sub_neg_eq_add, add_left_comm, sub_add_cancel]
    exact add_comm ..

omit [Season] in
lemma Ticket.opening (b : ℋ (Ticket R j)) :
    Ev (0 < b.s.ℓ) ∧ ¬ K.Negl b.s.ℓ := by
  obtain d | d := Ev.or_iff.mp (Ticket.scale b) <;>
    evrw [d] <;> unfold waist <;> constructor <;> dominance only

/-- Distance to site ray in terms of label, transverse coordinate and gap. -/
lemma Across.precise (h : Across b (q 0) x) {m : ℋ ℝ} (lo : ¬ K.Negl m)
    (hu : Ev (range u)) (lab : K.g.Dom (x 0 - u) m) (ang : K.g.Dom (xx x) m)
    (d : K.g.Dom (b.event x - q) m) :
    K.g.Dom (q.tail - (b.site.ray u (q 0)).1) m := by
  have s : Flash b u (q 0) := ⟨h.toHour, hu⟩
  have w := h.compare_axis s.scene.label lab ang (d.coord 0)
  have p : K.g.Dom (q - Ray.event (q 0) (b.site.ray u (q 0))) m := by
    vdom [w, d, s.near_axis, lo]
  exact p.tail

/-- Exact tape encounter. -/
structure Hit (b : ℋ (Ticket R j)) (q : ℋ (X 4)) : Prop extends
    Across b (q 0) (b.read q) where
  return_here : Ev (b.event (b.read q) = q)

namespace Hit
variable (h : Hit b q)
include h

omit [Season] in
lemma step (a : ℋ ℝ) : K.g.Dom (b.event (b.read q) - q) a := by
  evrw [h.return_here]
  simp only [sub_self]
  exact .zero

omit [Season] in
lemma asEdge : Edge b (q 0) (b.read q) q :=
  ⟨h.toAcross, (h.step _).neg.congr (Ev.all (neg_sub ..))⟩

/-- Neighborhood estimates at a focus. -/
lemma aperture (f : Ev (Pass.focus R j b.site q)) :
    Pass.Aperture R j b.site q := by
  have e : Ev (|b.read q 0| ≤ 7.2 * shutter ∧ ‖xx (b.read q)‖ ≤ 0.95 * b.s.width) := by
    simp only [Pass.focus, ← Region.path_case] at f
    evt [f] with f
    rw [← b.shutter_eq]
    exact f
  refine ⟨?_, h.asEdge.jac_high.val, ?_⟩
  · obtain ⟨p, l⟩ := Ticket.opening b
    refine h.precise (u := b.read q 0) (m := ‖xx (b.read q)‖ + b.s.ℓ^3)
      (by dominance only [p, l]) ?_ ?_ (by dominance only [p]) (h.step _)
    · exact e.mono fun g => le_trans g.1 (by gcongr; exact shutter_pos.le; norm_num)
    · simp only [sub_self]; exact .zero
  · obtain ⟨diag, d, a⟩ := h.toAcross.window e
    refine ⟨diag, d, fun z hz => ?_⟩
    have w : Edge b (q 0) (b.read q) z := by
      refine ⟨h.toAcross, ?_⟩
      evrw [h.return_here]
      unfold radius
      vdom [hz]
    exact ⟨w.read_sym, a _ w⟩

lemma inverse :
    Ev ((jac b.event (b.read q)).mm (jac b.read q) = Mat.one _) := by
  evt [h.asEdge.right, h.low.uc.diff le_rfl, h.asEdge.read_high.uc.diff le_top] with g a d
  rw [← jac_comp a d]
  exact (jac_congr (G := id) g).trans (jac_id _)

/-- At the bend, tick in the waist band. Here we're in a
regular cylinder site in the interior; transfer calibration
(fan for column 0, track for column 3). -/
lemma turn (e : j.tail = false) (r : R = .interior)
    (w : Ev (|b.read q 3| ≤ shutter ^ 20)) : Pass.AtBend R j b.site q := by
  subst R
  obtain ⟨fan, k⟩ := h.tape.calibration.waist h.here w h.tape.sharp
  have f : InFan b.i (pd 0 b.event (b.read q)) := by
    have a : Ev (pd 0 b.event (b.read q) = pd 0 b.tape.emb (b.read q)) := by
      evt []
      rw [event_regular e]
      change pd 0 (fun x => b.tape.emb x + _) _ = _
      rw [pd, fderiv_add_const]
      rfl
    evrw [a]
    exact fan
  obtain ⟨near, dir⟩ := k.track trivial
  unfold ruleVel at dir
  have center : Ev (b.i.line .inner b.i.t = b.i.z) := .all Ray.flow_self
  have emb : Ev (traceEmb b.i b.tape .inner = b.event) :=
    .all (event_regular e b).symm
  evrw [center, emb, h.return_here] at near
  evrw [center, emb] at dir
  obtain ⟨_, a⟩ := Season.kit.atlas
  have pos : Ev (Ray.event b.i.t b.i.z = b.i.pt) := by
    evt [a, h.ok] with a ok
    exact (a.flight (c := .rule b.i) ok).launch
  evrw [pos] at near
  have cost : K.g.Dom (jac b.event (b.read q)) 1 :=
    (h.low.along_jac (l := 0) (by decide)).val.of_ordinary
  have m (i : Fin 4) (l : ordinary.Dom (1 : ℋ ℝ) (jac b.event (b.read q) 0 i)) :
      K.Mag 0 (jac b.event (b.read q) 0 i) := by dominance only [l, (cost.coord 0).coord i]
  exact ⟨near, jac b.event (b.read q), h.inverse, cost, m _ h.speed.2, m _ f.2.1, f.1, dir, f.2.2⟩

lemma record : Pass.Spotted R j b.site q := by
  refine ⟨?_, ?_, h.aperture, ?_⟩
  · have p := h.there.place
    evrw [h.return_here] at p
    evt [p, h.box, h.ok, h.strict] with p m ok s
    refine ⟨rfl, ok, ?_, m, ?_, p⟩
    · rw [← Region.path_case]; rfl
    · rw [← Region.path_case]; exact s
  · simp only [← Region.path_case]
    exact h.compare
  · intro d
    change Ev (|b.read q 3| < _) at d
    have a : Fleck (b.read q 3) 0 := by
      apply Fleck.zero_iff.mpr
      dominance only [d, Fleck.zero_iff.mp Tariff.narrow]
    obtain ⟨e, r⟩ := h.bend a
    exact ⟨by rintro rfl; contradiction, r, fun _ => h.turn e r (d.mono le_of_lt)⟩

end Hit

omit [Season] in
lemma near_neighbor {a : ℋ ℝ} (h : Ev (Pass.near R j a q)) :
    ∃ z : ℋ (X 4), K.g.Dom (z - q) shutter ∧ Ev (j.place a z ∈ R.seen) := by
  obtain ⟨z, f⟩ := Ev.exists_iff.mp h
  obtain ⟨d, g⟩ := Ev.and_iff.mp f
  exact ⟨z, by vdom [d], g⟩

end Course

/-! ## Ambient stencil and clearing

Clearance spot → the reading certificate for Pass. First the ambient
geometry of an encounter and how the spot picks out its lens (in
particular the tag can't be blank). Then at an active site apply
the transition analysis. -/

open Course

variable [Season] {b : ℋ (Ticket R j)} {q : ℋ (X 4)}

namespace Clearance.Spot

section
variable {a : ℋ ℝ} {i : ℋ Tag} (s : Spot R j a i q)
include s

omit [Season] in
lemma belt : Belt R (j.place a q) :=
  fun r => ⟨0.1, by norm_num,
    (s.exterior r).mono fun d => ⟨d.1, d.2.trans (by norm_num)⟩⟩

lemma ambient :
    Ev (let y := j.place a q
        y ∈ R.visible ∧ R.projects y ∧
        CAt ⊤ R.master y ∧ (jac R.master y).det ≠ 0 ∧
        (y ∉ R.seen → q ∈ _root_.interior {z | j.place a z ∉ R.seen})) := by
  evt [s.visible, s.belt.projects, s.belt.master_reg, (Season.installed R).sound,
    place_diff (j := j) (a := a) (q := q)] with v p g m d
  refine ⟨v, p, g.1, g.2, fun off => ?_⟩
  have z : R.master (j.place a q) ∉ R.roster.zone R.tapes := fun e => off ⟨p, e⟩
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [(g.1.continuousAt.comp d.continuousAt)
    (m.closed_zone.isOpen_compl.mem_nhds z)] with x h
  exact fun g => h g.2

omit [Season] in
lemma master :
    K.g.Sym ⊤ (jac R.master) (j.place a q) (fun _ => 1) 1 ∧
    K.g.Sym ⊤ (fun z => (jac R.master z).inv) (j.place a q) (fun _ => 1) 1 :=
  ⟨(s.belt.master_drift.along_jac le_top).of_ordinary,
    s.belt.inverse.of_ordinary⟩

lemma near (p : ℋ (X 4)) (n : K.Negl (p - j.place a q)) (g : Ev (p ∈ R.seen)) :
    Ev (Pass.near R j a q) := by
  have d := (returnable s.toPermit).stencil n
  have e : Ev (dist (withdraw j a p) q ≤ shutter) := by
    simp only [dist_eq_norm]
    dominance only [d, real_shutter, Ev.all shutter_pos]
  evt [g, e, redo_place (j := j) (a := a)] with g e f
  exact ⟨_, e, (f p).symm ▸ g⟩

/-- At a neighbor that places into the seen region, we indeed see this
same tape, tick realized near the present time. In particular the tag is active. -/
lemma sight {z : ℋ (X 4)} (d : K.g.Dom (z - q) shutter)
    (g : Ev (j.place a z ∈ R.seen)) :
    let x : ℋ (X 4) := R.decode i.lens (j.place a z)
    Ev (i.active = true) ∧ Ev (TapeSight R (j.place a z) i.lens x) ∧
      ∃ r : ℋ ℝ, Fleck r (q 0) ∧ Ev (dial R i.lens r = x 3) := by
  have f : Fleck z q := .of_not_lo (by dominance only [d, Fleck.zero_iff.mp Tariff.narrow])
  obtain ⟨l, w, t⟩ := TapeAt.get g (Season.installed R) Season.force
  obtain ⟨p, c⟩ := s.tape _ f _ _ t.ok t.mem t.place
  obtain ⟨h, e⟩ := Ev.and_iff.mp p
  dsimp only
  evrw [← e, t.address]
  exact ⟨h, t.sight, c⟩

end

variable {i : ℋ Tag}

lemma inactive {v : ℋ Site} (s : Spot R j v.a i q)
    (u : ¬ Ev (i.active = true)) (a : ¬ Ev (v.active = true)) :
    Pass.Clear R j v q where
  ambient := s.ambient
  master := s.master
  stencil := s.near
  centered hnear := by
    obtain ⟨z, d, g⟩ := near_neighbor hnear
    exact (u (s.sight d g).1).elim
  contact_test _ p := (a p).elim
  record g := (u (s.sight (by vdom) g).1).elim

variable (s : Spot R j b.a (Clearance.on b.i) q) (h : Hour b (q 0))
include s h

lemma encounter {z : ℋ (X 4)} (d : K.g.Dom (z - q) shutter)
    (g : Ev (j.place b.a z ∈ R.seen)) :
    Across b (q 0) (b.read z) ∧ Ev (b.event (b.read z) = z) := by
  obtain ⟨-, w, r, f, e⟩ := s.sight d g
  have t : TapeAt R (j.place b.a z) b.i (b.read z) := ⟨w, h.tape⟩
  have a := (h.dial_clock.fleck f).symm.trans (.of_eq e)
  refine ⟨⟨⟨h, a.symm⟩, t.on⟩, ?_⟩
  evt [undo_place (j := j) (a := b.a), t.trace] with u k
  exact (congrArg (withdraw j b.a) k).trans (u _)

lemma clear_ticket : Pass.Clear R j b.site q where
  ambient := s.ambient
  master := s.master
  stencil := s.near
  centered hnear := by
    obtain ⟨z, d, g⟩ := near_neighbor hnear
    obtain ⟨e, t⟩ := s.encounter h d g
    obtain ⟨r, w⟩ := Ev.and_iff.mp e.edge
    refine ⟨Ev.all rfl, e.precise real_shutter zero_range ?_ ?_ ?_⟩
    · simp only [sub_zero]; dominance only [r]
    · dominance only [w, (width_shutter b).mono fun x => x.2]
    · evrw [t]
      exact d
  contact_test _ _ p := Flash.stencil ⟨h, p.mono shrink⟩
  record g := by
    obtain ⟨e, t⟩ := s.encounter h (by vdom) g
    exact Hit.record ⟨e, t⟩

end Clearance.Spot

namespace Course
variable {u t : ℋ ℝ}

/-- For active sites, clearance suffices throughout the venue. -/
lemma Checked.readable {V : ℋ (Set (X 4))} (c : Checked b)
    (v : ∀ q : ℋ (X 4), Ev (q ∈ V) →
      Clearance.Spot R j b.a (Clearance.on b.i) q ∧ Hour b (q 0)) :
    Pass.Readable R j b.site V where
  toQuality := c.quality
  width := Ev.all rfl
  crossing _ _ := c.lens
  permit q g := (v q g).1.toPermit
  clear q g _ := (v q g).1.clear_ticket (v q g).2

/-! ## Regular sites -/

/-- Assembly and passage laws packaged at a single office. -/
structure Workshop (o : Office R j) : Prop where
  law : Bearing.Alignment
  venue {v : ℋ Site} {V : ℋ (Set (X 4))} : Pass.Readable R j v V → Venue o v V

def blank (R : Region) (j : Task) [Cur] : Site :=
  { (default : Site) with
    a := 0
    dummy := true
    active := false
    ν := 1
    ℓ := waist 0.8
    width := Pass.width R j 0 true }

/-- Regular sites, with precisely the clearance margin from the posts guarantee. -/
lemma regular {o : Office R j} (w : Workshop o) (posts : Clearance.Posts)
    (j' : j = .crossing ∨ j = .sweep) : RegularSites o := by
  have e : j.tail = false := by rcases j' with rfl | rfl <;> rfl
  refine ⟨blank R j, (fun i => (⟨i, 0⟩ : Ticket R j).site),
    Ev.all ⟨rfl, rfl⟩, fun δ margin => ?_⟩
  obtain ⟨off, r, m, p⟩ := posts.regular R j δ j' margin
  constructor
  -- dummy
  · refine w.venue ⟨⟨?_, Ev.all (.inl rfl)⟩, Ev.all rfl,
      fun _ h => Bool.noConfusion h.exists.choose_spec, off,
      fun _ _ h => Bool.noConfusion h.exists.choose_spec⟩
    exact ⟨show K.Mag 0 (1 : ℋ ℝ) from by dominance only, Ev.all one_pos⟩
  -- active
  refine ⟨r, m, fun i l hi el => ?_⟩
  let b : ℋ (Ticket R j) := ⟨i, 0⟩
  change Regular.Live o i l δ r b.site
  have g := p i l hi el
  change Ev (l = b.ruling) at el
  have hour (t : ℋ ℝ) (d : Ev (t ∈ Regular.times R l δ r)) : Hour b t := by
    refine ⟨hi, fun _ => g.time t d, by simp [e], ?_⟩
    simp only [Ticket.regular e, Pi.one_apply]; dominance only
  -- Clearance: use the original post radius since the (unglossed) axis is well inside.
  have c : Times b (Regular.times R l δ r) := by
    refine ⟨⟨hi, by simp [e]⟩, hour, fun u t d a => ?_⟩
    have s : Scene b u t := (Flash.mk (hour t d) a).scene
    refine (g.spot _ ?_).toStage
    simp only [Regular.space, mem_ofPred]
    evrw [s.time]
    refine Ev.and_iff.mpr ⟨d, ?_⟩
    evrw [el]
    have h : K.g.Dom ((b.axis (u, t)).tail - b.ruling.x t) shutter :=
      (s.near_ruling e).tail
    simp only [dist_eq_norm]
    dominance only [h, m.1, m.2, Fleck.zero_iff.mp Tariff.narrow]
  exact {
    toVenue := w.venue (c.readable fun q h => ⟨g.spot q h, hour _ (h.mono fun p => p.1)⟩)
    toAxisOK := c.axis w.law
    site := Ev.all ⟨rfl, rfl, rfl, b.ν_regular e⟩
    during := Ev.forall_iff.mpr fun t => Ev.imp_iff.mpr fun d => by
      evrw [el]
      exact (hour t d).times
    axis u t a d := ⟨(c.flash a d).mild .plain, fun f => (c.flash a d).mild (.compact e f)⟩
    track u t a d := by
      evrw [el]
      exact (c.flash a d).track (c.stage _ _ d a) e w.law
  }

/-! ## Narrow sites -/

lemma rim_huge : ¬ ordinary.Dom rimWidth 1 := by
  rintro ⟨C, p⟩
  simp only [abs_one, mul_one] at p
  obtain ⟨_, d, e⟩ := (p.and (Season.rim.widthLarge (C+1))).exists
  price only [d, e]

lemma shorten {r : ℋ ℝ} (m : Margin r) :
    ∃ z : ℋ ℝ, Margin z ∧ Ev (z ≤ r) ∧ ordinary.Dom z 1 ∧ ¬ ordinary.Dom r z := by
  refine ⟨r / (1+r) / rimWidth, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  all_goals dominance only [m.1, m.2, rim_huge, Season.rim.widthMag, Season.rim.widthPos]

/-- For narrow sites the clearance post comes with radius r in the cylinder.
Offer a shorter radius z in outer coordinates — under placement we can afford
O(z) error on top of the shutter error. -/
lemma narrowSites {o : Office .interior .narrow} (w : Workshop o)
    (posts : Clearance.Posts) : NarrowSites o := by
  intro i l s e δ hi el se line room safe far
  obtain ⟨r, m, p⟩ := posts.narrow i l s e δ hi el se line room safe far
  obtain ⟨z, mz, zr, bz, little⟩ := shorten m
  let b : ℋ (Ticket .interior .narrow) := ⟨i, i.t⟩
  change Ev (l = b.ruling) at el
  -- Time coverage.
  have widen (t : ℋ ℝ) (d : Ev (t ∈ Narrow.times s e z)) : Ev (t ∈ Narrow.times s e r) := by
    evt [d, zr] with d zr
    exact Icc_subset_Icc (by gcongr) (by gcongr) d
  have deep (t : ℋ ℝ) (d : Ev (t ∈ Narrow.times s e z)) :=
    p.time t (widen t d)
  have hour (t : ℋ ℝ) (d : Ev (t ∈ Narrow.times s e z)) : Hour b t := by
    obtain ⟨k, warm⟩ := deep t d
    refine ⟨hi, fun g => Bool.noConfusion g, fun _ => ⟨rfl, k⟩, ?_⟩
    change K.Mag 0 (b.d t) at warm
    dominance only [warm]
  -- Even clearance up to O(z) displacement from the axis at a given time.
  have spot (u t : ℋ ℝ) (d : Ev (t ∈ Narrow.times s e z)) (a : Ev (range u))
      (q : ℋ (X 4)) (g : Ev (q 0 = t)) (v : ordinary.Dom (q - b.axis (u, t)) z) :
      Clearance.Spot .interior .narrow b.a (Clearance.on b.i) q := by
    have g₀ : Scene b u t := (Flash.mk (hour t d) a).scene
    have n := v.trans bz
    refine p.spot q ?_ (g₀.neighbor q n).1 ?_ ?_
    · evrw [g]
      exact widen t d
    · exact fun y f => f.dom (g₀.lip (by vdom [f.cv.dom, n]) n).of_ordinary
    · evrw [g, el]
      have located := g₀.located (deep t d).2
      have near : ordinary.Dom (Task.narrow.place b.a q - b.ruling.pt t) z := by
        have lip := g₀.lip (r := b.axis (u, t)) n (by vdom)
        vdom [lip, v, located, Fleck.zero_iff.mp Tariff.narrow, mz.1]
      change Ev (dist (Task.narrow.place b.a q) (b.ruling.pt t) ≤ r)
      simp only [dist_eq_norm]
      dominance only [near, little, m.2]
  -- First use: full axis data.
  have c : Times b (Narrow.times s e z) := by
    refine ⟨⟨hi, fun _ => ?_⟩, hour, fun u t d a =>
      (spot u t d a (b.axis (u, t)) (Flash.mk (hour t d) a).scene.time ?_).toStage⟩
    · simp only [b, sub_self]; exact .zero
    · simp only [sub_self]; exact .zero
  -- Second use: placement on venue.
  have venue : Venue o b.site (Narrow.space s e z b.site) := by
    refine w.venue (c.readable fun q g => ?_)
    obtain ⟨d, dist⟩ := Ev.and_iff.mp g
    refine ⟨spot 0 _ d zero_range q (Ev.all rfl) ?_, hour _ d⟩
    have f : Flash b 0 (q 0) := c.flash zero_range d
    have v : ordinary.Dom (q - Ray.event (q 0) (b.site.ray 0 (q 0))) z := by
      simp only [sub_event]
      exact .cons .zero (by vdom +defeq [dist])
    vdom +defeq [v, mz.1, f.near_axis]
  refine ⟨z, b.site, mz, venue, c.deep rfl w.law, Ev.all ⟨rfl, rfl⟩, fun t d => (deep t d).2, ?_⟩
  intro t g
  evrw [el]
  have d : Ev (t ∈ Narrow.times s e z) := by
    evt [g, mz.2] with g p
    exact ⟨(sub_le_self _ p.le).trans g.1, g.2.trans (le_add_of_nonneg_right p.le)⟩
  exact (c.flash zero_range d).locate (deep t d).2

/-! ## Sectors

We get an internal menu of sites. For each sector use its tag,
choosing between the active site and an idle, non-dummy site.
The latter will have synthetic axis data (no motion claim), enough
to also feed a front construction. -/

namespace CastSite

variable {ζ w : ℋ ℝ} {c : ℋ Mild.Center}

/-- What gives `Sector.Live` together with the post's extra clearance.
Used for switching between active and synthetic witnesses: can pass across
eventual site equality before invoking the office procedure. -/
structure Assigned (j : Task) (ζ w : ℋ ℝ) (c : ℋ Mild.Center) (v : ℋ Site) : Prop extends
    Pass.Readable .interior j v (Sector.space ζ w c), TailAxis j v (Sector.times ζ c) where
  center : Ev (v.dummy = false ∧ v.a = c.time ∧ dist v.y c.y ≤ 3 * w)

attribute [local ev_congr] cv_congr_ev

omit [Season] in
lemma Assigned.congr {v u : ℋ Site} (a : Assigned j ζ w c v) (eq : Ev (u = v)) :
    Assigned j ζ w c u := by
  evrw [eq]
  exact a

/-- Axis for sectors seeing no tape: synthetic strip. -/
def paper (y : X 2) (u : ℝ) : Ray.Phase 3 :=
  (X.cons u y, X.cons (-1) 0)

def idle [Cur] (j : Task) (c : Mild.Center) : Site :=
  { (blank .interior j) with
    a := c.time
    dummy := false
    ν := j.N
    y := c.y
    ray := fun u _ => paper c.y u
    width := Pass.width .interior j c.time false }

omit [Epoch] [Season] in
lemma paper_contact (y : X 2) (u : ℝ) :
    (paper y u).2 ⬝ᵥ (deriv (paper y) u).1 = -1 := by
  have s : HasDerivAt (fun z => X.cons z y) (X.cons 1 0) u := by
    apply hasDerivAt_pi.mpr
    exact Fin.cases (hasDerivAt_id' _) fun _ => hasDerivAt_const _ _
  have d : HasDerivAt (paper y) (X.cons 1 0, 0) u := s.prodMk (hasDerivAt_const _ _)
  rw [d.deriv]
  simp [paper, dotProduct, Fin.sum_univ_succ]

omit [Epoch] [Season] in
lemma paper_smooth (y : X 2) : ContDiff ℝ ⊤ (paper y) :=
  (contDiff_pi.mpr (Fin.cases contDiff_id fun _ => contDiff_const)).prodMk contDiff_const

lemma angular_size (ok : Ev c.ok) : ordinary.Dom c.y 1 := by
  apply Season.good.weights.rho_dom_one.mp
  unfold Mild.Center.ok at ok
  evrw [ok]; exact .refl

lemma paper_sym (ok : Ev c.ok) (a : Ev (range u)) :
    ordinary.Sym ⊤ (paper c.y) u 1 1 := by
  have low : ordinary.Dom u 1 := by
    unfold range at a
    dominance only [a, Fleck.zero_iff.mp Tariff.narrow]
  refine (Gauge.Sym.pi ?_).prodMk (Gauge.Sym.const (by dominance only))
  refine Fin.cases (Gauge.Drift.id.sym low) fun i => ?_
  exact Gauge.Sym.const ((angular_size ok).coord i)

lemma idle_axis (j : Task) (ok : Ev c.ok) (T : ℋ (Set ℝ)) :
    TailAxis j (idle j c) T where
  smooth := .all fun _ _ _ _ =>
    (((paper_smooth _).of_le le_top).comp contDiff_fst).contDiffAt
  flow _ _ p := Bool.noConfusion p.exists.choose_spec
  contact _ _ _ _ := by
    change K.Negl ((paper _ _).2 ⬝ᵥ (deriv (paper _) _).1 + 1)
    simp only [paper_contact, neg_add_cancel]
    exact .zero
  high _ _ a _ := Level.high.sym (paper_sym ok a)
  ratio := ⟨.refl, .refl⟩
  dive u t a _ :=
    ⟨(paper_sym ok a).lower le_top, .all (by norm_num [idle, paper]),
      show ordinary.Dom _ (-1) from by dominance only⟩
  intercept u t _ _ := by
    change ∃ _, _ ∧ ordinary.Drift 1 (fun z => z - j.N / j.N * z) u _ _
    have e : Ev ((fun z => z - j.N / j.N * z) = fun _ => 0) := by
      evt [(bulk j).2] with p
      simp [p.ne']
    evrw [e]
    exact ⟨0, by dominance only, .const _⟩
  angular u t _ _ := by
    have z : Ev ((fun z => X.tail ((idle j c).ray z t).1 - (idle j c).y) = fun _ => 0) :=
      Ev.all (by intro; funext; simp [idle, paper])
    evrw [z]
    exact ⟨.const .zero, .const .zero⟩

def site [Cur] (j : Task) (c : Mild.Center) (i : Clearance.Tag) :=
  if i.active then (⟨i.lens, c.time⟩ : Ticket .interior j).site else idle j c

omit [Season] in
lemma sector_depth (t : ℋ ℝ) (h : Ev (t ∈ Sector.times ζ c)) : K.Modt (c.d t)⁻¹ := by
  have m := h.mono fun d => d.1
  unfold Mild.threshold at m
  dominance only [m]

/-- For active axes: depth/breadth separation lets them fit within
the post's extra clearance all the way up to the depth ceiling. -/
lemma fits {b : ℋ (Ticket .interior j)} (cl : Sector.Climate ζ w) (e : j.tail = true)
    (d : Ev (b.a = c.time)) (near : Ev (dist b.y c.y ≤ 3 * w))
    (h : Scene b u t) (ht : Ev (t ∈ Sector.times ζ c)) :
    Ev (b.axis (u, t) ∈ Sector.space ζ (5*w) c) := by
  refine Ev.and_iff.mpr ⟨?_, Ev.and_iff.mpr ⟨?_, ?_⟩⟩
  · evrw [h.time]
    exact ht
  · have z : ordinary.Dom (b.axis (u, t) 1) 1 := h.space.coord 0
    dominance +defeq only [z, rim_huge, Season.rim.widthPos, show (0 : ℝ) < 0.55 by norm_num]
  · have m : ordinary.Dom ((b.axis (u, t)).tail.tail - b.y)
        (b.d t ^ (0.67 : ℝ)) := (h.angular e .low).val
    simp only [Ticket.deep e] at m
    evrw [d] at m
    change ordinary.Dom _ (c.d t ^ (0.67 : ℝ)) at m
    have small : Ev (dist (b.axis (u, t)).tail.tail b.y ≤ w) := by
      simp only [dist_eq_norm]
      have pos : Ev (0 < c.d t) := Ev.all (Real.exp_pos _)
      dominance only [m, pos, cl.width.2, cl.small.dom, cv_zero_iff.mp (cl.deep 2),
        ht.mono fun d => d.2]
    evt [small, near, cl.width.2] with s n p
    exact (dist_triangle _ b.y _).trans ((add_le_add s n).trans (by linarith only [p]))

variable {i : ℋ Clearance.Tag} (p : Clearance.SectorPost j ζ w c i)
  (cl : Sector.Climate ζ w) (e : j.tail = true)

include p cl e

lemma off (ok : Ev c.ok) (dry : ¬ Ev (i.active = true)) :
    Assigned j ζ w c (idle j c) where
  label := bulk j
  scale := Ev.all (.inl rfl)
  width := Ev.all rfl
  crossing := by rintro rfl; contradiction
  permit q g := (p.spotlight q g).toPermit
  clear q g _ := Clearance.Spot.inactive (p.spotlight q g) dry (by simp [idle, blank])
  toTailAxis := idle_axis j ok _
  center := cl.width.2.mono fun d => ⟨rfl, rfl, by simp only [idle, dist_self]; positivity⟩

lemma active (law : Bearing.Alignment) (flag : Ev (i.active = true)) :
    Assigned j ζ w c (⟨i.lens, c.time⟩ : Ticket .interior j).site := by
  let b : ℋ (Ticket .interior j) := ⟨i.lens, c.time⟩
  obtain ⟨g, r, temp⟩ := p.active flag
  obtain ⟨ok, near⟩ := Ev.and_iff.mp g
  have hour (t : ℋ ℝ) (d : Ev (t ∈ Sector.times ζ c)) : Hour b t := by
    refine ⟨ok, by simp [e], fun _ => ⟨rfl, temp t d⟩, ?_⟩
    simp only [Ticket.deep e]
    exact sector_depth t d
  have k : Times b (Sector.times ζ c) :=
    ⟨⟨ok, fun _ => r⟩, hour, fun _ t d a =>
      p.extra _ (fits cl e (.all rfl) near (Flash.mk (hour t d) a).scene d)⟩
  refine ⟨k.readable ?_, k.deep e law, near.mono fun g => ⟨rfl, rfl, g⟩⟩
  intro q h
  refine ⟨?_, hour _ (h.mono fun d => d.1)⟩
  have eq : Ev (Clearance.on b.i = i) := by
    evt [flag] with g
    simp only [Clearance.on, b, ← g]
  evrw [eq]
  exact p.spotlight q h

lemma serve {o : Office .interior j} (k : Workshop o) (ok : Ev c.ok) :
    Sector.Live o ζ w c (site j c i) := by
  have a : Assigned j ζ w c (site j c i) := by
    by_cases g : Ev (i.active = true)
    · exact (active p cl e k.law g).congr (g.mono fun h => ite_eq_left h)
    · exact (off p cl e ok g).congr ((Ev.not_iff.mpr g).mono fun h => ite_eq_right h)
  refine ⟨k.venue a.toReadable, a.toTailAxis, a.center, fun q g => ?_⟩
  evrw [a.center.mono fun h => h.2.1]
  exact (p.extra q g).toPermit

end CastSite

/-! ## The full protocol -/

/-- For use in `OfficeAPI`. -/
lemma pass
    (assembly : ∀ R j, ∃ o : Office R j, Valid o)
    (law : Bearing.Alignment) (through : Pass.Through)
    (p : Clearance.Posts) :
    Openings := by
  have shop (R j) : ∃ o : Office R j, Valid o ∧ Workshop o := by
    obtain ⟨o, h⟩ := assembly R j
    exact ⟨o, h, law, through _ _ o h _ _⟩
  constructor
  · intro R j e
    obtain ⟨o, h, k⟩ := shop R j
    exact ⟨o, h, regular k p e⟩
  · obtain ⟨o, h, k⟩ := shop .interior .narrow
    exact ⟨o, h, narrowSites k p⟩
  · obtain ⟨ζ, w, cl, f⟩ := p.sector
    refine ⟨ζ, w, cl, fun j e => ?_⟩
    obtain ⟨o, h, k⟩ := shop .interior j
    obtain ⟨tag, t⟩ := f j e
    have d : j.tail = true := by rcases e with rfl | rfl <;> rfl
    exact ⟨o, h, fun c => CastSite.site j c (tag c), fun c ok =>
      CastSite.serve (t c ok) cl d k ok⟩

end Course

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front
