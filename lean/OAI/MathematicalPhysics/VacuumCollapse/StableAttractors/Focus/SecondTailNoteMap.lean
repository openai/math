module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondTailIncoming
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Velocity
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PoseAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.VelocityAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.MessageAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.JEq
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPull
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPullSmooth
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBoundary

/-!
# Notes of a chord (implementation, [V] K)

For Taylor calculations we factor the axis observations of the
singularity program through a **linear** finite-dimensional statistic
of each logbook entry at each spacetime point. At fixed point all
the nonlinearities then sit in ordinary smooth functions:

* The `Pitch`: tensor-metric and slot jets in aligned coordinates
  at a point on the axis. We also use it to compute a metric jet in
  the lab frame (at the event on the moving ray, via inverse
  tensor pullback of a polynomial representative). Now read off
  velocity defect (`error`) and root columns (`cols`).
* The `Note`: pitch plus finitely many linear observations of
  the profile (messages). Read off the pulled `cusp`.

Reading guide:

1. Chart operations. Time translation (`Shift`); dependence on
   jets (`jets_lab`: jet depends on metric jet and one higher slot jet).
2. Observation maps. Their smoothness (e.g., `Pitch.Ready.reg_error`);
   their agreement on actual fields (e.g., `Chord.Audible.error_eq`).
   Given the note, only data and column factors need absolute time
   (the former periodic in our application); we use relative time
   for the rest. Essential for uniformity.
3. Linear extension of pitch and note as `key` and `stamp`. For the
   metric we read the jet by smooth continuation from below/at the
   lower edge of the strip. Thus we even allow fields singular on
   or above the axis; see `Job.Acoustic.key_eq`.

This sets up all Taylor operations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false

@[expose] public section
noncomputable section

open ER Aug Tail Veil Set Filter Topology Cyl
open Source (Config Slots)
open scoped Accelerate

variable {c : Config}

/-! ## Chart operations -/

namespace Chord

variable (q : Chord c)

def pose (t : ℝ) := (q.slots t).pose

def phi := Source.chart q.pose
def psi := Source.unchart q.pose

def event (t : ℝ) := (q.pose t).event t

/-- Inverse pullback to lab coordinates. -/
def lab : TenF := pullTen q.psi q.metric

theorem ray (j : Job c) (t) : (q.play j).ray t = q.event t := by
  change q.phi _ = _
  simp [phi, Source.chart, event, Source.Pose.event, Source.Pose.center]

theorem lab_eq (y) :
    q.lab y = pullSym (jac q.psi y) (q.metric (q.psi y)) := pullTen_eq ..

@[simp] theorem event_time (t : ℝ) : q.event t 0 = t := by simp [event, Source.Pose.event]

variable {q}

theorem psi_event {t} (hv : (q.pose t).Valid) :
    q.psi (q.event t) = X.cons t focus := by
  simp [psi, Source.unchart, event, Source.Pose.event, Source.Pose.center, hv.back_fwd]

end Chord

/-! ### Covariance under time translation -/

section
variable {E F ι : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem tape_shift {f g : E → F} {x v : E} (n)
    (h : (fun z => g (z + v)) =ᶠ[𝓝 x] f) : tape n g (x + v) = tape n f x := by
  rw [← tape_congr h]
  exact funext fun w => (congrFun (pds_comp_add_right _ _ _) _).symm

theorem jac_shift {f g : Pt → Pt} {x v : Pt}
    (h : (fun z => g (z + v)) =ᶠ[𝓝 x] (fun z => f z + v)) :
    jac g (x + v) = jac f x := by
  rw [jac_eq, jac_eq, ← fderiv_comp_add_right, h.fderiv_eq, fderiv_add_const]
end

namespace Chord

/-- Agreement on an open time interval, up to translation; no
condition on profiles. -/
structure Shift (q r : Chord c) (d : ℝ) (I : Set ℝ) : Prop where
  isOpen : IsOpen I
  slots {t} : t ∈ I → r.slots (t+d) = q.slots t
  metric {x : Pt} : x 0 ∈ I → r.metric (x + X.cons d 0) = q.metric x

namespace Shift
variable {q r : Chord c} {d : ℝ} {I : Set ℝ}
    (h : Shift q r d I)
include h
local notation "u" => (X.cons d 0)

theorem eventually_mem {x : Pt} (hx : x 0 ∈ I) : ∀ᶠ y in 𝓝 x, y 0 ∈ I :=
  (continuous_apply (0 : Fin 4)).continuousAt.eventually (h.isOpen.mem_nhds hx)

theorem event {t} (ht : t ∈ I) : r.event (t+d) = q.event t + u := by
  simp [Chord.event, Source.Pose.event, pose, h.slots ht, ← X.cons_add]

variable {x : Pt}

theorem phi (hx : x 0 ∈ I) : r.phi (x+u) = q.phi x + u := by
  simp [Chord.phi, Source.chart, pose, h.slots hx, ← X.cons_add]

theorem psi (hx : x 0 ∈ I) : r.psi (x+u) = q.psi x + u := by
  simp [Chord.psi, Source.unchart, pose, h.slots hx, ← X.cons_add]

theorem jac_phi (hx : x 0 ∈ I) : jac r.phi (x+u) = jac q.phi x :=
  jac_shift ((h.eventually_mem hx).mono fun _ hy => h.phi hy)

theorem jac_psi (hx : x 0 ∈ I) : jac r.psi (x+u) = jac q.psi x :=
  jac_shift ((h.eventually_mem hx).mono fun _ hy => h.psi hy)

theorem lab (hx : x 0 ∈ I) : r.lab (x+u) = q.lab x := by
  have hy : q.psi x 0 ∈ I := by simpa [Chord.psi]
  rw [lab_eq, h.jac_psi hx, h.psi hx, h.metric hy, lab_eq]

theorem lab_tape (n) {t} (ht : t ∈ I) :
    tape n r.lab (r.event (t+d)) = tape n q.lab (q.event t) := by
  rw [h.event ht]; apply tape_shift
  exact (h.eventually_mem (by simpa)).mono fun _ hy => h.lab hy
end Shift

def translate (q : Chord c) (d : ℝ) : Chord c :=
  (fun x => q.metric (x + X.cons d 0), fun t => q.slots (t + d), q.profile)

theorem shift_translate (q : Chord c) (d) : Shift (q.translate d) q d univ :=
  ⟨isOpen_univ, fun _ => rfl, fun _ => rfl⟩
end Chord

/-! ### Finite jets -/

theorem jets_jac {f g : Pt → Pt} {x : Pt} {k : ℕ∞} (h : JEq x (k+1) f g) :
    JEq x k (jac f) (jac g) :=
  JEq.pi fun i => JEq.pi fun j => (h.pd j le_rfl).post (p := fun a => a i)
    (CAt.pi_iff.mp contDiffAt_id i)

private theorem jets_pre {f g : Pt → Pt} {x : Pt} {k : ℕ∞} (h : JEq x k f g)
    {A B : TenF} (ha : JEq (f x) k A B) :
    JEq x k (A ∘ f) (B ∘ g) :=
  (ha.pre h.left).trans (h.post ha.right)

namespace Chord
variable {q r : Chord c} {x : Pt} {k : ℕ∞}

theorem jets_chart (h : JEq (x 0) k q.slots r.slots) (hv : (q.pose (x 0)).Valid) :
    JEq x k q.phi r.phi ∧ JEq x k q.psi r.psi := by
  have ht : CAt k (fun x : Pt => x 0) x := CAt.pi_iff.mp contDiffAt_id 0
  have hz := (h.pre (p := fun x : Pt => x 0) ht).post (p := fun a => a.1.1) contDiffAt_fst.fst
  have hz' := hz.prodMk (JEq.refl X.contDiff_tail.contDiffAt)
  constructor
  · have ha := hz'.post ((hv.smooth_fwd (X.tail x)).lower le_top)
    exact ((JEq.refl ht).prodMk ha).post X.contDiff_cons.contDiffAt
  · have ha := hz'.post ((hv.smooth_back (X.tail x)).lower le_top)
    exact ((JEq.refl ht).prodMk ha).post X.contDiff_cons.contDiffAt

theorem jets_lab {t} (hs : JEq t (k+1) q.slots r.slots)
    (hg : JEq (X.cons t focus) k q.metric r.metric) (hv : (q.pose t).Valid) :
    JEq (q.event t) k q.lab r.lab := by
  have h := (jets_chart (x := q.event t) (q := q) (r := r) (k := k+1)
    (by simpa using hs) (by simpa using hv)).2
  rw [funext q.lab_eq, funext r.lab_eq]
  exact ((jets_jac h).prodMk (jets_pre (h.lower le_self_add)
    (psi_event hv ▸ hg))).post (p := fun z => pullSym z.1 z.2)
      ((CAt.pullSym contDiffAt_fst).clm_apply contDiffAt_snd)

end Chord

/-! ## Observation maps -/

/-- Ground conditions sufficient for these maps. -/
structure Job.Acoustic (j : Job c) : Prop where
  good : Source.Good c j.root.v
  pos : 0 < j.root.L
  data {s : Source.Pose c} (hv : s.Valid) (t : ℝ) :
    CAt ⊤ j.base.par.base.data (s.event t)
  dense (t) : X.cons t focus ∈ closure (interior (j.D.core ∩ j.D.punct))
  core_agrees (q : Chord c) :
    EqOn (q.under j).metric q.metric (j.D.core ∩ j.D.punct)

/-- The linear inputs for reading slots and metric at the axis. -/
abbrev Pitch (c : Config) :=
  Source.GTape c.arity × Tape Unit (Slots c) (c.arity+1)

namespace Pitch
open StableAttractors.Extensions

/-- Polynomial representative in times relative to evaluation. -/
def model (p : Pitch c) : Chord c :=
  (p.1.evalAt (X.cons 0 focus), p.2.evalAt 0, 0)

variable (p : Pitch c)

abbrev slots : Slots c := p.2.value

def dot : Slots c := p.2 ⟨[()], by simp⟩

/-- Chart Jacobian anywhere on that time slice. -/
def J (y : X 3) := jac p.model.phi (X.cons 0 y)

/-- Lab jet. -/
def lab := tape c.arity p.model.lab (p.slots.pose.event 0)

abbrev value := p.lab.value

def data (j : Job c) (t : ℝ) :=
  tape c.arity j.base.par.base.data (p.slots.pose.event t)

/-- Velocity defect read from pitch. -/
def error (j : Job c) (t : ℝ) :=
  p.dot - Source.velocityTape (p.data j t) p.lab j.root.v p.slots

/-- Open set of inputs for the observations. -/
def Ready : Prop := p.slots.Valid ∧ Temporal (unpack p.value)

/-! ### Regularity -/

theorem model_slots : p.model.slots 0 = p.slots := Tape.evalAt_self _ _

theorem reg_slots : CAt ⊤ slots p :=
  CAt.thenPost contDiffAt_snd (Tape.cAt_value _)

theorem reg_dot : CAt ⊤ dot p :=
  CAt.thenPost contDiffAt_snd (Tape.cAt_apply _ _)

theorem reg_model_slots (z) :
    CAt ⊤ (fun z : Pitch c × ℝ => z.1.model.slots z.2) z :=
  Tape.cAt_evalAt_family (p := z.1) contDiffAt_snd (contDiffAt_const (c := 0)) z.2

theorem reg_model_metric (z) :
    CAt ⊤ (fun z : Pitch c × Pt => z.1.model.metric z.2) z :=
  Tape.cAt_evalAt_family (p := z.1) contDiffAt_fst (contDiffAt_const (c := X.cons 0 focus)) z.2

variable {p}

-- Compute regularity via a joint chart and hence its Jacobian.

private theorem model_chart (hv : p.slots.Valid) {x : Pt} (ht : x 0 = 0) :
    CAt ⊤ (fun z => z.1.model.phi z.2) (p, x) ∧
    CAt ⊤ (fun z => z.1.model.psi z.2) (p, x) := by
  have hp : (p.model.pose (x 0)).Valid := by
    rw [ht, Chord.pose, model_slots]; exact hv
  have h : CAt ⊤ (fun z => z.2 0) (p, x) := CAt.pi_iff.mp contDiffAt_snd 0
  have hs := CAt.thenPost (contDiffAt_fst.prodMk h) (reg_model_slots _)
  have hi := hs.fst.fst.prodMk contDiffAt_snd.xtail
  exact ⟨h.xcons (CAt.thenPost hi (hp.smooth_fwd _)),
    h.xcons (CAt.thenPost hi (hp.smooth_back _))⟩

private theorem jac_joint {x : Pt} (f : Pitch c → Pt → Pt)
    (hf : CAt ⊤ (Function.uncurry f) (p, x)) :
    CAt ⊤ (fun z => jac (f z.1) z.2) (p, x) :=
  CAt.pi_iff.mpr fun i => CAt.pi_iff.mpr fun j => CAt.pi_iff.mp
    (hf.pds_joint [j] le_top) i

private theorem model_lab (hv : p.slots.Valid) {x : Pt} (ht : x 0 = 0) :
    CAt ⊤ (fun z => z.1.model.lab z.2) (p, x) := by
  have h := (model_chart hv ht).2
  have g := CAt.thenPost (contDiffAt_fst.prodMk h) (reg_model_metric _)
  simp only [Chord.lab_eq]
  exact (jac_joint (fun p => p.model.psi) h).pullSym.clm_apply g

private theorem reg_event (hv : p.slots.Valid) (t) :
    CAt ⊤ (fun z => z.1.slots.pose.event z.2) (p, t) := by
  have hs := (reg_slots p).comp (p, t) contDiffAt_fst
  exact contDiffAt_snd.xcons (CAt.thenPost (hs.fst.fst.prodMk contDiffAt_const)
    (Source.Pose.Valid.smooth_fwd hv focus))

theorem reg_lab (hv : p.slots.Valid) : CAt ⊤ lab p := by
  have e := CAt.thenPost (x := p) (contDiffAt_id.prodMk contDiffAt_const)
    (reg_event hv 0)
  refine CAt.thenPost (contDiffAt_id.prodMk e) <|
    CAt.tape_joint (h := fun p : Pitch c => p.model.lab) (model_lab hv ?_) c.arity le_top
  simp [Source.Pose.event]

theorem reg_value (hv : p.slots.Valid) :
    CAt ⊤ value p :=
  (reg_lab hv).thenPost (Tape.cAt_value _)

theorem reg_J (hv : p.slots.Valid) (y) :
    CAt ⊤ (fun z => z.1.J z.2) (p, y) := by
  have hx : CAt ⊤ (fun z => X.cons 0 z.2) (p, y) :=
    contDiffAt_const.xcons contDiffAt_snd
  exact CAt.thenPost (contDiffAt_fst.prodMk hx) (jac_joint (fun p => p.model.phi)
    (model_chart hv (by simp)).1)

theorem Ready.eventually (h : p.Ready) : ∀ᶠ q in 𝓝 p, q.Ready := by
  have he : ContinuousAt (fun p => unpack p.value) p :=
    unpackCLM.continuous.continuousAt.comp (reg_value h.1).continuousAt
  filter_upwards [(reg_slots p).fst.fst.continuousAt.eventually
    (Source.Pose.Valid.eventually h.1), he.eventually h.2.eventually] with q hq hq'
  exact ⟨hq, hq' (unpack_symm _)⟩

variable {j : Job c}

theorem reg_data (hv : p.slots.Valid) (hj : j.Acoustic) (t) :
    CAt ⊤ (fun z => z.1.data j z.2) (p, t) :=
  (reg_event hv t).thenPost ((hj.data hv t).tape _ le_top)

theorem Ready.reg_error (h : p.Ready) (hj : j.Acoustic) (t) :
    CAt ⊤ (fun z => z.1.error j z.2) (p, t) := by
  have g := (reg_lab (p := p) h.1).comp (p, t) contDiffAt_fst
  have s := (reg_slots p).comp (p, t) contDiffAt_fst
  exact ((reg_dot p).comp (p, t) contDiffAt_fst).sub (CAt.thenPost
    ((reg_data h.1 hj t).prodMk (g.prodMk (contDiffAt_const.prodMk s)))
    (Source.smooth_velocityTape _ hj.good h.2 h.1))
end Pitch

/-! ### Reading on actual fields -/

namespace Chord

/-- Pitch of a chord, from aligned jets. -/
def pitch (q : Chord c) (t : ℝ) : Pitch c :=
  (tape _ q.metric (X.cons t focus), tape _ q.slots t)

/-- Regularity at one time, for reading (and for linearity). -/
structure Tuned (q : Chord c) (t : ℝ) : Prop where
  metric : CAt c.arity q.metric (X.cons t focus)
  slots : CAt (c.arity+1) q.slots t

variable {q : Chord c} {t : ℝ}

theorem Shift.pitch {r : Chord c} {d : ℝ} {I : Set ℝ}
    (h : Shift q r d I) (ht : t ∈ I) :
    r.pitch (t+d) = q.pitch t := by
  have hx : X.cons t focus 0 ∈ I := by simpa
  have e : X.cons (t+d) focus = X.cons t focus + X.cons d 0 := by simp [← X.cons_add]
  rw [Chord.pitch, e]
  exact Prod.ext
    (tape_shift _ ((h.eventually_mem hx).mono (fun _ hy => h.metric hy)))
    (tape_shift _ (mem_of_superset (h.isOpen.mem_nhds ht) (fun _ hs => h.slots hs)))

namespace Tuned
variable (h : q.Tuned t)
include h

theorem reg_lab (hv : (q.pose t).Valid) :
    CAt c.arity q.lab (q.event t) :=
  (jets_lab (.refl h.slots) (.refl h.metric) hv).left

private theorem translated : Tuned (q.translate t) 0 := by
  constructor
  · exact CAt.thenPost (contDiffAt_id.add contDiffAt_const)
      (show CAt _ q.metric (X.cons 0 focus + X.cons t 0) by simpa [← X.cons_add] using h.metric)
  · exact CAt.thenPost (contDiffAt_id.add contDiffAt_const)
      (show CAt _ q.slots (0 + t) by simpa using h.slots)

omit h in
private theorem centered (h : q.Tuned 0) (hv : (q.pose 0).Valid) :
    (q.pitch 0).lab = tape _ q.lab (q.event 0) ∧
    ∀ y, (q.pitch 0).J y = jac q.phi (X.cons 0 y) := by
  let r := (q.pitch 0).model
  have hs : JEq 0 (c.arity+1) q.slots r.slots := by
    rw [← Nat.cast_succ]
    exact JEq.taylor (by simpa using h.slots)
  have hg : JEq _ c.arity q.metric r.metric := JEq.taylor h.metric
  constructor
  · exact (jets_lab hs hg hv).symm.tape le_rfl
  intro y
  have hj := (jets_chart (q := q) (r := r) (k := c.arity+1) (x := X.cons 0 y)
    (by simpa using hs) (by simpa using hv)).1
  exact (jets_jac hj).value.symm

-- Reduce to time zero by translation.

private theorem both (hv : (q.pose t).Valid) :
    (q.pitch t).lab = tape _ q.lab (q.event t) ∧
    ∀ y, (q.pitch t).J y = jac q.phi (X.cons t y) := by
  have hs := q.shift_translate t
  have ep := hs.pitch (mem_univ 0)
  rw [zero_add] at ep
  have hv' : ((q.translate t).pose 0).Valid := by
    change (q.pose (0+t)).Valid
    simpa
  obtain ⟨ha, hb⟩ := h.translated.centered hv'
  rw [ep]
  constructor
  · rw [ha, ← hs.lab_tape _ (mem_univ 0), zero_add]
  · intro y
    rw [hb, ← hs.jac_phi (mem_univ _), ← X.cons_add, zero_add, add_zero]

/-- Exact lab jet from pitch, despite the relative-time convention. -/
theorem pitch_lab (hv : (q.pose t).Valid) :
    (q.pitch t).lab = tape _ q.lab (q.event t) := (h.both hv).1

theorem pitch_J (hv : (q.pose t).Valid) (y) :
    (q.pitch t).J y = jac q.phi (X.cons t y) := (h.both hv).2 y

theorem pitch_value (hv : (q.pose t).Valid) :
    (q.pitch t).value = q.lab (q.event t) :=
  congrArg Tape.value (h.pitch_lab hv)

end Tuned

/-- Regular and in the domain of all observations, at one time. -/
structure Audible (q : Chord c) (t : ℝ) : Prop extends q.Tuned t where
  ready : (q.pitch t).Ready

namespace Audible
variable {j : Job c} (h : q.Audible t)
include h

theorem valid : (q.pose t).Valid := h.ready.1

theorem lab_use (hj : j.Acoustic) :
    Source.Usable c.arity j.base.par.base q.lab j.root.v t (q.slots t) := by
  have ht : Temporal (unpack (q.lab (q.event t))) := h.pitch_value h.valid ▸ h.ready.2
  exact ⟨hj.good, h.valid, ht, h.reg_lab h.valid, (hj.data h.valid t).lower le_top⟩

theorem error_eq (hj : j.Acoustic) :
    q.error j t = (q.pitch t).error j t := by
  change deriv q.slots t - Source.velocity j.base.par.base q.lab j.root.v t (q.slots t) = _
  rw [Source.velocity_eq (h.lab_use hj), Pitch.error, h.pitch_lab h.valid]
  rfl

end Audible
end Chord

/-! ### Cusp and column maps -/

namespace Pitch
variable {p : Pitch c}

def column (p : Pitch c) := Source.column p.value p.slots

theorem Ready.reg_column (h : p.Ready) : CAt ⊤ column p :=
  CAt.thenPost ((reg_value h.1).prodMk (reg_slots p)) (Source.smooth_column h.2 h.1)

/-- Root matrix applied to an input, before depth scaling and rotation. -/
def root (p : Pitch c) (w : X 2) : Ten ℝ :=
  pullSym (p.J focus) (∑ i, w i • p.column (Source.root c) i)

theorem Ready.reg_root (h : p.Ready) (w) :
    CAt ⊤ (fun p => p.root w) p := by
  have ha := CAt.thenPost (x := p) (contDiffAt_id.prodMk contDiffAt_const)
    (reg_J h.1 focus)
  have hg : CAt ⊤ (fun p => ∑ i, w i • p.column (Source.root c) i) p :=
    ContDiffAt.sum (fun i _ => contDiffAt_const.fun_smul
      (CAt.pi_iff.mp (CAt.pi_iff.mp h.reg_column (Source.root c)) i))
  exact ha.pullSym.clm_apply hg

/-- Root columns with scaling. -/
def cols (p : Pitch c) (j : Job c) (t : ℝ) (k : Fin 2) : Ten ℝ :=
  (Wedge.depth j.root.v 0 t ^ j.m) • p.root (Source.rot (2 * j.root.v.ω * t) (Pi.single k 1))

theorem Ready.reg_cols (h : p.Ready) (j : Job c) (t) :
    CAt ⊤ (fun p => p.cols j t) p :=
  CAt.pi_iff.mpr fun _ => contDiffAt_const.fun_smul (h.reg_root _)

end Pitch

theorem Chord.Tuned.pitch_cols {q : Chord c} {τ : ℝ}
    (h : q.Tuned τ) (hv : (q.pose τ).Valid) (j : Job c) (t) :
    (q.pitch τ).cols j t = fun k => Tail.raise (q.play j) τ t (Pi.single k 1) := by
  funext k
  simp only [Pitch.cols, Pitch.root, Pitch.column, Tail.raise,
    h.pitch_J hv, h.pitch_value hv, q.ray]
  rw [pullSym_apply]
  rfl

/-- All linear inputs at the point (`Chord.note` for regular chords). -/
abbrev Note (c : Config) := Pitch c × (Source.Node c → X 2)

namespace Chord

def sound (j : Job c) (x : Pt) (f : Source.Profile) (n : Source.Node c) :=
  Source.message c j.root.v j.root.L (fun _ => f) n.word (x 0) (X.tail x)

def note (q : Chord c) (j : Job c) (x : Pt) : Note c :=
  (q.pitch (x 0), sound j x q.profile)
end Chord

namespace Note

/-- Cusp in lab components. -/
def raw (n : Note c) (y : X 3) : Ten ℝ :=
  Source.cut y • (∑ i, ∑ j, n.2 i j • n.1.column i j)

theorem reg_raw {n : Note c} (h : n.1.Ready) (y) :
    CAt ⊤ (fun n => n.raw y) n := by
  have hs : CAt ⊤ Prod.snd n := contDiffAt_snd
  have hc := CAt.thenPost (x := n) contDiffAt_fst h.reg_column
  unfold raw
  exact contDiffAt_const.fun_smul (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    (CAt.pi_iff.mp (CAt.pi_iff.mp hs i) j).smul (CAt.pi_iff.mp (CAt.pi_iff.mp hc i) j))

/-- Pulled cusp read from the note. -/
def cusp (n : Note c) (y : X 3) : Ten ℝ :=
  pullSym (n.1.J y) (n.raw y)

theorem reg_cusp {n : Note c} (h : n.1.Ready) (y) :
    CAt ⊤ (fun n => n.cusp y) n := by
  have hJ := CAt.thenPost (x := n) (contDiffAt_fst.prodMk contDiffAt_const)
    (Pitch.reg_J (p := n.1) h.1 y)
  exact hJ.pullSym.clm_apply (reg_raw h y)
end Note

namespace Chord

theorem Tuned.note_cusp {q : Chord c} {x : Pt}
    (h : q.Tuned (x 0)) (hv : (q.pose (x 0)).Valid) (j : Job c) :
    (q.note j x).cusp (X.tail x) = q.cusp j x := by
  simp only [Note.cusp, Note.raw, note, Pitch.column, h.pitch_J hv, h.pitch_value hv,
    cusp, Play.cusp, q.ray]
  rw [X.cons_tail, pullSym_apply]
  rfl
end Chord

/-! ### Two transfer facts (for working with other plays) -/

/-- Near the event, the chart undoes even tensor pullback. -/
theorem Chord.Audible.undo {q : Chord c} {t : ℝ} (h : q.Audible t) :
    ∀ᶠ y in 𝓝 (q.event t), q.phi (q.psi y) = y ∧
      ∀ b, pullSym (jac q.psi y) (pullSym (jac q.phi (q.psi y)) b) = b := by
  have s : CAt 1 q.pose t := (h.slots.lower (by simp)).fst.fst
  have t₀ : Tendsto (fun y : Pt => y 0) (𝓝 (q.event t)) (𝓝 t) := by
    simpa using (continuous_apply 0).tendsto (q.event t)
  have hv := t₀.eventually (s.continuousAt.eventually h.valid.eventually)
  have e : q.phi ∘ q.psi =ᶠ[𝓝 (q.event t)] id := hv.mono fun _ v => Source.chart_unchart v
  filter_upwards [t₀.eventually (s.ev (by decide)), hv, e.eventuallyEq_nhds]
    with y sy vy ey
  have g : CAt 1 q.psi y := Source.unchart_reg sy vy
  have f : CAt 1 q.phi (q.psi y) :=
    Source.chart_reg (by simpa [Chord.psi] using sy) (by simpa [Chord.psi] using vy)
  refine ⟨ey.self_of_nhds, fun b => ?_⟩
  rw [← pullSym_mm, ← jac_comp f.diff1 g.diff1, jac_congr ey, jac_id, pullSym_one]

/-- Transfer usability along equality of metrics at the ray (as germs). -/
theorem use_congr {v : Rates} {g g' : TenF} {f : Frozen} {t : ℝ} {s : Source.Slots c}
    (h : Source.Usable c.arity f g v t s)
    (he : g' =ᶠ[𝓝 (s.pose.event t)] g) :
    Source.Usable c.arity f g' v t s ∧ Source.velocity f g' v t s = Source.velocity f g v t s := by
  have he' : Source.Usable c.arity f g' v t s :=
    ⟨h.good, h.valid, by unfold tensor; rw [he.self_of_nhds]; exact h.temporal,
      h.reg.congr_of_eventuallyEq he, h.data⟩
  exact ⟨he', by rw [Source.velocity_eq he', Source.velocity_eq h, tape_congr he]⟩

/-! ## Linear extension

The inputs are linear on regular fields. To accommodate chords that are
only regular below the strip (or even have junk values at the axis),
we can equally read the note from such fields, using agreement just in
the lower region. It's convenient to make this linear even for arbitrary
fields by the vector-space extension principle.
-/

section
variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- Linear map extending a relation, when such exists. -/
def extendGraph (R : E → F → Prop) : E →ₗ[ℝ] F :=
  Classical.epsilon fun L => ∀ x v, R x v → L x = v

-- Extend off the graph using choice of a complement.

theorem extendGraph_eq {R : E → F → Prop}
    (h0 : R 0 0)
    (ha : ∀ {x y v w}, R x v → R y w → R (x+y) (v+w))
    (hs : ∀ {x v}, R x v → ∀ t : ℝ, R (t • x) (t • v))
    (hu : ∀ {x v w}, R x v → R x w → v = w) :
    ∀ x v, R x v → extendGraph R x = v := by
  apply Classical.epsilon_spec (p := fun L : E →ₗ[ℝ] F => ∀ x v, R x v → L x = v)
  let D : Submodule ℝ E := {
    carrier := {x | ∃ v, R x v}
    zero_mem' := ⟨_, h0⟩
    add_mem' := fun ⟨_, h⟩ ⟨_, k⟩ => ⟨_, ha h k⟩
    smul_mem' := fun t _ ⟨_, h⟩ => ⟨_, hs h t⟩ }
  choose g hg using (fun x : D => (show ∃ v, R x v from x.property))
  let f : D →ₗ[ℝ] F := {
    toFun := g
    map_add' := fun x y => hu (hg _) (ha (hg x) (hg y))
    map_smul' := fun t x => hu (hg _) (hs (hg x) t) }
  obtain ⟨L, hL⟩ := f.exists_extend
  refine ⟨L, fun x v hx => ?_⟩
  let y : D := ⟨x, ⟨_, hx⟩⟩
  exact (DFunLike.congr_fun hL y).trans (hu (hg y) hx)
end

section
variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Read jet from below. -/
def readTape (n : ℕ) (s : Set E) (x : E) : (E → F) →ₗ[ℝ] Tape ι F n :=
  extendGraph fun f v => ∃ g, f =ᶠ[𝓝[s] x] g ∧ CAt n g x ∧ v = tape n g x

variable {n : ℕ} {s : Set E} {x : E} {f g : E → F}

theorem readTape_eq (hx : x ∈ closure (interior s)) (hg : CAt n g x)
    (he : f =ᶠ[𝓝[s] x] g) :
    readTape n s x f = tape n g x := by
  unfold readTape
  refine extendGraph_eq ?_ ?_ ?_ ?_ _ _ ⟨_, he, hg, rfl⟩
  · exact ⟨_, .rfl, contDiffAt_const, tape_zero.symm⟩
  · rintro f g _ _ ⟨a, e, ha, rfl⟩ ⟨b, k, hb, rfl⟩
    exact ⟨_, e.add k, ha.add hb, (tape_add ha hb).symm⟩
  · rintro f _ ⟨a, e, ha, rfl⟩ t
    exact ⟨_, e.const_smul t, ha.const_smul t,
      (tape_clm (t • ContinuousLinearMap.id ℝ F) ha).symm⟩
  · rintro f _ _ ⟨a, e, ha, rfl⟩ ⟨b, k, hb, rfl⟩
    refine (JEq.of_closure ha hb ?_).tape le_rfl
    exact thick_nhds hx (eventually_nhdsWithin_iff.mp (e.symm.trans k))

theorem readTape_congr (hx : x ∈ closure (interior s)) (he : f =ᶠ[𝓝[s] x] g) :
    readTape n s x f = readTape n s x g := by
  have hz : f - g =ᶠ[𝓝[s] x] 0 := he.mono fun _ h => sub_eq_zero.mpr h
  rw [← sub_eq_zero, ← map_sub, readTape_eq hx contDiffAt_const hz]
  exact tape_zero
end

namespace Chord

/-- Linear extension of profile messages. -/
def hear (j : Job c) (x : Pt) : Source.Profile →ₗ[ℝ] (Source.Node c → X 2) :=
  extendGraph fun f v => Source.Valid f ∧ v = sound j x f

theorem hear_eq {j : Job c} (hj : j.Acoustic) (x) {f} (hf : Source.Valid f) :
    hear j x f = sound j x f := by
  unfold hear
  refine extendGraph_eq ?_ ?_ ?_ ?_ _ _ ⟨hf, rfl⟩
  · exact ⟨.zero, funext (fun _ => Source.message_zero.symm)⟩
  · rintro f g _ _ ⟨hf, rfl⟩ ⟨hg, rfl⟩
    exact ⟨hf.add hg, funext fun _ => (Source.message_add hj.good hj.pos
      (hf.playlist.lower le_top) (hg.playlist.lower le_top)).symm⟩
  · rintro f _ ⟨hf, rfl⟩ t
    exact ⟨hf.smul t, funext fun _ => (Source.message_smul hj.good hj.pos
      (hf.playlist.lower le_top) t).symm⟩
  · rintro _ _ _ ⟨-, rfl⟩ ⟨-, rfl⟩
    rfl
end Chord

namespace Job

/-- Linear extension of pitch, reading from the lower region. -/
def key (j : Job c) (t : ℝ) : Chord c →ₗ[ℝ] Pitch c :=
  ((readTape c.arity (j.D.core ∩ j.D.punct) (X.cons t focus)).comp (LinearMap.fst ..)).prod
    ((readTape (c.arity+1) univ t).comp ((LinearMap.fst ..).comp (LinearMap.snd ..)))

/-- Linear extension of note. -/
def stamp (j : Job c) (x : Pt) : Chord c →ₗ[ℝ] Note c :=
  (j.key (x 0)).prod ((Chord.hear j x).comp ((LinearMap.snd ..).comp (LinearMap.snd ..)))

namespace Acoustic
variable {j : Job c} (h : Acoustic j) {x : Pt} {t : ℝ} {q r : Chord c}
include h

theorem key_eq (hr : r.Tuned t)
    (hg : q.metric =ᶠ[𝓝[j.D.core ∩ j.D.punct] (X.cons t focus)] r.metric)
    (hs : q.slots =ᶠ[𝓝 t] r.slots) :
    j.key t q = r.pitch t :=
  Prod.ext (readTape_eq (h.dense _) hr.metric hg)
    (readTape_eq (by simp) (by simpa using hr.slots) (by simpa using hs))

theorem key_pitch (hq : q.Tuned t) :
    j.key t q = q.pitch t :=
  h.key_eq hq .rfl .rfl

theorem stamp_note (hq : q.Tuned (x 0)) (hp : Source.Valid q.profile) :
    j.stamp x q = q.note j x :=
  Prod.ext (h.key_pitch hq) (Chord.hear_eq h _ hp)

/-- The replacement by the regular part is invisible, even on junk input. -/
theorem stamp_under :
    j.stamp x (q.under j) = j.stamp x q :=
  Prod.ext (Prod.ext
    (readTape_congr (h.dense _) (h.core_agrees q).eventuallyEq_nhdsWithin) rfl) rfl

end Acoustic
end Job

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
