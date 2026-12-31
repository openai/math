module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.TrimInput
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack -- internal
import Mathlib.Analysis.Calculus.Deriv.Prod -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Refit -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Cfg.Trim -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDivide -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.FJ -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTapeFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.VelocityAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcOnFiber

-- internal

/-!
# Strong alignment correction: running the job

Running the job of `Refit`: Pose, turn, finish voices.
Also shifts and linearized frame drive lift.

Results:
* `Dial.Armed.trim`, `smooth`, `fixed`
* `Cfg.Shift.trim`, `correction`, `slots`
* `spark`
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge

set_option autoImplicit false

open scoped Accelerate FastAdditive

noncomputable section

open StableAttractors.Extensions

open _root_.Filter Topology Set _root_.Function Source Cyl ER Gauge Ode

variable {c : Config}

/-! ## Running the job -/

-- begin internal

lemma Cfg.rem_trim_sub (x : Cfg c) (b : Rates) :
    (x.trim b).rem - x.rem = (x.correction b).rem :=
  add_sub_cancel_left x.rem _

namespace Wheel.Job

variable {P ι : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P ι] [Fintype ι]
variable (m : Job c P ι)
variable (x : ℋ (P → Cfg c)) (v : ℋ (P → ℝ → Voices c))

def wound : ℋ (P → Cfg c) := fun p ↦ x p + (x p).wind m.b
def trimmed : ℋ (P → Cfg c) := fun p ↦ (x p).trim m.b
def finalV : ℋ (P → ℝ → Voices c) := fun p ↦ (x p).voices m.b (m.f p)

namespace State
variable {m x v} (h : m.State x v)
include h

lemma ticket {i : ℕ} (he : m.PB i (m.err x)) : m.PB i (fun p ↦ (x p).ticket m.b) :=
  he.congr (h.live.mono fun _ _ l ↦ l.ticket_eq)

theorem frame_trim (he : m.PB 0 (m.err x)) :
    m.Upgrade x v (m.trimmed x) v 3 ∧
    m.Germ (fun p t ↦ m.err (m.trimmed x) p t = 0) := by
  let a : ℋ (P → ℝ → Frame c) := fun p t ↦ (-((x p).ticket m.b t).1, 0)
  have ha : m.PB 0 a := (h.ticket he).fst.neg.pair PB.zero
  have up : m.Upgrade x v (m.wound x) v 1 := h.tilt ha (by decide)
  have pose : m.Germ (fun p t ↦ (m.err (m.wound x) p t).1 = 0) :=
    ((h.tilt_pose (a := a) up.state).and h.live).mono fun _ _ ⟨e, l⟩ ↦
      e.trans (by dsimp [a, err]; rw [l.ticket_eq, add_neg_cancel])
  let d : ℋ (P → ℝ → ℝ) := fun p t ↦ -((m.wound x p).ticket m.b t).2
  have ew : m.PB 2 (m.err (m.wound x)) := by
    simpa using! (up.err h).add (he.up (by decide))
  have hd : m.PB 2 d := (up.state.ticket ew).snd.neg
  obtain ⟨u, e⟩ := up.state.turn hd (by decide) pose
  unfold trimmed
  simp only [Cfg.trim, Cfg.correction_eq, ← add_assoc]
  refine ⟨up.trans u (by decide), ?_⟩
  exact (e.and (pose.and up.state.live)).mono fun _ _ ⟨e, p, l⟩ ↦
    e.trans (Prod.ext (by simp [p]) (by simp [d, err, l.ticket_eq]))

/-- Install retarded voices. The difference solves an equation forced by minus residual. -/
theorem finish (he : m.PB 4 (m.res x v)) (hp : m.Germ fun p t ↦ m.err x p t = 0) :
    m.Upgrade x v x (m.finalV x) 4 ∧
    m.Germ (fun p t ↦
      let g := x p
      let s := g.slots m.b (m.f p)
      HasDerivAt s (Source.velocity (m.f p) g.lab m.b t (s t)) t) := by
  have dv := h.forcing.ret_eq h.sys h.stable
  have hd : m.PB 4 (fun p ↦ m.finalV x p - v p) := by
    apply he.snd.neg.solution h.sys h.stable ((h.forcing.ret h.sys h.stable).sub h.tune.snd)
    refine (dv.and (h.diff.and h.reads)).mono fun _ _ ⟨e, d, r⟩ ↦
      (e.sub d.hasDerivAt.snd).congr_deriv ?_
    simp only [res, Cfg.residual, Prod.snd_sub, map_sub]
    exact (show ∀ a b c d e : Voices _, e = d + b →
      a + d - c = a - b + -(c - e) from by rintro _ _ _ _ _ rfl; abel)
      _ _ _ _ _ (voiceVel_eq r)
  have u := h.voice hd (by decide)
  refine ⟨u, ((hp.and h.live).and (dv.and u.state.reads)).mono fun _ _ ⟨⟨p, l⟩, e, r⟩ ↦ ?_⟩
  exact (l.frame_D.congr_deriv (sub_eq_zero.mp p)).prodMk
    (e.congr_deriv ((add_comm ..).trans (voiceVel_eq r).symm))

theorem run (he : m.PB 0 (m.res x v)) :
    m.toDial.Trimmed m.b x m.f v m.σ ∧
    m.Upgrade x v (m.trimmed x) (m.finalV (m.trimmed x)) 4 := by
  have e : m.PB 0 (m.err x) := he.fst.congr (h.frame_error.mono fun _ _ e ↦ e.symm)
  obtain ⟨u, hp⟩ := h.frame_trim e
  have hn : m.PB 4 (m.res (m.trimmed x) v) := by
    simpa using! (u.res h).add (he.up (by decide))
  obtain ⟨u', ok⟩ := u.state.finish hn hp
  have both := u.trans u' (by decide)
  refine ⟨⟨both.state.primed, ok, ?_, ?_⟩, both⟩
  · exact (both.book.toFine.mono (m.spend_end (by decide))).toBd
  · intro z ht
    simpa only [trimmed, Cfg.rem_trim_sub] using!
      (both.rem.sym z ht).mono (m.spend_end (by decide))

end State
end Wheel.Job

-- end internal

namespace Dial.Armed

variable {P ι : Type} {d : Dial P ι} [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P ι]
    {b : Rates} {x : ℋ (P → Cfg c)} {f : ℋ (P → Frozen)} {v : ℋ (P → ℝ → Voices c)}
    [Fintype ι] {σ : ℋ ℝ}
    (h : d.Armed b x f v σ)

-- begin internal

def job : Wheel.Job c P ι :=
  { d with
    b := b
    f := f
    σ := σ
    pin := Ev (∀ t ≤ d.endTime, (x d.p).residual b (f d.p) (v d.p) t = 0)
    bonus := Ev (CAt ⊤ ((x d.p).trace (f d.p) (v d.p)) d.endTime)
    ok := h.ok
    good := h.good
    budget := h.limit
    tiny := h.tiny }

omit [Fintype ι] in
theorem state : h.job.State x v :=
  ⟨h.germ, ⟨⟨h.trace, id⟩, h.safe⟩, h.stable⟩

theorem start : h.job.PB 0 (h.job.res x v) := by
  refine ⟨⟨⟨h.state.residual.past, ?_⟩, h.state.residual.final⟩, id⟩
  simp only [Wheel.Job.spend_zero]
  exact h.residual

-- end internal

include h

/-- Retraction to exact frame and slot equations, paying changes against residual. -/
public theorem trim : d.Trimmed b x f v σ := /-impl-/
  (h.state.run h.start).1

/-- If trace smooth at final time, new slots and metric correction smooth there. -/
public theorem smooth
    (ht : Ev (CAt ⊤ ((x d.p).trace (f d.p) (v d.p)) d.endTime)) :
    Ev (CAt ⊤ (((x d.p).trim b).slots b (f d.p)) d.endTime ∧
      ∀ z : X 4, z 0 = d.endTime → CAt ⊤ ((x d.p).correction b).rem z) := /-impl-/ by
  have up := (h.state.run h.start).2
  evt [up.state.tune.final ht, up.rem.final ht] with f r
  exact ⟨f, fun z e ↦ by simpa only [Wheel.Job.trimmed, Cfg.rem_trim_sub] using! r z e⟩

/-- If already aligned (zero frame defect), correction vanishes at final time. -/
public theorem fixed :
    Ev ((x d.p).Aligned b →
      let y := (x d.p).correction b
      y.frame d.endTime = 0 ∧ ∀ z : X 4, z 0 = d.endTime → y.rem z = 0) := /-impl-/ by
  refine Ev.imp_iff.mpr fun hx ↦ ?_
  let m := { h.job with pin := True, tiny := Or.inr trivial }
  have hs : m.State x v := ⟨h.germ, ⟨⟨h.trace, id⟩, h.safe⟩, h.stable⟩
  have he : m.PB 0 (m.err x) := by
    have fine : m.Fine (m.res x v) (m.spend 0) := ⟨h.start.toBd, h.start.final⟩
    refine ⟨fine.fst.congr ?_, fun _ ↦ hx.mono (fun h t _ ↦ congrFun h t)⟩
    exact hs.frame_error.mono fun _ _ e ↦ e.symm
  obtain ⟨u, _⟩ := hs.frame_trim he
  evt [u.rem.fixed trivial, u.frame.fixed trivial] with r f
  refine ⟨?_, fun z e ↦ by simpa only [Wheel.Job.trimmed, Cfg.rem_trim_sub] using! r z e.le⟩
  exact (add_sub_cancel_left ((x d.p).frame d.endTime) _).symm.trans (f _ le_rfl)

end Dial.Armed

/-! ## Configuration shifts on open past -/

namespace Cfg

variable {T d : ℝ} {x y : Cfg c} {f g : Frozen}

-- begin internal

namespace Shift
variable (h : Shift T d x y) (b : Rates)
include h

lemma pose {t} (ht : t < T) : (y.pose (t+d)) = x.pose t :=
  congrArg Prod.fst (h.frame t ht)

lemma lab (z) (ht : z 0 < T) : y.lab (z + X.cons d 0) = x.lab z := by
  have e : y.back (z + X.cons d 0) = x.back z + X.cons d 0 := by
    simp [Cfg.back, unchart, h.pose ht, ← X.cons_add]
  unfold Cfg.lab
  rw [comp_apply, e, h.rem (x.back z) ht]
  rfl

lemma event {t} (ht : t < T) : (y.pose (t+d)).event (t+d) = (x.pose t).event t + X.cons d 0 := by
  simp [h.pose ht, Pose.event, ← X.cons_add]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a r : X 4 → E}

omit h [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma translation (e : ∀ z, z 0 < T → r (z + X.cons d 0) = a z) {t} (ht : t < T) :
    (fun z ↦ r (z + X.cons d 0)) =ᶠ[𝓝 ((x.pose t).event t)] a :=
  ((continuous_apply (0 : Fin 4)).continuousAt.eventually (gt_mem_nhds ht)).mono e

lemma reg {k t} (ht : t < T) (e : ∀ z, z 0 < T → r (z + X.cons d 0) = a z)
    (ha : CAt k a ((x.pose t).event t)) : CAt k r ((y.pose (t+d)).event (t+d)) := by
  let w := (y.pose (t+d)).event (t+d)
  have hw : w - X.cons d 0 = (x.pose t).event t := sub_eq_iff_eq_add.mpr (h.event ht)
  have co : CAt k (· - X.cons d 0) w := contDiffAt_id.sub contDiffAt_const
  have hr := ha.congr (translation e ht)
  rw [← hw] at hr
  simpa using co.thenPost hr

lemma tape_event (e : ∀ z, z 0 < T → r (z + X.cons d 0) = a z)
    (n : ℕ) {t} (ht : t < T) :
    tape n r ((y.pose (t+d)).event (t+d)) = tape n a ((x.pose t).event t) := by
  rw [h.event ht]
  funext w
  exact (congrFun (pds_comp_add_right w r _) _).symm.trans
    (pds_congr _ (translation e ht))

lemma lens {t} (ht : t < T) : y.lens (t+d) = x.lens t :=
  Prod.ext (h.pose ht) (h.tape_event h.lab _ ht)

lemma ticket {t} (ht : t < T) : y.ticket b (t+d) = x.ticket b t := by
  have e : deriv y.frame (t+d) = deriv x.frame t := by
    rw [← deriv_comp_add_const]
    exact EventuallyEq.deriv_eq ((gt_mem_nhds ht).mono h.frame)
  unfold Cfg.ticket
  rw [e, h.frame t ht, h.tape_event (a := tensor x.lab) _ _ ht]
  exact (fun z hz ↦ congrArg _ (h.lab z hz))

lemma add {x' y'} (h' : Shift T d x' y') : Shift T d (x+x') (y+y') :=
  ⟨fun z hz ↦ congrArg₂ (· + ·) (h.frame z hz) (h'.frame z hz),
    fun z hz ↦ congrArg₂ (· + ·) (h.rem z hz) (h'.rem z hz)⟩

lemma tilt {a a'} (e : ∀ t < T, a' (t+d) = a t) : Shift T d (x.tilt b a) (y.tilt b a') := by
  constructor
  · intro t ht; simp [Cfg.tilt, Cfg.delta, Cfg.frame, e t ht, h.lens ht]
  · intro z hz; simp [Cfg.tilt, Cfg.delta, Cfg.rem, e _ hz, h.lens hz]

lemma spin : Shift T d (x.fixSpin b) (y.fixSpin b) := by
  unfold fixSpin turn skewSolve
  refine h.tilt _ fun t ht ↦ Prod.ext rfl (ret_shift ?_ _ ht)
  intro s hs
  refine ⟨rfl, ?_⟩
  simp [marker, h.lens hs, h.ticket b hs]

end Shift

-- end internal

public theorem Shift.correction (h : Shift T d x y) (b : Rates) :
    Shift T d (x.correction b) (y.correction b) := /-impl-/ by
  have w : Shift T d (x.wind b) (y.wind b) :=
    h.tilt _ fun t ht ↦ by rw [h.ticket b ht]
  rw [correction_eq, correction_eq]
  exact w.add ((h.add w).spin b)

public theorem Shift.trim (h : Shift T d x y) (b : Rates) :
    Shift T d (x.trim b) (y.trim b) := /-impl-/
  h.add (h.correction b)

public theorem slots_shift {b : Rates}
    (hx : ∀ t < T, x.Reads b f t) (hy : ∀ t < T, y.Reads b g (t + d))
    (ht : ∀ t < T, y.trace g 0 (t + d) = x.trace f 0 t) :
    ∀ t < T, y.slots b g (t + d) = x.slots b f t := /-impl-/ by
  intro t h
  have e s (hs : s < T) : y.rhs b g (s+d) = x.rhs b f s := by
    rw [Trace.rhs (hy s hs), Trace.rhs (hx s hs), ht s hs]
  exact Prod.ext (congrArg (fun z ↦ z.1.1) (ht t h))
    (ret_shift (fun s hs ↦ ⟨congrArg (fun f ↦ fderiv ℝ f 0) (e s hs), congrFun (e s hs) 0⟩) t h)

public theorem Shift.slots {b : Rates} (h : Shift T d x y)
    (hg : ∀ z : X 4, z 0 < T → g.data (z + X.cons d 0) = f.data z)
    (hx : ∀ t < T, x.Reads b f t) :
    ∀ t < T, y.slots b g (t + d) = x.slots b f t := /-impl-/ by
  apply slots_shift hx
  · intro t ht
    have r : Usable c.arity f x.lab b t (x.tune 0 t) := hx t ht
    refine ⟨r.good, ?_, ?_, h.reg ht h.lab r.reg, h.reg ht hg r.data⟩
    · change (y.pose (t+d)).Valid
      rw [h.pose ht]; exact r.valid
    · change Temporal (unpack (y.lab ((y.pose (t+d)).event (t+d))))
      rw [h.event ht, h.lab _ ht]; exact r.temporal
  · exact fun t ht ↦ Prod.ext (Prod.ext (h.frame t ht) rfl)
      (Prod.ext (h.tape_event h.lab _ ht) (h.tape_event hg _ ht))

end Cfg

-- begin internal

/-!
## Lift a frame drive

First build two independent corrections on a *constant* exact base,
such that the sum of their frame errors is a prescribed signal. Then
differentiate through zero signal, to get a linearized lift.
-/

namespace Cfg

variable (x : Cfg c) (b : Rates) (a : ℝ → Frame c)

/-- Solve for pose defect change from target error. -/
def kickInput (t : ℝ) : Frame c := (-(x.pose t).unaction (a t).1, 0)

/-- First correction. -/
def kick := x.tilt b (x.kickInput a)

/-- For second correction: angle defect change required for sum. -/
def tailSignal (t : ℝ) := -(a t).2 - (Cfg.defect (x + x.kick b a) b t).2

/-- Second correction, again on original base. -/
def kickSpin := x.turn b (x.tailSignal b a)

end Cfg

namespace Wheel.Job

variable {P ι : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P ι] [Fintype ι]
variable (m : Job c P ι)
variable (x : ℋ (P → Cfg c)) (v : ℋ (P → ℝ → Voices c))
variable (a : ℋ (P → ℝ → Frame c))

abbrev kicked : ℋ (P → Cfg c) :=
  fun p ↦ x p + (x p).kick m.b (a p)

abbrev kickedSpin : ℋ (P → Cfg c) :=
  fun p ↦ x p + (x p).kickSpin m.b (a p)

variable {m x v a}

lemma kicks_pointwise {x : Cfg c} {b : Rates} {a : ℝ → Frame c} {t : ℝ}
    (hx : x.Live b t) (he : x.defect b t = 0) :
    let y := x + x.kick b a
    let z := x + x.kickSpin b a
    y.Live b t → z.Live b t →
    z.defect b t = x.defect b t + (0, x.tailSignal b a t) →
    y.error b t + z.error b t = a t := by
  intro y z hy hz eq
  have py : y.pose = x.pose := Cfg.pose_add_tilt
  have pz : z.pose = x.pose := Cfg.pose_add_tilt
  have d : (y.defect b t).1 = - (x.pose t).unaction (a t).1 :=
    (hx.defect_tilt hy).trans (by rw [he, Prod.fst_zero, zero_add]; rfl)
  rw [he, zero_add] at eq
  rw [hy.error_eq, hz.error_eq, eq]
  apply Prod.ext
  · change (y.pose t).action (-(y.defect b t).1) + (z.pose t).action (-0) = _
    rw [d, neg_neg, py, pz, hx.valid.action_unaction, neg_zero,
      ← hx.valid.iso_apply, map_zero, add_zero]
  · change -(y.defect b t).2 + -(-(a t).2 - (y.defect b t).2) = _
    ring

theorem State.kicks (h : m.State x v) (hp : m.Germ fun p t ↦ m.err x p t = 0)
    (ha : m.PB 0 a) :
    m.Upgrade x v (m.kicked x a) v 1 ∧
    m.Upgrade x v (m.kickedSpin x a) v 3 ∧
    m.Germ fun p t ↦
      (m.kicked x a p).error m.b t + (m.kickedSpin x a p).error m.b t = a p t := by
  have hk : m.PB 0 (fun p ↦ (x p).kickInput (a p)) := by
    have sec := h.lens.map Lens.open_valid (φ := Prod.fst)
      (fun _ _ ↦ contDiffAt_fst) (T := {z | z.Valid}) (fun _ h ↦ h.1)
    obtain ⟨hb, hf, d⟩ := with_signal sec Pose.isOpen_valid ha.fst (by decide)
    refine PB.pair (PB.neg ?_) PB.zero
    apply (hb.compare hf (Pose.isOpen_valid.prod isOpen_univ) d
      (φ := uncurry Pose.unaction) (fun _ h ↦ h.1.smooth_unaction _)).congr
    refine h.live.mono fun p t l ↦ (sub_eq_self.mpr ?_).symm
    change ((x p).pose t).unaction 0 = 0
    rw [← l.valid.iso_symm_apply, map_zero]
  have u := h.tilt hk (by decide)
  have hd : m.PB 2 (fun p ↦ (x p).tailSignal m.b (a p)) := by
    refine (ha.snd.neg.up (by decide)).sub ((u.err h).snd.congr ?_)
    refine hp.mono fun _ _ p ↦ ?_
    rw [Pi.sub_apply, p, sub_zero]; rfl
  obtain ⟨u', eff⟩ := h.turn hd (by decide) (hp.mono fun _ _ p ↦ congrArg Prod.fst p)
  refine ⟨u, u', ?_⟩
  exact ((h.live.and hp).and ((u.state.live.and u'.state.live).and eff)).mono
    fun _ _ ⟨⟨l, p⟩, ⟨i, j⟩, e⟩ ↦ kicks_pointwise l p i j e

end Wheel.Job

/-! ### Differentiating the response -/

namespace Cfg
open scoped EO

/-- Joint regularity needed on test path and corrections. -/
structure Walk (u : ℝ → Cfg c) (t : ℝ) : Prop where
  frame : CAt c.arity (uncurry fun s ↦ (u s).frame) (0, t)
  rem : CAt c.arity (uncurry fun s ↦ (u s).rem) (0, X.cons t focus)

structure KickPath (k : ℝ → Cfg c) (t : ℝ) : Prop extends Walk k t where
  zero : k 0 = 0

/-- Frame error is differentiable along sufficiently regular plots. -/
lemma error_diff {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {x : P → Cfg c} {p : P} {t : ℝ} {b : Rates}
    (h : (x p).Live b t)
    (hf : CAt ((c.N:ℕ∞)+3) (uncurry fun s ↦ (x s).frame) (p, t))
    (hr : CAt ((c.N:ℕ∞)+3) (uncurry fun s ↦ (x s).rem) (p, X.cons t focus)) :
    DifferentiableAt ℝ (fun s ↦ (x s).error b t) p := by
  let z := fun s ↦ ((x s).pose t).event t
  have tm : CAt ((c.N:ℕ∞)+3) (fun q ↦ q.2 0) (p, z p) := by unfold CAt; fun_prop
  have back : CAt ((c.N:ℕ∞)+3) (uncurry fun s ↦ (x s).back) (p, z p) :=
    tm.xcons (CAt.thenPost
      ((CAt.thenPost (contDiffAt_fst.prodMk tm) hf).fst.prodMk contDiffAt_snd.xtail)
      ((h.valid.smooth_back _).lower le_top))
  have eq : (x p).back (z p) = _ := unchart_chart (z := (x p).pose)
    (x := X.cons t focus) h.valid
  rw [← eq] at hr
  have lab := CAt.thenPost (contDiffAt_fst.prodMk back) hr
  have plot : FJ.Plot ((c.N:ℕ∞)+3) (fun s ↦ (x s).frame t)
      (fun s ↦ tensor (x s).lab) (fun _ ↦ t) p :=
    ⟨hf.left, h.valid, contDiffAt_const, CAt.unpack lab, h.temporal⟩
  have room : (1:ℕ∞)+c.N+1+1 ≤ c.N+3 := by enat_omega
  exact ((plot.lower (le_self_add.trans room)).error
    (hf.pds_joint [()] room).left contDiffAt_const).diff1

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def slash (f : ℝ → E → F) (s : ℝ) (x : E) :=
  slopeAt (uncurry f) (0, x) (1, 0) s

variable [CompleteSpace F] {u k l : ℝ → E → F} {x : E} {n m : ℕ∞}

lemma box_reg (h : n+1 ≤ m)
    (hu : CAt m (uncurry u) (0, x)) (hk : CAt m (uncurry k) (0, x))
    (hl : CAt m (uncurry l) (0, x)) :
    CAt n (fun q ↦ u q.1.1 q.2 +
      (q.1.2.1 • slash k (q.1.2.1 - q.1.1) q.2 + q.1.2.2 • slash l (q.1.2.2 - q.1.1) q.2))
      ((0 : ℝ × ℝ × ℝ), x) := by
  let p := ((0 : ℝ × ℝ × ℝ), x)
  have a := CAt.thenPost (x := p) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
    (hu.lower (show n ≤ m by enat_omega))
  have one {k : ℝ → E → F} (hk : CAt m (uncurry k) (0, x)) {s}
      (hs : CAt n s p) (hs0 : s p = (0:ℝ)) :
      CAt n (fun q ↦ s q • slash k (s q - q.1.1) q.2) p :=
    hs.smul (contDiffAt_slopeAt (contDiffAt_const.prodMk contDiffAt_snd)
      contDiffAt_const (hs.sub contDiffAt_fst.fst) (hk.lower h)
      (by rw [hs0]; simpa [p, CAt] using hk.lower h))
  exact a.add ((one hk contDiffAt_fst.snd.fst rfl).add (one hl contDiffAt_fst.snd.snd rfl))
end

/-- Divide a through-zero correction path by its parameter,
using joint derivative at zero. -/
def slashP (k : ℝ → Cfg c) (s : ℝ) : Cfg c :=
  (slash (fun r ↦ (k r).frame) s, slash (fun r ↦ (k r).rem) s)

lemma smul_slashP {k : ℝ → Cfg c} (h : k 0 = 0) (s : ℝ) : s • slashP k s = k s := by
  apply Prod.ext <;> funext t <;>
    simp [slashP, slash, smul_slopeAt, uncurry, h, frame, rem]

lemma three {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : P → E} (hf : DifferentiableAt ℝ f 0)
    (a b c : P) {e : E}
    (he : ∀ᶠ s in 𝓝 (0:ℝ), f (s • a) + f (s • b) + f (s • c) = s • e) :
    HasDerivAt (fun s : ℝ ↦ f (s • (a+b+c))) e 0 := by
  have d (p : P) : HasDerivAt (fun s : ℝ ↦ f (s • p)) (fderiv ℝ f 0 p) 0 := by
    simpa using hf.along_line p
  apply (d _).congr_deriv
  rw [map_add, map_add]
  apply (((d a).add (d b)).add (d c)).unique
  exact HasDerivAt.congr_of_eventuallyEq
    (by simpa using hasDerivAt_affine 0 e 0) he

/-- Add two path responses. Use a single 3D plot: the first axis is
the clean path, other axes the two kick paths, diagonal the desired
linear variation added to the clean path. -/
theorem two_kicks {b : Rates} {x : Cfg c} {t : ℝ}
    {k l u : ℝ → Cfg c} {e : Frame c}
    (hx : x.Live b t) (hk : KickPath k t) (hl : KickPath l t)
    (he : ∀ᶠ s in 𝓝 (0:ℝ), error (x + k s) b t + error (x + l s) b t = s • e)
    (hu : Walk u t) (hu0 : u 0 = x) (hex : ∀ᶠ s in 𝓝 (0:ℝ), (u s).error b t = 0) :
    HasDerivAt (fun s ↦ error (u s + s • (slashP k 0 + slashP l 0)) b t) e 0 := by
  let plot (p : ℝ × ℝ × ℝ) :=
    u p.1 + (p.2.1 • slashP k (p.2.1 - p.1) + p.2.2 • slashP l (p.2.2 - p.1))
  have h0 : (plot 0).Live b t := by simpa [plot, hu0]
  have d : DifferentiableAt ℝ (fun p ↦ error (plot p) b t) 0 := by
    have := hx.room
    have le' : (c.N : ℕ∞)+3+1 ≤ c.arity := by enat_omega
    exact error_diff h0 (box_reg le' hu.frame hk.frame hl.frame)
      (box_reg le' hu.rem hk.rem hl.rem)
  have hd := three d (0, 1, 0) (0, 0, 1) (1, 0, 0) (e := e) (by
    filter_upwards [he, hex] with s he hex
    simpa [plot, smul_slashP hk.zero, smul_slashP hl.zero, hk.zero, hl.zero, hu0, hex] using he)
  simpa [plot, smul_add] using hd

end Cfg

/-! ### Spark from two paths -/

namespace Wheel
open Cfg

variable (G : Gauge) (R : ℋ ℝ) (w : ℋ (ℝ → ℝ))

structure Path (p : ℋ (ℝ → Cfg c)) : Prop where
  frame (t : ℋ ℝ) : G.Sym ⊤ (uncurry fun s ↦ (p s).frame) (0, t)
    (Sum.elim (fun _ ↦ w t) (fun _ ↦ R)) 1
  rem (z : ℋ (X 4)) : G.Sym ⊤ (uncurry fun s ↦ (p s).rem) (0, z)
    (Sum.elim (fun _ ↦ w (z 0)) (fun _ ↦ R)) 1
  zero : Ev (p 0 = 0)
  pose : Ev (∀ s, (p s).pose = 0)

variable {G R w}

theorem Path.reg {p : ℋ (ℝ → Cfg c)} (h : Path G R w p) : Ev (∀ t, Cfg.KickPath p t) := by
  refine Ev.forall_iff.mpr fun t ↦ ?_
  evt [(h.frame t).uc c.arity le_top, (h.rem (X.cons t focus)).uc c.arity le_top,
    h.zero] with f r z
  exact ⟨⟨f, r⟩, z⟩

lemma slope_sym {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : ℋ (ℝ → E → F)} {x : ℋ E} {t : ℋ ℝ}
    (h : G.Sym ⊤ (uncurry u) (0, x) (Sum.elim (fun _ ↦ w t) (fun _ ↦ R)) 1) :
    G.Sym ⊤ (fun y ↦ slash u 0 y) x (fun _ ↦ R) (w t) := by
  simp only [slash, slopeAt_zero]
  simpa using! (h.pd (l := ⊤) (.inl ()) le_top).onFiber (m := ⊤)

lemma Path.pose_slashP {p : ℋ (ℝ → Cfg c)} (h : Path G R w p) : Ev ((slashP p 0).pose = 0) := by
  suffices Ev (∀ t, (slashP p 0).pose t = 0) from this.mono fun h ↦ funext h
  refine Ev.forall_iff.mpr fun t ↦ ?_
  evt [(h.frame t).uc 1 le_top, h.pose] with f e
  have h : HasDerivAt (fun s ↦ (p s).pose t) ((slashP p 0).pose t) 0 := by
    simp only [Cfg.pose, Cfg.frame, slashP, slash, slopeAt_zero]
    exact (f.diff (by simp)).along_left.fst
  rw [show (fun s ↦ (p s).pose t) = fun _ ↦ 0 from funext fun s ↦ congrFun (e s) t] at h
  exact h.unique (hasDerivAt_const ..)

theorem Path.spark {b : Rates} {x : ℋ (Cfg c)} {e : ℋ (ℝ → Frame c)} {k l : ℋ (ℝ → Cfg c)}
    (hk : Path G R w k) (hl : Path G R w l)
    (eff : Ev (∀ t, x.Live b t ∧ ∀ᶠ s in 𝓝 (0:ℝ),
      error (x + k s) b t + error (x + l s) b t = s • e t)) :
    Spark G R w b x e (slashP k 0 + slashP l 0) := by
  refine ⟨?_, fun t ↦ (slope_sym (hk.frame t)).add (slope_sym (hl.frame t)),
    fun z ↦ (slope_sym (hk.rem z)).add (slope_sym (hl.rem z)), ?_⟩
  · evt [hk.pose_slashP, hl.pose_slashP] with a b
    change (slashP k 0).pose + (slashP l 0).pose = 0
    rw [a, b, add_zero]
  · evt [hk.reg, hl.reg, eff] with hk' hl' h
    exact fun t u hu0 hf hg hex ↦ Cfg.two_kicks
      (h t).1 (hk' t) (hl' t) (h t).2 ⟨hf, hg⟩ hu0 hex

end Wheel

open Wheel

-- end internal

/-- Lifting an arbitrary small frame drive at first order (ECouple). -/
public theorem spark
    {G : Gauge} {R σ : ℋ ℝ} {w : ℋ (ℝ → ℝ)}
    {b : Rates} {x : ℋ (Cfg c)} {e : ℋ (ℝ → Source.Frame c)}
    {f : ℋ Frozen} {v : ℋ (ℝ → Source.Voices c)}
    (hl : G.Dom (σ * R ^ c.W) 1) (ha : Ev (x.Aligned b))
    (hb : ∀ T : ℋ ℝ, (sparkDial G R w T).Primed b
      (fun _ ↦ x) (fun _ ↦ f) (fun _ ↦ v))
    (hd : ∀ T : ℋ ℝ, (sparkDial G R w T).Bd (fun s t ↦ s • e t) σ) :
    ∃ z : ℋ (Cfg c), Spark G R w b x e z := /-impl-/ by
  let k : ℋ (ℝ → Cfg c) := fun s ↦ x.kick b fun t ↦ s • e t
  let l : ℋ (ℝ → Cfg c) := fun s ↦ x.kickSpin b fun t ↦ s • e t
  -- Run pinned jobs for every end time (same formulas k, l).
  let job (T : ℋ ℝ) : Job c ℝ Unit :=
    { sparkDial G R w T with
      b := b
      f := fun _ ↦ f
      σ := σ
      pin := True
      bonus := False
      ok := (hb T).ok
      good := (hb T).good
      budget := hl
      tiny := Or.inr trivial }
  have hs (T) : (job T).State (fun _ ↦ x) (fun _ ↦ v) :=
    ⟨(hb T).germ, ⟨⟨(hb T).trace, False.elim⟩, (hb T).safe⟩, (hb T).stable⟩
  have hd (T) : (job T).PB 0 (fun s t ↦ s • e t) := by
    refine ⟨?_, fun _ ↦ Ev.all fun _ _ ↦ zero_smul _ _⟩
    simp only [Job.spend_zero]
    exact ⟨hd T, False.elim⟩
  have both (T) := (hs T).kicks
    (ha.mono fun h ↦ Eventually.of_forall fun _ _ _ ↦ congrFun h _) (hd T)
  -- Upgrade at every end time gives a Path.
  have mkPath {p : ℋ (ℝ → Cfg c)} {i : ℕ}
      (h : ∀ T, (job T).Upgrade (fun _ ↦ x) (fun _ ↦ v)
        (fun s ↦ x + p s) (fun _ ↦ v) i)
      (hi : i ≤ 50) (hp : Ev (∀ s, (p s).pose = 0)) :
      Wheel.Path G R w p := by
    have f T : (job T).PB i (fun s ↦ (p s).frame) := by
      simpa [Cfg.frame] using (h T).frame
    have r T : (job T).Patched i (fun s ↦ (p s).rem) := by
      simpa [Cfg.rem] using (h T).rem
    refine ⟨fun t ↦ ((f t).ok hi).sym t (Ev.all le_rfl),
      fun z ↦ ((r (z 0)).sym z (Ev.all le_rfl)).mono ((job _).spend_ok hi), ?_, hp⟩
    have a : Ev (∀ t, (p 0).frame t = 0) :=
      Ev.forall_iff.mpr fun t ↦ ((f t).fixed trivial).mono fun e ↦ e _ le_rfl
    have b : Ev (∀ z, (p 0).rem z = 0) :=
      Ev.forall_iff.mpr fun z ↦ ((r (z 0)).fixed trivial).mono fun e ↦ e _ le_rfl
    evt [a, b] with a b
    exact Prod.ext (funext a) (funext b)
  refine ⟨_, Path.spark (k := k) (l := l)
    (mkPath (fun T ↦ (both T).1) (by decide) (Ev.all fun _ ↦ Cfg.zero_pose_tilt))
    (mkPath (fun T ↦ (both T).2.1) (by decide) (Ev.all fun _ ↦ Cfg.zero_pose_tilt))
    (Ev.forall_iff.mpr fun t ↦ ?_)⟩
  evt [(hs t).live, (both t).2.2.loc (t := t) (Ev.all le_rfl)] with l e
  exact ⟨l.self_of_nhds _ le_rfl, (continuousAt_id.prodMk continuousAt_const).eventually e⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge
