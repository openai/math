module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.Course.Transitions

/-!
# Replaying the axis

Use the tape to generate through-ribbon curves for EOpt.
These follow the spine at fixed label with the clock reset:
the outer time (i.e., cylinder time in this site's coordinates)
is the parameter.

We also need the conormal: in outer coordinates take the
negative differential of tape label. Use its spatial part as
momentum variable attached to the curve's spatial position.
Here we prove estimates and contact identities for this
“raw phase” on the resulting axis.

See `Site` next: gloss to get genuine smoothness, check the
trajectory tolerances and close the needed estimates for
optical charting.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.Course

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Dominance EvRW VDom

open Set Function Filter
open Ep Wedge Cyl Kit Ribbon
open scoped Topology Accelerate

variable [Epoch] {R : Region} {j : Task}
  {b : ℋ (Ticket R j)} {t : ℋ ℝ} {x : ℋ (X 4)}

variable {G : Gauge} {k : ℕ∞} {L : ℋ ℝ}

/-! ## Resetting the clock

The axis curves are to be parametrized by outer time, not
the tape tick. Near the dial there is a unique choice
of tick. We bound the symbols of the reparametrization.
-/

namespace Across
variable [Season] (h : Across b t x)
include h

lemma tail_time (e : j.tail = true) :
    Ev (∀ᶠ z in 𝓝 x, b.event z 0 = z 3 + b.i.t) := by
  evrw [h.factor]
  evt [h.plane e] with p
  exact p.mono fun z hz => by
    rw [comp_apply, Ticket.frame_time e, hz, Pi.add_apply, X.cons_zero, Ticket.offset_zero]

/-- Tape tick moves forward in outer time at order-one speed. -/
lemma speed :
    Ev (0 < pd 3 b.event x 0) ∧ ordinary.Dom (1 : ℋ ℝ) (pd 3 b.event x 0) := by
  cases e : j.tail
  · obtain ⟨r, hr⟩ := h.reverse
    simp only [event_regular e]
    exact (h.track (h.warm e) hr).1
  · have a : Ev (pd 3 b.event x 0 = 1) := by
      evt [h.low.uc.diff le_rfl, h.tail_time e] with d g
      change (fun z => b.event z 0) =ᶠ[𝓝 x] (fun z => z 3 + b.i.t) at g
      rw [← pd_apply _ d, pd_congr _ g,
        pd_add _ (differentiableAt_apply 3 x) (differentiableAt_const _),
        pd_const, add_zero,
        pd_apply _ (show DifferentiableAt ℝ (fun y => y) x from differentiableAt_id), pd_id]
      simp [axis_apply]
    evrw [a]
    exact ⟨.all zero_lt_one, .refl⟩

lemma stamp_time (s : Ev (x 3 = b.dial t)) :
    K.g.Dom (b.event x 0 - t) shutter := by
  cases e : j.tail
  · simp only [event_regular e]
    have g := (h.track (h.warm e) (h.times.and (s.mono fun p => p.symm))).2.1
    exact g.coord 0
  · have g : Ev (b.event x 0 - t = 0) := by
      evt [h.tail_time e, s, h.stamp e] with p s f
      rw [p.self_of_nhds, s, f, sub_add_cancel, sub_self]
    evrw [g]
    exact .zero

lemma sec {y : ℋ (X 4)} (hy : Across b t y) :
    ordinary.Dom (b.event x - b.event y) ‖x - y‖ :=
  secant le_rfl fun _ hz => (hy.seg h hz).low

end Across

namespace Ticket
variable [Cur] (b : Ticket R j)

/-- Outer time on the spine. -/
def clock (u s : ℝ) := b.event (spine (u, s)) 0

/-- Switch from tick to outer time. -/
def reset (z : ℝ × ℝ) := (z.1, b.clock z.1 z.2)

/-- Solve back, choosing tick closest to the dial. -/
def tick (u t : ℝ) := localInv (b.clock u) (b.dial t) t

/-- Reverse reset at scene (label, outer time). -/
def cue (z : ℝ × ℝ) := (z.1, b.tick z.1 z.2)

/-- Replayed address on tape. -/
def address := spine ∘ b.cue

end Ticket

/-- Open label range (within the tape). -/
def Label [Cur] (u : ℝ) := |u| < 8 * shutter

/-- Label and outer time in use. -/
structure Scene (b : ℋ (Ticket R j)) (u t : ℋ ℝ) : Prop extends Hour b t where
  label : Ev (Label u)

variable {u s : ℋ ℝ}

lemma label_open [Cur] : IsOpen {u : ℝ | Label u} :=
  isOpen_lt continuous_abs continuous_const

-- To get germ statements it suffices to vary the label and perturb time within a fleck.

lemma nearby (hu : Ev (Label u)) {P : ℋ (ℝ × ℝ → Prop)}
    (p : ∀ v r : ℋ ℝ, Ev (Label v) → Fleck r s → Ev (P (v, r))) :
    Ev (∀ᶠ y in 𝓝 (u, s), P y) := by
  have a : Ev (∀ y, dist y.2 s < shutter → Label y.1 → P y) := by
    refine Ev.forall_iff.mpr fun y => Ev.imp_iff.mpr fun g => Ev.imp_iff.mpr fun k => ?_
    exact p y.1 y.2 k (Tariff.narrow.dom (by vdom [g]))
  evt [a, hu] with a k
  filter_upwards [continuousAt_snd (Metric.ball_mem_nhds s shutter_pos),
    continuousAt_fst (label_open.mem_nhds k)] using a

namespace Scene
variable [Season] (h : Scene b u t)
include h

lemma cross (f : Fleck s (b.dial t)) : Across b t (spine (u, s)) :=
  Tick.spine ⟨h.toHour, f⟩ (h.label.mono fun g => le_of_lt g)

lemma forward (f : Fleck s (b.dial t)) :
    Ev (HasDerivAt (fun r => b.event (spine (u, r))) (pd 3 b.event (spine (u, s))) s) :=
  ((h.cross f).low.uc.diff le_rfl).mono fun d =>
    d.hasFDerivAt.comp_hasDerivAt _ (spine_vert _ _)

lemma clock_deriv (f : Fleck s (b.dial t)) :
    Ev (HasDerivAt (b.clock u) (pd 3 b.event (spine (u, s)) 0) s) := by
  evt [h.forward f] with p
  let L : X 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  exact L.hasFDerivAt.comp_hasDerivAt _ p

/-- The clock is invertible about the dial reading. -/
lemma playback : Clock (b.clock u) (b.dial t) := by
  refine clock_of_deriv (v := fun s => pd 3 b.event (spine (u, s)) 0) fun s hs => ?_
  have m := h.cross hs
  exact ⟨h.clock_deriv hs, (pd_dom m.low le_rfl 3).coord 0, m.speed⟩

lemma start : K.g.Dom (b.clock u (b.dial t) - t) shutter :=
  (h.cross (.refl _)).stamp_time (.all rfl)

lemma sync : Fleck (b.clock u (b.dial t)) t :=
  Tariff.narrow.dom (by vdom [h.start])

lemma solved (fs : Fleck s (b.dial t)) (g : Ev (b.clock u s = t)) :
    Ev (b.tick u t = s) := by
  have a : Ev (∀ r, b.clock u r = t → dist r (b.dial t) ≤ dist s (b.dial t) → r = s) := by
    refine Ev.forall_iff.mpr fun r => Ev.imp_iff.mpr fun hr => Ev.imp_iff.mpr fun d => ?_
    have fr : Fleck r (b.dial t) := fs.dom (by vdom [d])
    have p := (h.playback.bi fr fs).2
    evrw [hr, g] at p
    simp only [sub_self] at p
    have z : Ev (r - s = 0) := by dominance only [p]
    exact z.mono fun a => sub_eq_zero.mp a
  evt [g, a]
  exact localInv_eq g a

/-- Closest tick prescription works: chosen tick near dial and time exact. -/
lemma ticks : Fleck (b.tick u t) (b.dial t) ∧ Ev (b.clock u (b.tick u t) = t) := by
  obtain ⟨s, fs, e⟩ := h.playback.cover h.sync.symm
  evrw [h.solved fs e]
  exact ⟨fs, e⟩

lemma right : Ev (b.reset (b.cue (u, t)) = (u, t)) :=
  h.ticks.2.mono fun g => Prod.ext rfl g

lemma near {P : ℋ (ℝ × ℝ → Prop)}
    (p : ∀ u t : ℋ ℝ, Scene b u t → Ev (P (u, t))) :
    Ev (∀ᶠ y in 𝓝 (u, t), P y) :=
  nearby h.label fun _ _ l f => p _ _ ⟨h.shift f, l⟩

lemma right_germ :
    Ev (∀ᶠ y in 𝓝 (u, t), b.reset (b.cue y) = y) :=
  h.near fun _ _ g => g.right

lemma left (fs : Fleck s (b.dial t)) : Ev (b.cue (b.reset (u, s)) = (u, s)) := by
  have f := (h.playback.fleck fs).trans h.sync
  have scene : Scene b u (b.clock u s) := ⟨h.shift f, h.label⟩
  have a := scene.solved (fs.trans (h.dial_clock.fleck f).symm) (.all rfl)
  exact a.mono fun g => Prod.ext rfl g

lemma left_germ :
    Ev (∀ᶠ y in 𝓝 (b.cue (u, t)), b.cue (b.reset y) = y) :=
  nearby h.label fun _ _ l f => Scene.left ⟨h.toHour, l⟩ (f.trans h.ticks.1)

lemma address : Across b t (b.address (u, t)) := h.cross h.ticks.1

lemma reset_coasts (l : Level R G k @L) :
    Coasts G k L b.reset (b.cue (u, t)) :=
  (l.coasts Gauge.Drift.id.fst).prodMk
    ((((h.cross h.ticks.1).coasts l).comp (l.coasts spine_drift).fits_inv).apply 0)

omit [Epoch] [Season] h in
lemma triangle (A : ℝ × ℝ →L[ℝ] ℝ × ℝ)
    (h : ∀ v, (A v).1 = v.1) :
    A.det = (A (0, 1)).2 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, h]

-- Determinant of reset derivative = vertical derivative (triangular map).

lemma reset_det :
    ordinary.Dom (1 : ℋ ℝ) (fderiv ℝ b.reset (b.cue (u, t))).det := by
  refine h.address.speed.2.congr_right ?_
  evt [(h.reset_coasts .low).uc.diff le_rfl, h.clock_deriv h.ticks.1] with d p
  let z := b.cue (u, t)
  have tri : ∀ v, (fderiv ℝ b.reset z v).1 = v.1 :=
    DFunLike.congr_fun (d.hasFDerivAt.fst.unique (hasFDerivAt_fst (𝕜 := ℝ)))
  have vert : HasDerivAt (fun s => (z.1, s)) (0, 1) z.2 :=
    ((hasFDerivAt_const z.1 z.2 (𝕜 := ℝ)).prodMk (hasFDerivAt_id _)).hasDerivAt
  rw [triangle _ tri]
  exact p.unique (d.hasFDerivAt.snd.comp_hasDerivAt (f := fun s => (z.1, s)) z.2 vert)

/-- Invert the reset jets at either level. For smoothness use
that cue is also a left inverse on a neighborhood. -/
lemma cue_coasts (l : Level R G k @L) :
    Coasts G k L b.cue (u, t) := by
  have d := h.reset_det
  have bij : Ev (Bijective (fderiv ℝ b.reset (b.cue (u, t)))) := by
    evt [d.ne_of_ne (.all one_ne_zero)] with e
    exact (LinearMap.equivOfDetNeZero _ e).bijective
  have a := (h.reset_coasts .high).uc.inverse le_top bij h.left_germ
  evrw [h.right] at a
  have p : Ev (L ≠ 0) := by dominance only [l.one]
  exact ((h.reset_coasts l).fits_inv.inverse_det (p.mono fun e _ => e)
    (a.lower le_top) h.right_germ d.of_ordinary).drift p

lemma cue_low : ordinary.Drift 1 b.cue (u, t) 1 1 := by
  simpa only [Coasts, inv_one] using! h.cue_coasts .low

end Scene

/-! ## The conormal

On the spine, use the negative label gradient, and in particular its
spatial part. To high orders the bounds are clear from those already
proved. For the low-order estimates with tight constants we need
to pull the natural label gradient through the frame change: on
the spine, the label gradient (`source`) in the natural
chart already has good bounds on its derivatives in label and tick.
-/

namespace Ticket
variable [Cur] (b : Ticket R j)

/-- Negative label gradient at an outer event. -/
def normal (q : X 4) := -jac b.read q 0

/-- Label gradient in natural coordinates, at (the image of) the tape spine. -/
def source (z : ℝ × ℝ) := jac b.peel (b.stick (spine z)) 0

/-- Event of the axis curve at outer time. -/
def axis := b.event ∘ b.address

/-- Raw phase (before smoothing). -/
def raw (z : ℝ × ℝ) : Ray.Phase 3 :=
  ((b.axis z).tail, (b.normal (b.axis z)).tail)

end Ticket

/-- The available low-order estimates: K throughout, ordinary
in the tail or with the compactness hypothesis for regular hours. -/
inductive Clarity (b : ℋ (Ticket R j)) (t : ℋ ℝ) : Gauge → Prop where
  | plain : Clarity b t K.g
  | tail (e : j.tail = true) : Clarity b t ordinary
  | compact (e : j.tail = false) (c : R = .interior → ordinary.Dom (t - b.i.t) 1) :
      Clarity b t ordinary

namespace Scene
variable [Season] (h : Scene b u t)
include h

lemma axis_time :
    Ev (∀ᶠ w in 𝓝 (u, t), b.axis w 0 = w.2) :=
  h.right_germ.mono fun g => g.mono fun _ p => congrArg Prod.snd p

lemma address_coasts (l : Level R G k @L) :
    Coasts G k L b.address (u, t) :=
  (l.coasts spine_drift).comp (f := b.cue) (x := (u, t)) (h.cue_coasts l).fits_inv

lemma address_low : ordinary.Drift 1 b.address (u, t) 1 1 :=
  (spine_drift.lower le_top).comp h.cue_low.fits_one

lemma axis_low : ordinary.Drift 1 b.axis (u, t) 1 1 :=
  h.address.low.comp h.address_low.fits_one

lemma source (c : Clarity b t G) :
    G.Sym 1 (b.source ∘ b.cue) (u, t) 1 1 := by
  apply Gauge.Sym.comp _ h.cue_low.of_ordinary.fits_one
  have a := h.address
  unfold Ticket.source Ticket.stick Ticket.peel
  cases e : j.tail
  · simp only [reduceCtorEq, ite_false]
    cases c with
    | plain => exact a.tape.product.warm a.here (a.warm e)
    | tail f => rw [e] at f; contradiction
    | compact _ p => exact a.tape.product.compact a.here (a.compact e p)
  · simp only [ite_true]
    exact ((Season.ribbon.2 (a.builds e)).2 a.here (a.tail e)).of_ordinary

lemma pull (i : Fin 3) :
    Ev ((b.raw (u, t)).2 i =
      -∑ k, b.source (b.cue (u, t)) k * jac b.localize (b.axis (u, t)) k i.succ) := by
  have a := h.address
  evt [h.factor_read, (a.localize_drift (.refl _)).uc.diff le_top,
    (Across.press a.center.peel).uc.diff le_top, a.localized] with e d r p
  change -(jac b.read (b.event (b.address (u, t))) 0 i.succ) = _
  rw [e, jac_comp r d, p]
  rfl

/-- Low symbol for the raw phase on the (label, outer time) strip. -/
lemma low (c : Clarity b t G) :
    G.Sym 1 b.raw (u, t) 1 1 := by
  have m : G.Sym 1 (fun w => jac b.localize (b.axis w)) (u, t) 1 1 := by
    have g := (h.address.localize_drift (.refl _)).along_jac (l := 1) le_top
    exact (g.comp (f := b.axis) h.axis_low.fits_one).of_ordinary
  have s := ((h.axis_low.clm (X.tailL 3)).sym h.address.space).of_ordinary (P := G)
  have p : G.Sym 1 (fun w => (b.raw w).2) (u, t) 1 1 := by
    refine .pi fun i => ?_
    have g : Ev ((fun w => (b.raw w).2 i) =ᶠ[𝓝 (u, t)]
        fun w => -∑ k, b.source (b.cue w) k * jac b.localize (b.axis w) k i.succ) :=
      h.near (fun _ _ hy => hy.pull i)
    refine Gauge.Sym.congr (.neg (.sum _ (fun k _ => ?_))) g
    simpa only [one_mul] using! ((h.source c).apply k).mul ((m.apply k).apply i.succ)
  exact s.prodMk p

lemma high :
    K.g.Sym ⊤ b.raw (u, t) (fun _ => light R) 1 := by
  have move : Coasts K.g ⊤ (light R) b.axis (u, t) :=
    (h.address.coasts .high).comp (h.address_coasts .high).fits_inv
  have s := Coasts.bounded (move.clm (X.tailL 3)) Level.high.one h.address.space.of_ordinary
  have p := (h.address.center.jac_high.apply 0).neg.clm (X.tailL 3)
  exact s.prodMk (p.comp (f := b.axis) move.fits_inv)

-- Tail position: angular variations and longitudinal errors both gain depth.

lemma angular (e : j.tail = true) (l : Level R G k @L) :
    G.Sym k (fun w => X.tail (b.raw w).1 - b.y) (u, t) (fun _ => L)
      (b.d t ^ (0.67 : ℝ)) := by
  refine ((h.address.angular e l).comp (h.address_coasts l).fits_inv).congr ?_
  exact .all (.of_forall fun w => by
    simp only [comp_apply, Ticket.transverse, Ticket.address, spine, xx_ixt, mul_zero, sub_zero]
    rfl)

lemma longitudinal (e : j.tail = true) :
    ordinary.Sym 1 (fun w => (b.raw w).1 0 - b.D * (b.seed.z + w.1)) (u, t) 1
      (b.d t ^ slip) := by
  have a := (h.address.dilated e .low slip).comp h.address_low.fits_one
  have m := (h.address.longitudinal_move e).comp h.address_low.fits_one
  have g := (Gauge.Sym.const (h.checked.ratio e).1).mul (m.fst.apply 0)
  simp only [one_mul] at g
  refine ((a.apply 0).add g).congr ?_
  refine h.near fun v s hy => ?_
  evt [hy.address.plane e] with p
  have mid : (b.stick (b.address (v, s))).tail = (b.moved (b.address (v, s))).1 := by
    rw [p.self_of_nhds]
    simp [Ticket.address, spine, xx_ixt, Ep.plane]
  simp only [comp_apply, mid, Pi.sub_apply, Pi.mul_apply, Ticket.dilation_zero,
    Prod.fst_sub, Seed.label, X.cons_zero]
  change _ = (b.raw (v, s)).1 0 - _ + b.D * (_ - (b.seed.z + v))
  ring

end Scene

/-! ## Contact identities -/

/-- Horizontal and vertical indices (label/time). -/
abbrev horiz : Unit ⊕ Unit := .inl ()
abbrev vert : Unit ⊕ Unit := .inr ()

namespace Scene
variable [Season] (h : Scene b u t)
include h

lemma axis_read :
    Ev (∀ᶠ w in 𝓝 (u, t), b.read (b.axis w) = spine (b.cue w)) :=
  h.near fun _ _ g => g.address.read

lemma time_pd (i : Unit ⊕ Unit) :
    Ev (pd i b.axis (u, t) 0 = (axis (ℝ × ℝ) i).2) := by
  evt [h.axis_time, h.axis_low.uc.diff le_rfl] with p d
  let M := ContinuousLinearMap.snd ℝ ℝ ℝ
  change (fun w => b.axis w 0) =ᶠ[𝓝 (u, t)] M at p
  rw [← pd_apply _ d, pd_congr _ p, pd, M.fderiv]
  rfl

/-- Test the negative gradient of label on tangent variations. -/
lemma normal_pd (i : Unit ⊕ Unit) :
    Ev (b.normal (b.axis (u, t)) ⬝ᵥ pd i b.axis (u, t) = -(axis (ℝ × ℝ) i).1) := by
  have r : Ev (DifferentiableAt ℝ b.read (b.axis (u, t))) :=
    h.address.center.read_high.uc.diff le_top
  evt [r, h.axis_low.uc.diff le_rfl, h.axis_read] with r d g
  rw [Ticket.normal, neg_dotProduct, neg_inj]
  change ((jac b.read (b.axis (u, t))).mv (pd i b.axis (u, t))) 0 = _
  rw [jac_mv, pd, ← ContinuousLinearMap.comp_apply, ← fderiv_comp _ r d]
  change pd i (b.read ∘ b.axis) (u, t) 0 = _
  let M := ContinuousLinearMap.fst ℝ ℝ ℝ
  have eq : (fun w => (b.read ∘ b.axis) w 0) =ᶠ[𝓝 (u, t)] M :=
    g.mono fun _ e => congrFun e 0
  rw [← pd_apply _ (r.comp _ d), pd_congr _ eq, pd, M.fderiv]
  rfl

lemma spatial_pd (i : Unit ⊕ Unit) :
    Ev ((pd i b.axis (u, t)).tail = (pd i b.raw (u, t)).1) := by
  evt [h.axis_low.uc.diff le_rfl, h.high.uc.diff le_top] with d r
  exact (pd_clm i (X.tailL 3) d).symm.trans
    (pd_clm i (ContinuousLinearMap.fst ℝ _ _) r)

lemma contact :
    Ev ((b.raw (u, t)).2 ⬝ᵥ (pd horiz b.raw (u, t)).1 = -1) := by
  evt [h.spatial_pd horiz, h.normal_pd horiz, h.time_pd horiz] with s n d
  rw [X.dot_tail, d, s] at n
  simp only [horiz, axis_inl, axis_real, mul_zero, zero_add] at n
  exact n

/-- Recover the whole negative label gradient from spatial part and axis tangent. -/
lemma contact_row (w : ℋ (X 4)) :
    Ev ((b.raw (u, t)).2 ⬝ᵥ (w.tail - w 0 • (pd vert b.raw (u, t)).1) =
        b.normal (b.axis (u, t)) ⬝ᵥ w) := by
  evt [h.spatial_pd vert, h.normal_pd vert, h.time_pd vert] with s n d
  rw [X.dot_tail, d, s] at n
  simp only [vert, axis_inr, axis_real, mul_one, neg_zero] at n
  change (b.normal (b.axis (u, t))).tail ⬝ᵥ _ = _
  rw [X.dot_tail (b.normal _), dotProduct_sub, dotProduct_smul, smul_eq_mul]
  linear_combination -(w 0) * n

lemma amplitude :
    ordinary.Dom (1 : ℋ ℝ) ‖(b.raw (u, t)).2‖ := by
  have v : ordinary.Dom (pd horiz b.raw (u, t)).1 1 := by
    evrw [← h.spatial_pd horiz]
    exact (pd_dom h.axis_low le_rfl horiz).tail
  have p : ordinary.Dom (b.raw (u, t)).2 ‖(b.raw (u, t)).2‖ := by dominance only
  dominance +defeq only [p.dot v, h.contact]

end Scene

/-! ## Calibration of the replay -/

namespace Ticket
variable [Cur] (b : Ticket R j)

def curve (u t : ℝ) := b.axis (u, t)
def velocity (u t : ℝ) := pd 3 b.event (b.address (u, t))

end Ticket

namespace Scene
open scoped Price
variable [Season] (h : Scene b u t)
include h

lemma tick_diff : Ev (DifferentiableAt ℝ (b.tick u) t) := by
  evt [h.cue_low.uc.diff le_rfl] with d
  exact (d.comp (f := fun s => (u, s)) t
    ((differentiableAt_const _).prodMk differentiableAt_id)).snd

lemma curve_deriv :
    Ev (HasDerivAt (b.curve u) (deriv (b.tick u) t • b.velocity u t) t) := by
  evt [h.forward h.ticks.1, h.tick_diff] with g f
  exact g.scomp t f.hasDerivAt

lemma unit :
    Ev (deriv (b.tick u) t * b.velocity u t 0 = 1) := by
  evt [h.curve_deriv, h.time_pd vert, h.axis_low.uc.diff le_rfl] with c g d
  simp only [vert, axis_inr, axis_real, pd_inr _ d, pd_real] at g
  change deriv (b.curve u) t 0 = 1 at g
  rw [c.deriv] at g
  exact g

lemma tick_speed :
    Ev (0 < deriv (b.tick u) t) ∧ ordinary.Dom (deriv (b.tick u) t) 1 := by
  have p : Ev (0 < b.velocity u t 0) ∧ ordinary.Dom (1 : ℋ ℝ) (b.velocity u t 0) :=
    h.address.speed
  refine ⟨?_, by dominance only [p, h.unit]⟩
  evt [p.1, h.unit] with a e
  price only [a, e]

lemma time : Ev (b.axis (u, t) 0 = t) :=
  h.right.mono fun g => congrArg Prod.snd g

/-- Exact time and attachment to the ribbon. -/
lemma replay :
    Ev (∀ᶠ s in 𝓝 t, b.curve u s 0 = s ∧
      R.master (j.place b.a (b.curve u s)) = R.roster.place R.tapes b.i (b.address (u, s))) := by
  have p : Ev (∀ᶠ w in 𝓝 (u, t), R.roster.place R.tapes b.i (b.address w) =
      R.master (j.place b.a (b.axis w))) :=
    h.near fun _ _ g => g.address.there.place
  evt [h.axis_time, p] with e p
  exact ((continuousAt_const.prodMk continuousAt_id).eventually (e.and p)).mono
    fun _ z => ⟨z.1, z.2.symm⟩

lemma space : ordinary.Dom (b.axis (u, t)).tail 1 :=
  h.address.space

lemma located (warm : K.Mag 0 (b.d t)) :
    K.g.Dom (j.place b.a (b.axis (u, t)) - b.ruling.pt t) shutter := by
  obtain ⟨r, hr⟩ := h.address.reverse
  have a := (h.address.track (h.address.warm_of warm) hr).2.1
  evrw [← placed b (b.address (u, t))] at a
  change K.g.Dom (j.place b.a (b.axis (u, t)) - _) shutter at a
  have d : K.g.Dom (j.place b.a (b.axis (u, t)) 0 - r) shutter := a.coord 0
  simp only [place_time] at d
  evrw [h.time] at d
  vdom [a, d, (h.dir_lip r).1]

lemma near_ruling (e : j.tail = false) :
    K.g.Dom (b.axis (u, t) - b.ruling.pt t) shutter := by
  have warm : K.Mag 0 (b.d t) := by
    simp only [Ticket.regular e, Pi.one_apply]; dominance only
  simpa only [place_regular e, id_eq] using h.located warm

/-- For regular placements we have not only ruling proximity but
also velocity calibration, both at the same ruling time r representing
the tick. This will give direction calibration. -/
lemma directed (e : j.tail = false) :
    ∃ r : ℋ ℝ, K.g.Dom (b.axis (u, t) - b.ruling.pt r) shutter ∧
      K.g.Dom (b.ruling.dir r - b.ruling.dir t) shutter ∧
      K.g.Dom (deriv (b.curve u) t - ruleVel b.i R.rulingSide r) shutter := by
  obtain ⟨r, hr⟩ := h.address.reverse
  obtain ⟨a, v⟩ := (h.address.track (h.address.warm e) hr).2
  simp only [← event_regular e] at a v
  refine ⟨r, a, ?_, ?_⟩
  · have d : K.g.Dom (b.axis (u, t) 0 - r) shutter := a.coord 0
    evrw [h.time] at d
    vdom [(h.dir_lip r).2, d]
  · change K.g.Dom (b.velocity u t - b.velocity u t 0 • _) shutter at v
    have p := h.tick_speed.2.of_ordinary.smul v
    simp only [one_mul, smul_sub, smul_smul] at p
    evrw [h.unit] at p
    have d := h.curve_deriv.mono fun g => g.deriv
    evrw [d]
    simpa only [one_smul] using p

end Scene

/-! ## Comparing with the axis -/

omit [Epoch] in
lemma spine_diff {u : ℋ ℝ} {m : ℋ ℝ}
    (a : G.Dom (x 0 - u) m)
    (w : G.Dom (xx x) m)
    (d : G.Dom (x 3 - s) m) :
    G.Dom (x - spine (u, s)) m := by
  refine .pi fun i => ?_
  cases i using tx_cases
  · exact a
  · rename_i i
    simp only [spine, Pi.sub_apply, ixt_tx, Pi.zero_apply, sub_zero]
    exact w.coord i
  · exact d

/-- For event proximity, we can use label and transverse
proximity in tape coordinates and time proximity in outer coordinates. -/
lemma Across.compare_axis [Season] {m : ℋ ℝ} (h : Across b t x)
    (hu : Ev (Label u))
    (a : G.Dom (x 0 - u) m)
    (w : G.Dom (xx x) m)
    (d : G.Dom (b.event x 0 - t) m) :
    G.Dom (b.event x - b.axis (u, t)) m := by
  have g : Scene b u t := ⟨h.toHour, hu⟩
  have p := g.cross h.close
  have v : G.Dom (b.event x 0 - b.clock u (x 3)) m := by
    have r : G.Dom (x - spine (u, x 3)) m := spine_diff a w (by vdom)
    have k : G.Dom (b.event x - b.event (spine (u, x 3))) m := by vdom [h.sec p, r]
    exact k.coord 0
  have e : G.Dom (b.clock u (x 3) - b.clock u (b.tick u t)) m := by
    evrw [g.ticks.2]; vdom [d, v]
  have k : G.Dom (x 3 - b.tick u t) m := by
    vdom [e, (g.playback.bi (t := b.tick u t) h.close g.ticks.1).2]
  have r : G.Dom (x - b.address (u, t)) m := spine_diff a w k
  change G.Dom (b.event x - b.event (b.address (u, t))) m
  vdom [h.sec g.address, r]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.Course
