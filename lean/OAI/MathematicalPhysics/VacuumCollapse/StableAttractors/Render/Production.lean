module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Render.Factory
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondStationGood
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugSpectral
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.Jump
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.LabUniv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Step
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEAttach
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SecondERegBase
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.SecondKernelEvolution
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondReadyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondRenderLines
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.CuspAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PoseAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.VelocityAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySlice

/-!
# Producing a controlled station

Completion of rendering: `Factory.render`.

The fixed point argument produces a station; the key remaining task is
**control** of that station. We have control for a *display* (compact
form of the linearized render equation), but need control for the
*augmented seam operator*.

1. Reduce to a **kernel comparison**. Both are Fredholm of index
   minus four (seam with pins, display with rates); use
   `Tools` for transferring control. Need: with any profile control
   q, cast homogeneous solutions from seam into display, with
   the very same control q in the display. For q = 0 also need a
   linear decoding back to the given solution.
2. Device for passing regularity of Cauchy data at the seam back
   and forth: `Ridge`.
3. Rendered take gives a good station; in particular, convert
   high seam regularity of the tail (after subtracting the
   cusp) to good aligned tail data for the augmented problem.
4. For casting solutions, now at the linearized level, convert good
   augmented seam data in the reverse direction: must correctly
   account for variation of cusp and change of chart. Key:
   `aside_ridge`. Thus able to apply `Formal.identify` from `Studio`
   to get a solution of the display.
5. Assemble at the end of this file. Until then we work with
   `Take.Air`, i.e., one of the rendered solutions with upgraded
   background geometry.

Here and below, "aligned" refers to the moving coordinates of the
augmented problem (fixing the location of the cusp), in contrast
to lab coordinates.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Render

set_option autoImplicit false
open scoped Accelerate FastAdditive

section
open Aug Source Set

/-! ## Casting between the two linearized problems -/

variable {E : Type} [AddCommGroup E] [Module ℝ E]
  {R : Room E} {c : Config} {H : E → E} {r : E → X 4} {K : Line → E}
  {p : Play c}

/-- Hypothesis for comparing the linearized seam with the rendering Fredholm system.
Given a pinned augmented orbit with profile control q, we can play it as a solution
in the display with **the same control**. We also keep a linear decoding map back
to runs: on the domain this recovers the given run. -/
def Cast (R : Room E) (H : E → E) (r : E → X 4) (K : Line → E) (p : Play c) : Prop :=
  ∃ d : R.B →ₗ[ℝ] Aug.Run c ℝ, (∀ z, p.Reg univ c.W (d z)) ∧
    ∀ q : Line, ∀ x, p.LinOrbit (.ofProfile q.val) x →
      p.Reg univ (4*c.W) x → Frame.pin (x.slots 0).1 = 0 →
      ∃ z, R.val z - H (R.val z) = K q ∧ r (R.val z) = 0 ∧ p.Same univ x (d z)

namespace Cast

abbrev RS (c : Config) := RealSpace c (work c)

/-- The operator with four added pins. -/
def seam (p : Play c) : RS c →L[ℝ] RS c × X 4 :=
  (1 - p.monoR (work c)).prod
    (Frame.pinL ∘L ContinuousLinearMap.fst .. ∘L Desk.mapL Complex.reCLM ∘L
     ContinuousLinearMap.fst .. ∘L (State.splitSpace c _).toContinuousLinearMap ∘L
     ((level c).reality (work c)).real.subtypeL)

variable [c.Ready] (hp : p.Host)
include hp

theorem index : Fredholm (seam p) (0 - Module.finrank ℝ (X 4)) :=
  (hp.monoR_fredholm work_working).prod _

/-- Control comparison. -/
theorem control [CompleteSpace R.B] (a : Display R H r K) (h : Hits R H r K)
    (hc : Cast R H r K p) : p.Controlled := by
  obtain ⟨d, hr, hc⟩ := hc

  -- Control columns for the pinned seam.
  obtain ⟨B, _, hB⟩ := hp.exists_input work_working
  let J : Line →ₗ[ℝ] RS c × X 4 := B.prod 0
  have jump (v) (q : Line) :
      (seam p v - J q).1.raw = v.raw - p.stepR (.ofProfile q.val) v.raw := hB q v

  -- Kernel with controls. Produce the periodic orbit, then cast it in
  -- the rendering problem. For control 0 also read the given state back.
  have play (v) (q) (hk : seam p v = J q) :
      ∃ z, a.A z = a.J q ∧ (q = 0 → p.Reads (work c) (d z) 0 v.raw) := by
    have e := jump v q
    rw [hk, sub_self] at e
    have pin : Frame.pin v.raw.slots.re.1 = 0 := by
      rw [← Frame.pinL_apply]
      exact congrArg Prod.snd hk
    obtain ⟨x, lin, hs, h₁, h₂, hx⟩ := hp.cycle_high work_working (.ofProfile q.property)
      (fun _ => rfl) v.has v.real (sub_eq_zero.mp e.symm).symm
    have ex : x.slots 0 = v.raw.slots.re := congrArg Desk.re hs.agree.1
    obtain ⟨z, hz, hz', same⟩ := hc q x ⟨lin, hs.hasC, h₁, h₂⟩ hx (ex.symm ▸ pin)
    refine ⟨z, (a.kernel _ _).mpr ⟨hz, hz'⟩, ?_⟩
    rintro rfl
    exact hp.reads_past lin.reg (hr _) (same.mono (subset_univ _)) hs

  -- Thus rendering control transfers to control of pinned seam.
  -- For the graph, decode and read the seam (a priori a partial map).
  have solve (y) : ∃ v q, seam p v - J q = y := by
    refine Controls.transfer_graph (a.controls h) a.fredholm (index hp)
      (fun z v => p.Reads (work c) (d z) 0 v.raw) ?_ ?_ ?_ ?_ play y
    · rw [map_zero]
      exact hp.reads_zero _
    · intro z z' v v' hv hv'
      rw [map_add]
      exact hp.reads_add five_work (mem_univ _) (hr _) (hr _) hv hv'
    · intro z v r hv
      rw [map_smul]
      exact hp.reads_smul five_work (mem_univ _) (hr _) hv r
    · exact fun _ _ _ h h' => RealSpace.ext (h.unique hp.stage five_work h')

  -- Forgetting pins gives augmented control.
  apply (hp.controlled_iff work_working).mpr
  intro b hb hb'
  obtain ⟨v, q, e⟩ := solve (b.realBundle _, 0)
  refine ⟨q.val, v.raw, q.property, v.has, v.real, (jump v q).symm.trans ?_⟩
  rw [e]
  exact Aug.State.raw_realBundle hb hb'

end Cast
end

/-!
## Ridge

A device for checking regularity of Cauchy data. We say a spacetime
function has a ridge of order k if at the seam (including boundary), its
1-jet agrees with that of a C^k function. Composition, postprocessing,
and spatial differentiation of ridges. Relation with augmented snapshots
and rendered seam pairs.
-/

open scoped Factory

open Set Filter Topology
open Cyl ER Source Aug Wave Torus

def lip := {y : X 4 | y ∈ Cyl.tube 1 ∧ y 0 = 0}

lemma lip_cons {x} (hx : x ∈ ball 1) : X.cons 0 x ∈ lip :=
  ⟨tube_mem_cons.mpr hx, rfl⟩

lemma lip_eq {y} (hy : y ∈ lip) : ∃ x ∈ ball 1, X.cons 0 x = y :=
  ⟨X.tail y, hy.1, hy.2 ▸ X.cons_tail y⟩

section
variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Smooth 1-jet along the closed seam. We do not require high
regularity of f itself, just existence of a high regularity
function representing its Cauchy data. -/
def Ridge (k : ℕ∞) (f : X 4 → E) :=
  ∃ g, COn k g lip ∧ ∀ y ∈ lip, JEq y 1 f g

namespace Ridge
variable {f : X 4 → E} {k : ℕ∞}

theorem lower (h : Ridge k f) {j} (hj : j ≤ k) : Ridge j f :=
  let ⟨g, hg, e⟩ := h; ⟨g, hg.lower hj, e⟩

theorem post (h : Ridge k f) {u : E → F} (hu : ∀ y ∈ lip, CAt ⊤ u (f y)) : Ridge k (u ∘ f) := by
  obtain ⟨g, hg, e⟩ := h
  refine ⟨u ∘ g, fun y hy => (hg y hy).thenPost ?_,
    fun y hy => (e y hy).post ((hu y hy).lower le_top)⟩
  rw [← (e y hy).value]
  exact (hu y hy).lower le_top

theorem join (h : Ridge k f) {u : X 4 → F} (i : Ridge k u) :
    Ridge k (fun y => (f y, u y)) :=
  let ⟨g, hg, e⟩ := h
  let ⟨v, hv, e'⟩ := i
  ⟨fun y => (g y, v y), fun y hy => (hg y hy).join (hv y hy),
    fun y hy => (e y hy).prodMk (e' y hy)⟩

theorem ident (k) : Ridge k (fun y => y) :=
  ⟨_, fun y _ => here k y, fun y _ => .refl (here _ y)⟩

theorem congr (h : Ridge k f) {u} (hu : ∀ y ∈ lip, u =ᶠ[𝓝 y] f) : Ridge k u :=
  let ⟨g, hg, e⟩ := h
  ⟨g, hg, fun y hy => (JEq.of_eq (e y hy).left (hu y hy).symm).symm.trans (e y hy)⟩

theorem sub (h : Ridge k f) {u} (i : Ridge k u) : Ridge k (f-u) :=
  (h.join i).post (u := fun p => p.1 - p.2) fun _ _ => contDiffAt_fst.sub contDiffAt_snd

theorem comp {u} (h : Ridge k f) (i : Ridge ⊤ u) (m : MapsTo u lip lip) : Ridge k (f ∘ u) :=
  let ⟨g, hg, e⟩ := h
  let ⟨v, hv, e'⟩ := i.lower (show k ≤ _ from le_top)
  ⟨g ∘ v, fun y hy => (hv y hy).thenPost ((e' y hy).value ▸ hg _ (m hy)),
    fun y hy => ((e _ (m hy)).pre (e' y hy).left).trans
      ((e' y hy).post (e _ (m hy)).right)⟩

/-- Time-only input: arbitrarily high ridge by Taylor at time zero. -/
theorem clock {a : ℝ → E} (h : CAt 1 a 0) : Ridge ⊤ (fun y => a (y 0)) := by
  have e := JEq.taylor (k := 1) h
  refine ⟨fun y => (tape 1 a 0).evalAt 0 (y 0),
    fun y _ => (here ⊤ y).clock.thenPost (Tape.cAt_evalAt _ _ _), fun y hy => ?_⟩
  have e' : JEq (y 0) 1 a ((tape 1 a 0).evalAt 0) := by rw [hy.2]; exact e
  exact JEq.pre (p := fun y : X 4 => y 0) e' (here 1 y).clock

variable {g : X 4 → E} {y : X 4}

theorem touch (hf : CAt 1 f y) (hg : CAt 1 g y) (e : f y = g y)
    (d : ∀ i, pd i f y = pd i g y) : JEq y 1 f g := by
  refine ⟨hf, hg, ?_⟩
  rintro (_ | ⟨i, _ | ⟨j, w⟩⟩) hl
  · exact e
  · exact d _
  have : w.length + 1 + 1 ≤ 1 := by exact_mod_cast hl
  omega

theorem tangent (i : Fin 3) (hy : y ∈ lip)
    (hf : CAt 1 f y) (hg : CAt 1 g y) (e : EqOn f g lip) :
    pd i.succ f y = pd i.succ g y := by
  obtain ⟨x, hx, rfl⟩ := lip_eq hy
  rw [← pd_slice i hf.diff1, ← pd_slice i hg.diff1]
  unfold pd
  rw [(ball_uniqueDiffOn zero_lt_one).eq hx
    (cAt_slice hf).diff1.hasFDerivAt.hasFDerivWithinAt
    ((cAt_slice hg).diff1.hasFDerivAt.hasFDerivWithinAt.congr
      (fun _ hz => e (lip_cons hz)) (e hy))]

/-- Reconstruct a high representative jet from smooth Cauchy data. -/
theorem of_side (hk : 1 ≤ k) (hf : COn 1 f lip)
    {a b : X 3 → E} (ha : COn k a (ball 1)) (hb : COn k b (ball 1))
    (ea : EqOn (slice f 0) a (ball 1)) (eb : EqOn (slice (pd 0 f) 0) b (ball 1)) :
    Ridge k f := by
  let g (y : X 4) := a (X.tail y) + y 0 • b (X.tail y)
  have hg : COn k g lip := fun y hy =>
    ((here k y).xyz.thenPost (ha _ hy.1)).add
      ((here k y).clock.smul ((here k y).xyz.thenPost (hb _ hy.1)))
  have e : EqOn f g lip := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := lip_eq hy
    simpa [slice, g] using ea hx
  refine ⟨g, hg, fun y hy => touch (hf y hy) ((hg y hy).lower hk) (e hy)
    (Fin.cases ?_ fun i => tangent i hy (hf y hy) ((hg y hy).lower hk) e)⟩
  obtain ⟨x, hx, rfl⟩ := lip_eq hy
  refine (eb hx).trans ((hasDerivAt_slice ((hg _ hy).diff hk)).unique ?_).symm
  simp only [slice, g, X.tail_cons, X.cons_zero]
  exact (Source.Run.line ..).der

/-- Tangential derivatives preserve ridges, losing one order.
Commute mixed derivatives to differentiate along the seam. -/
theorem gradient (hk : 1 ≤ k) (h : Ridge (k+1) f) (hf : COn 2 f lip) :
    Ridge k (fun y (i : Fin 3) => pd i.succ f y) := by
  obtain ⟨g, hg, e⟩ := h
  have g2 := hg.lower (l := 2) (add_le_add_left hk 1)
  have e1 (j) : EqOn (pd j f) (pd j g) lip := fun _ hy => (e _ hy).jets [j] le_rfl
  refine ⟨fun y i => pd i.succ g y, fun y hy => contDiffAt_pi.mpr
    (fun i => (hg y hy).pd _ le_rfl), fun y hy => JEq.pi fun i => ?_⟩
  refine touch ((hf y hy).pd _ le_rfl) ((g2 y hy).pd _ le_rfl) (e1 _ hy) (fun j => ?_)
  rw [pd_comm _ _ (hf y hy), pd_comm _ _ (g2 y hy)]
  exact tangent i hy ((hf y hy).pd _ le_rfl) ((g2 y hy).pd _ le_rfl) (e1 j)

theorem transport (hk : 1 ≤ k) (h : Ridge (k+1) f) (hf : COn 2 f lip)
    {v : X 4 → X 4} (hv : Ridge k v) (hv0 : ∀ y, v y 0 = 0) :
    Ridge k (fun y => fderiv ℝ f y (v y)) := by
  have e y : fderiv ℝ f y (v y) = ∑ i : Fin 3, v y i.succ • pd i.succ f y := by
    rw [fderiv_eq_sum, Fin.sum_univ_succ]
    change v y 0 • _ + _ = _
    rw [hv0, zero_smul, zero_add]; rfl
  rw [funext e]
  exact (hv.join (h.gradient hk hf)).post (u := fun z => ∑ i : Fin 3, z.1 i.succ • z.2 i)
    (fun _ _ => show ContDiffAt .. from by fun_prop)

end Ridge
end

namespace Ridge
open scoped Price

open HScale (box_has)

variable {k : ℕ} {s : ℝ} {f : TenF} {c : Config} {z : ℝ → Desk c ℝ}

theorem syn {u} (hs : k+2 ≤ s) (hu : (Sbox (ι := IdS) s).Has u) :
    COn k (synrPi u) (ball 1) := by
  intro x _
  exact (((box_has.mp hu).synrPi (by price only [hs])).contDiff
    (k := k) (by price only [hs])).contDiffAt

theorem of_capture {L} (hf : Scene L 3 f)
    (hc : (Ybox s).Has (capture f 0)) (hk : 1 ≤ k) (hs : k+3 ≤ s) : Ridge k f :=
  of_side (by exact_mod_cast hk) (fun y hy => (hf.reg y hy.1).lower (by decide))
    (syn (by price only [hs]) ((Yfst _ s).has hc)) (syn (by price only [hs]) ((Ysnd _ s).has hc))
    (framed_encode (hf.reg.lower (by decide)) _).eq.symm
    (framed_encode (hf.partial_scene 0 (by decide)).reg _).eq.symm

theorem of_snap {n} (h : (Snap.fromPair z f 0).Has (ball 1) n)
    (hf : COn 1 f lip) (hk : 1 ≤ k) (hn : k + 4 ≤ n) : Ridge k f :=
  let ⟨p, hp, e⟩ := Snap.reg_of_has h hn
  of_side (by exact_mod_cast hk) hf
    (fun x _ => (hp x trivial).p1) (fun x _ => (hp x trivial).p2)
    (fun _ hx => congrArg Prod.fst (e hx))
    (fun _ hx => congrArg Prod.snd (e hx))

theorem side {k : ℕ∞} (h : Ridge (k+1) f) :
    ∃ a b, COn k a (ball 1) ∧ COn k b (ball 1) ∧
      EqOn (slice f 0) a (ball 1) ∧ EqOn (slice (pd 0 f) 0) b (ball 1) :=
  let ⟨_, hg, e⟩ := h
  ⟨_, _, fun _ hx => cAt_slice ((hg _ (lip_cons hx)).lower le_self_add),
    fun _ hx => cAt_slice ((hg _ (lip_cons hx)).pd _ le_rfl),
    fun _ hx => (e _ (lip_cons hx)).value,
    fun _ hx => (e _ (lip_cons hx)).jets [0] le_rfl⟩

private theorem frame_transfer {a b : X 3 → Ten ℝ} (hk : 2 ≤ k) (hb : COn k b (ball 1))
    (e : EqOn a b (ball 1)) : (Sbox k).Has (frame a) :=
  let h := frame_regular hk hb
  (h.1.cong e.symm).frame_eq.symm ▸ h.2

theorem capture (h : Ridge (k+1) f) (hk : 2 ≤ k) :
    (Ybox k).Has (capture f 0) :=
  let ⟨_, _, ha, hb, ea, eb⟩ := h.side
  (Ypair _ (sub_le_self _ zero_le_one)).has
    ((frame_transfer hk ha ea).pair (frame_transfer hk hb eb))

theorem snap (h : Ridge (k+1) f) (hk : 5 ≤ k) :
    (Snap.fromPair z f 0).Has (ball 1) k := by
  obtain ⟨a, b, ha, hb, ea, eb⟩ := h.side
  have h : Snap.Has (ball 1) k ((z 0, fun x => (a x, b x)) : Snap c ℝ) :=
    Snap.has_of_reg hk (ball_compact _)
      (fun x hx => (norm_le_len x).trans hx)
      (fun x hx => (ha x hx).join (hb x hx))
  exact h.congr ⟨rfl, fun _ hx => Prod.ext (ea hx).symm (eb hx).symm⟩

end Ridge

/-! ## Station orbit

On the film set the cast work with the aligned description; the
camera moves. We'll need both ways of changing coordinates (iris = chart
`phi` from aligned to lab, pupil = inverse); both have ridges to
any order because they're smooth functions of position and the pose
(time-only). -/

namespace Take

variable {F : Factory}
abbrev showtime (a : Take F) (p : Line) (w : Wings) := (a.station p w).orbit

variable {a : Take F} {p : Line} {w : Wings}
local notation "P" => a.showtime p w

namespace Air
variable (h : a.Air p w)
include h

theorem charts : (P).Charts (mid F.c) :=
  ⟨h.valid, fun t => (h.master.slots_mid t).p1.p1,
    fun t => congrArg Slots.pose (h.normal.periodic t)⟩

theorem lab : (P).lab univ = Cyl.tube 1 :=
  (P).lab_univ.trans (Set.ext fun _ =>
    h.charts.mem_domain.trans (h.charts.psi_tube (by norm_num)))

theorem iris_lip : MapsTo (P).phi lip lip :=
  fun _ hy => ⟨(h.charts.phi_tube (by norm_num)).mpr hy.1, hy.2⟩

theorem pupil_lip : MapsTo (P).psi lip lip :=
  fun _ hy => ⟨(h.charts.psi_tube (by norm_num)).mpr hy.1, hy.2⟩

theorem lens : Ridge ⊤ (fun y => (y, (P).pose (y 0))) :=
  (Ridge.ident _).join (.clock ((h.charts.pose_reg 0).lower (by bill F)))

theorem iris_ridge : Ridge ⊤ (P).phi :=
  h.lens.post (u := fun z => X.cons (z.1 0) (z.2.fwd (X.tail z.1))) fun y _ =>
    let i := here ⊤ (y, (P).pose (y 0))
    i.p1.clock.stamp ((i.p2.join i.p1.xyz).thenPost ((h.valid _).smooth_fwd _))

theorem pupil_ridge : Ridge ⊤ (P).psi :=
  h.lens.post (u := fun z => X.cons (z.1 0) (z.2.back (X.tail z.1))) fun y _ =>
    let i := here ⊤ (y, (P).pose (y 0))
    i.p1.clock.stamp ((i.p2.join i.p1.xyz).thenPost ((h.valid _).smooth_back _))

theorem usableBase (t) :
    Usable F.t (F.settings a.i).base a.lab a.v t (a.slots t) :=
  { h.usable t with data := (h.usable t).data.congr_of_eventuallyEq (h.mist t).symm }

/-- Slot velocity agrees, though our canonical slot equation used the
frozen law. In the augmented problem we use the base settings, which
give the same germ at the focus as the frozen ones. -/
theorem velocity (t) :
    (P).velocity t = Source.velocity a.ice a.lab a.v t (a.slots t) := by
  rw [velocity_eq ((h.usable t).of_le (by bill F))]
  exact (velocity_eq ((h.usableBase t).of_le (by bill F))).trans
    (congrArg (fun x => velocityTape x _ _ _) (tape_congr (h.mist t).symm))

theorem reg : (P).Reg univ (mid F.c) (P).path :=
  ⟨fun t _ => h.master.slots_mid t, fun y _ => (h.master.cAt y).lower (by bill F)⟩

theorem solves : (P).Solves := by
  refine ⟨⟨h.normal.periodic, h.lab_scene.per, fun _ => rfl⟩,
    ⟨⟨h.reg.slots.lower (by bill F), h.reg.g.lower (by bill F)⟩,
      ⟨fun t _ => h.valid t, ?_⟩, ?_, fun t _ => ?_⟩, h.reg⟩
  · rw [h.lab]; exact fun _ hy => F.temporal (h.safe hy)
  · rw [h.lab]; exact h.master.law_solves
  rw [h.velocity]; exact h.normal.deriv t

end Air

/-- Station tail in lab coordinates: subtract off prescribed cusp. -/
abbrev tail (a : Take F) (p : Line) := a.lab - a.note p.loop

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Render.Scene.sub {L k} {f g : TenF} (hf : Scene L k f) (hg : Scene L k g) :
    Scene L k (f-g) :=
  ⟨hf.per.sub hg.per, fun x hx => (hf.reg x hx).sub (hg.reg x hx)⟩

abbrev sitting (Q : Play F.c) (t : ℝ) : F.Position :=
  (Q.g (address t (Q.slots t)), Q.slots t, Q.rates)

theorem shape_cusp {Q : Play F.c} (e : Q.L = F.L) {y : X 4} (h : (Q.slots (y 0)).Valid) :
    Q.cusp y = F.shape (fun _ => Q.profile) (Q.phi y) (sitting Q (y 0)) := by
  have ea : Q.ray (y 0) = address (y 0) (Q.slots (y 0)) := by
    simp only [Play.ray, Play.phi, chart, X.tail_cons, X.cons_zero]
    rfl
  have eb : (Q.slots (y 0)).pose.back (X.tail (Q.phi y)) = X.tail y := by
    rw [Play.phi, chart, X.tail_cons]
    exact h.back_fwd _
  simp only [Play.cusp, Factory.shape, ea, eb, e, Play.phi_time]

namespace Air
variable (h : a.Air p w)
include h

theorem tail_scene : Scene F.L 3 (a.tail p) :=
  (h.lab_scene.lower (by bill F)).sub ((h.scene p).lower (by bill F))

theorem tail_eq : (P).tail = a.tail p ∘ (P).phi :=
  funext fun _ => congrArg (_ - ·) (shape_cusp rfl (h.valid _))

theorem encode_lab : encode a.lab = a.g :=
  (encode_of_eq (h.work.lower le_rfl (by bill F)).slice (eqOn_refl ..)).trans h.master.clear.2

theorem tail_encode : encode (a.tail p) = a.g - a.d.S p := by
  rw [tail, encode_sub (h.lab_scene.reg.lower (by bill F)) (h.low p), h.encode_lab]
  rfl

/-- Lab tail: high seam regularity from rendering. -/
theorem tail_ridge : Ridge (Aug.work F.c + 1 : ℕ) (a.tail p) := by
  have hc := h.master.tail.slice 0
  rw [← h.tail_encode, h.tail_scene.capture] at hc
  exact .of_capture h.tail_scene hc (by bill F) (by bill F)

omit h in
theorem domain_slice (t) : (P).slice t = ball 1 :=
  Set.ext fun _ => tube_mem_cons

/-- Thus good data for aligned tail by composing with the chart
(and this completes the last requirement of a good station). -/
theorem data : (P).HasData (Aug.work F.c) 0 := by
  rw [Play.HasData, domain_slice, Play.snap, h.tail_eq]
  exact (h.tail_ridge.comp h.iris_ridge h.iris_lip).snap (by bill F)

theorem station_good : (a.station p w).Good :=
  ⟨h.good, h.post, F.smooth h.fresh, h.normal.frame.tracks, p.valid, h.solves, h.data⟩

end Air

/-! ## Linearized orbit

A solution analogous to the rendered one, this time linearized and
using only a profile change. We get it from the augmented seam problem.
-/

abbrev prompt (q : Line) : Feed ℝ := .ofProfile q.val
abbrev Role (F : Factory) := Aug.Run F.c ℝ

variable {q : Line} {x : Role F}

/-- A double for the base orbit of this station: pinned
linearized augmented orbit, with profile control. -/
structure Double (a : Take F) (p : Line) (w : Wings) (q : Line) (x : Role F) : Prop where
  air : a.Air p w
  orbit : (a.showtime p w).LinOrbit (prompt q) x
  reg : (a.showtime p w).Reg univ (4*F.c.W) x
  pin : Frame.pin (x.slots 0).1 = 0

/-- Eulerian (lab) variation of tail: orbit's metric variation
less the cusp variation. Subtract both the variation due to position
(metric at focus, slots and rates, here computed from the encoding) and
the variation due to profile change q. -/
def aside (a : Take F) (p q : Line) (x : Role F) :=
  x.g - a.dnote p.loop (encode x.g) - a.note q.loop

namespace Double
variable (d : a.Double p w q x)
include d

theorem scene : Scene F.L (4*F.c.W : ℕ) x.g :=
  ⟨d.orbit.g, d.air.lab ▸ d.reg.g⟩

theorem actor : F.actors.Has (encode x.g) :=
  d.scene.enc F.pos (by bill F) (by bill F)

theorem low : F.studio.X₀.Has (encode x.g) := F.actor_low.has d.actor

theorem reg2 : COn 2 x.g (Cyl.tube 1) := d.scene.reg.lower (by bill F)

theorem clear : F.band.Clear (encode x.g) :=
  ⟨d.low.lower (by decide) (by norm_num), cut_encode d.reg2⟩

theorem eq : EqOn (decode (encode x.g)) x.g (Cyl.tube 1) := decode_encode d.reg2

/-! First equations for the encoded lab variation:
linearized para wave; also canonical slot and rate response,
with the orbit's slot variation and zero rates. The latter uses
agreement of encoded and given metric variations near the focus,
and again germ agreement of frozen and base settings there. -/

theorem wave : a.d.W (encode x.g) = a.d.D (encode x.g) := by
  have hf := d.orbit.lin.wave
  rw [d.air.lab] at hf
  exact sub_eq_zero.mp ((d.air.plays.lin_force d.low (d.air.lab_scene.lower (by bill F))
    (d.scene.lower (by bill F)) (eqOn_refl ..) d.eq (f := 0) hf).trans encode_zero)

theorem velocity (t : ℝ) :
    (P).linVelocity (prompt q) x t =
      linVelocity a.ice a.lab (decode (encode x.g)) a.v 0 t (a.slots t) (x.slots t) := by
  have e : decode (encode x.g) =ᶠ[𝓝 (a.spot t)] x.g :=
    (d.air.focus_near t).mono fun _ hy => d.eq hy
  change linVelocity (F.settings a.i).base a.lab x.g a.v 0 t (a.slots t) _ = _
  rw [linVelocity_eq ((d.air.usable t).of_le (by bill F))
      ((d.actor.actor_scene.reg _ (d.air.focus_in t)).lower (by bill F)),
    linVelocity_eq ((d.air.usableBase t).of_le (by bill F))
      ((d.scene.reg _ (d.air.focus_in t)).lower (by bill F)),
    show (a.slots t).pose.event t = a.spot t from rfl, tape_congr e, tape_congr (d.air.mist t)]

theorem response :
    0 = a.d.read (encode x.g) ∧ x.slots = a.dslots (encode x.g) :=
  (d.air.response_iff d.actor ..).mp ⟨d.orbit.slots, fun t => d.velocity t ▸
    d.orbit.lin.slots t trivial, d.pin⟩

/-! **Calculating the change of coordinates on the cusp variation.**
Position motion contributes the formal cusp variation used in rendering,
profile motion contributes the seed cusp, and spatial chart motion
contributes transport of the base cusp. Thus the variation of the aligned
tail is the Eulerian tail variation, composed with the chart and with
a transport term for change of chart applied to the base tail.
-/

abbrev curve (_ : a.Double p w q x) (z : ℝ) :=
  (P).withVars ((P).feed + z • prompt q) ((P).path + z • x)

theorem rates (z) : (d.curve z).rates = a.v := by
  change a.v + z • 0 = _
  simp

theorem slots_run (t) :
    Source.Run 0 (fun z => (d.curve z).slots t) (a.slots t) (x.slots t) :=
  Source.Run.line _ _

theorem zero : d.curve 0 = P := by
  simp only [curve, zero_smul, add_zero]
  rfl

theorem place (t) : a.Positioned (encode x.g) t (fun z => sitting (d.curve z) t) :=
  d.air.position (s := fun z => (d.curve z).slots t) (v := fun z => (d.curve z).rates)
    (congrFun d.response.2 t ▸ d.slots_run t)
    (by rw [← d.response.1]; exact Source.Run.line _ _)
    ((d.reg2 _ (d.air.focus_in t)).diff (by decide)) (d.eq (d.air.focus_in t)).symm

theorem phi (y) : Source.Run 0 (fun z => (d.curve z).phi y) ((P).phi y) ((P).displace x y) :=
  ⟨by rw [d.zero], Play.dphi _ _ (d.air.valid _)⟩

/-- Cusp evaluated along the curve with any fixed profile b. -/
abbrev letter (d : a.Double p w q x) (b : Line) (y : X 4) (z : ℝ) :=
  F.ink b.loop ((d.curve z).phi y, sitting (d.curve z) (y 0))

theorem letter_deriv (b : Line) (y) :
    Source.Run 0 (d.letter b y) (a.note b.loop ((P).phi y))
      (fderiv ℝ (a.note b.loop) ((P).phi y) ((P).displace x y) +
        a.dnote b.loop (encode x.g) ((P).phi y)) := by
  have hi : DifferentiableAt ℝ (F.ink b.loop) ((P).phi y, a.place (y 0)) :=
    (Factory.Seat.reg (d.air.seat _) b.song.plays).diff (by bill F)
  have path := ((d.phi y).pair (d.place _)).map hi
  -- Chart part = moving the note (since chart preserves time).
  have hn := (d.air.note_reg b.song.plays ((P).phi y)).diff (by bill F)
  have e := (((d.phi y).pair (.const _)).map hi).der.unique ((d.phi y).map hn).der
  rw [fderiv_split hi, fderiv_left hi, e] at path
  exact path

theorem cusp_line (y : X 4) :
    (fun z => (d.curve z).cusp y) =ᶠ[𝓝 0] fun z => d.letter p y z + z • d.letter q y z := by
  have valid := (d.air.valid (y 0)).eventually
  filter_upwards [(d.slots_run _).tend.fst_nhds.fst_nhds.eventually valid] with z hz
  have good : Source.Good F.c (d.curve z).rates := by rw [d.rates]; exact d.air.source
  rw [shape_cusp (F := F) rfl hz]
  refine (cusp_add good F.pos (p.song.plays.lower le_top)
    ((z • q).song.plays.lower le_top)).trans ?_
  exact congrArg (_ + ·) (cusp_smul good F.pos (q.song.plays.lower le_top) z)

theorem linCusp (y) :
    (P).linCusp (prompt q) x y =
      fderiv ℝ (a.note p.loop) ((P).phi y) ((P).displace x y) +
      a.dnote p.loop (encode x.g) ((P).phi y) + a.note q.loop ((P).phi y) :=
  (((d.letter_deriv p y).bend (d.letter_deriv q y)).cong (d.cusp_line y).symm).der.deriv

/-- Express Eulerian variation as aligned variation in lab coordinates,
minus the transport. -/
theorem aside_tail {y} (hx : DifferentiableAt ℝ x.g y) :
    a.aside p q x y =
      (P).linTail (prompt q) x ((P).psi y) -
        fderiv ℝ (a.tail p) y ((P).displace x ((P).psi y)) := by
  have hg : DifferentiableAt ℝ (P).g y := (d.air.master.cAt _).diff (by bill F)
  have hn := (d.air.note_reg p.song.plays y).diff (by bill F)
  rw [Play.linTail, Pi.sub_apply,
    Play.linG_eq (d.air.charts.pose_valid _) (by rw [d.air.charts.phi_psi]; exact hg)
      (by rw [d.air.charts.phi_psi]; exact hx),
    d.linCusp, d.air.charts.phi_psi, aside, Pi.sub_apply, Pi.sub_apply, tail,
    show a.lab = (P).g from rfl, fderiv_sub hg hn, sub_apply]
  abel

/-! **Raise the seam regularity.** First for aligned linTail from
snapshot data; then for aside by the change-of-coordinates formula.
For the latter:

* Chart variation (displace) has a ridge to any order, since time-only
  inputs are this good.
* Thus high ridge even for the transport term, since chart variation
  is spatial and tangential differentiations at the seam preserve
  ridges.
* The formula holds even as germs on the seam (requires x.g
  differentiable, which we have in an open neighborhood). -/

theorem turn_ridge : Ridge ⊤ ((P).displace x) :=
  have dx := Ridge.clock (a := fun t => (x.slots t).1.1)
    ((d.reg.slots 0 trivial).p1.p1.lower (by bill F))
  (d.air.lens.join dx).post (u := fun z =>
    X.cons 0 (fderiv ℝ (Function.uncurry Pose.fwd) (z.1.2, X.tail z.1.1) (z.2, 0)))
    fun y _ =>
      let h := here ⊤ ((y, (P).pose (y 0)), (x.slots (y 0)).1.1)
      have g := (h.p1.p2.join h.p1.p1.xyz).thenPost
        (((d.air.valid _).smooth_fwd _).fderiv_c le_top)
      (CAt.const _).stamp (g.clm_apply (h.p2.join (.const _)))

theorem aside_scene : Scene F.L F.c.W (a.aside p q x) :=
  ((d.scene.lower (by bill F)).sub (d.air.dscene p d.actor)).sub (d.air.scene q)

theorem aligned_ridge : Ridge (F.r+2 : ℕ) ((P).linTail (prompt q) x) := by
  have hd := d.orbit.data
  rw [Air.domain_slice] at hd
  have hr := d.air.station_good.host.linTail_reg (u := prompt q) q.valid d.orbit.lin.reg
  exact .of_snap hd
    (fun _ hy => (hr _ ⟨hy.1, trivial⟩).lower (by bill F)) (by bill F) (by bill F)

/-- High seam regularity of the Eulerian variation! -/
theorem aside_ridge : Ridge (F.r+2 : ℕ) (a.aside p q x) := by
  have hv := d.turn_ridge.comp d.air.pupil_ridge d.air.pupil_lip
  have hl := d.aligned_ridge.comp d.air.pupil_ridge d.air.pupil_lip
  refine (hl.sub (Ridge.transport (by bill F) (d.air.tail_ridge.lower (by bill F))
    (fun _ hy => (d.air.tail_scene.reg _ hy.1).lower (by decide))
    (hv.lower le_top) (fun _ => rfl))).congr ?_
  exact fun _ hy => ((d.reg2 _ hy.1).eventually (by decide)).mono
    fun _ hz => d.aside_tail (CAt.diff (k := 2) hz (by decide))

theorem aside_encode :
    encode (a.aside p q x) = encode x.g - a.trem p (encode x.g) - a.d.S q := by
  have hr := (d.air.dscene p d.actor).reg.lower (l := 2) (by bill F)
  rw [aside, encode_sub (f := _ - _) (fun y hy => (d.reg2 y hy).sub (hr y hy)) (d.air.low q),
    encode_sub d.reg2 hr]
  rfl

theorem edge :
    (Ybox F.studio.high).Has (Band.edge (encode x.g - a.trem p (encode x.g) - a.d.S q)) := by
  rw [← d.aside_encode, Band.edge, (d.aside_scene.lower (by bill F)).capture]
  change (Ybox (F.r+1)).Has _
  exact_mod_cast Ridge.capture (k := F.r+1) d.aside_ridge (by bill F)

/-- Now in the arena of the display: a solution in working
regularity. (Rate equation is in `response`.) -/
theorem identify :
    F.studio.X.Has (encode x.g) ∧ encode x.g - a.d.lift (F.dS a.x p) (encode x.g) = a.d.K q :=
  d.air.formal.identify d.low d.clear _ d.wave
    ((d.air.trace_dS p d.actor).lower (by bill F)) d.edge

end Double

namespace Air
variable (h : a.Air p w)
include h

/-- Linear map decoding to runs; for the solution just
constructed it recovers the given run inside. -/
def castList : F.studio.X.B →ₗ[ℝ] Role F where
  toFun z := (decode (F.studio.X.val z), a.dslots (F.studio.X.val z))
  map_add' z z' := by
    rw [map_add]
    have hz := F.actor.has (F.studio.X.has z)
    have hz' := F.actor.has (F.studio.X.has z')
    exact Prod.ext (hz.decode_add hz' (by bill F)) (h.dslots_add hz hz')
  map_smul' c z := by
    rw [map_smul]
    have hz := F.actor.has (F.studio.X.has z)
    exact Prod.ext (hz.decode_smul (by bill F) _) (funext fun t => (h.dslots_lin t).map_smul hz _)

theorem cast_air :
    Cast F.studio.X (a.d.lift (F.dS a.x p)) a.d.read a.d.K (a.station p w).orbit := by
  refine ⟨h.castList, ?_, fun q x ho hr hp => ?_⟩
  · intro z
    have hz := F.actor.has (F.studio.X.has z)
    exact ⟨fun _ _ => (h.rolls.dslots hz.const cv_const).reg,
      fun x _ => hz.cAt_decode (by bill F) (by bill F) x⟩
  have d : a.Double p w q x := ⟨h, ho, hr, hp⟩
  obtain ⟨z, hz⟩ := d.identify.1
  refine ⟨z, ?_⟩
  change _ ∧ _ ∧ (P).Same univ x (decode (F.studio.X.val z), a.dslots (F.studio.X.val z))
  rw [hz]
  exact ⟨d.identify.2, d.response.1.symm, fun _ _ => congrFun d.response.2 _,
    fun _ hy => d.eq.symm (h.lab ▸ hy)⟩

end Air
end Take

/-! ## Assembly -/

/-- After solving, upgrade the wings by attaching a solution in the
exterior. This gives all background quality, not just geometry. -/
theorem Factory.air (F : Factory) {g : ℋ (Reel IdS)} (hg : F.studio.X.Con g F.star)
    {p : ℋ Line} (hc : Ev ((F.takes g).Cut p)) :
    ∃ w : ℋ Wings, Ev ((F.takes g).Air p w) := by
  obtain ⟨b, h, _⟩ := F.raw.good.attach (by bill F) (by bill F)
    (fun s => (F.raw.metric s).lower (by bill F))
    (fun s => (F.raw.reg s).lower (by bill F))
    (F.perturb_master hg (p := p) (hc.mono fun h => F.sound.master h))
  refine ⟨⟨b.g .outer, b.H⟩, ?_⟩
  evt [hc, h]
  obtain ⟨hb, hpost, hl, hp, hg, hm, -, he⟩ := h
  have ew : (⟨b.g .outer, b.H⟩ : Wings).wrap (decode g) = b.g := by
    funext s
    cases s
    · exact hg.symm
    rfl
  have e : (F.takes g).bg ⟨b.g .outer, b.H⟩ = b := by
    change Background.mk ⟨F.b.L, _, F.mark g, _⟩ (F.par F.index) = b
    rw [ew, ← hl, ← hm, ← hp]
  exact ⟨hc, e.symm ▸ hb, e.symm ▸ hpost, e.symm ▸ he F.raw.enhanced⟩

/-- Rendering: existence of enhanced controlled station given
the raw data and manufacturing setup in `Factory`. -/
public theorem Factory.render (F : Factory) :
    ∃ S : Station F.c, S.Good ∧ S.Enhanced ∧ S.Controlled := by
  have near := F.sound.near
  obtain ⟨g, p, hg, he⟩ := near.solve
  have hx := F.studio.strong_X.con hg
  have hc : Ev ((F.takes g).Cut p) := by
    evt [near.trial _ hx, F.late, he] with hz hi he
    exact ⟨hz, hi, he⟩
  obtain ⟨w, hw⟩ := F.air hx hc
  apply Ev.const_iff.mp
  evt [hw, near.control hg] with h gain
  obtain ⟨hd, hc⟩ := gain _ h.formal.parametrix
  exact ⟨_, h.station_good, h.enhanced,
    Cast.control h.station_good.host hd hc h.cast_air⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Render
