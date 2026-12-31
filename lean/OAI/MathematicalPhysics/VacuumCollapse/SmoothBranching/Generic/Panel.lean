module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabGenericMusic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Cover
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabGenericSenseTailCalc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Sense.Defs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Mark.Reader
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray

/-!
# The sensing plate on the ambient chart

Cf. Construct phase-variation primitives on link cuts. We vary the metric
and knobs on the panel, with a second field varying independently (after
wrapping). To get a smooth ambient primitive we use a smooth retraction
onto pinning. No need for convergence of detuning derivatives, or
differentiation with respect to phase at infinity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Panel

set_option autoImplicit false

@[expose] public section

noncomputable section
open SmoothBranching.Extensions

open Code _root_.Filter _root_.Set Bichar Sense
open Hb hiding Phase
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

/-- Panel with a wrapped field. -/
abbrev Desk (h : Panel) := h.Space × Tensor 0 h.M

def order (h : Panel) := h.j.depth + 5

lemma M_le (h : Panel) : h.order + 10 ≤ h.M := by
  unfold order M; have := h.j.loss_bound; omega

/-- One reading socket of a link. -/
structure Dial (h : Panel) where
  e : Code.Link
  s : End
  he : e ∈ h.j.c.links

variable {h : Panel}

namespace Dial

variable (d : Dial h)
def w := Socket.link d.e d.s
def n := d.w.bridge h.j.c
def b := h.kit.reader d.w

section
variable (x : h.Space)

def cell := (h.scan x).cell d.n
def U := (h.sample x).U d.w
def speed := h.z x (.speed d.n)
def event := linkEvent (h.z x) d.e
def cut := linkCut (h.z x) d.e
def time := h.z x (.linkTime d.e)
def loc := sp (d.event x)
def lamp := (h.sample x).cutPhase d.e d.s
def v := across (h.sample x) h.j.d d.e

/-- State in the local phase sheet. -/
def state (y : V 4) : Phase := (sp y, sp (grad (d.U x) y))

def pick := h.kit.pick h.j (h.metric x) d.w
def load (y : V 4) := (d.pick x y).loaded (d.cell x) h.j.P (h.metric x) d.s 0

lemma time_cut (y) : d.cut x y 0 = d.time x := by simp [cut,time,linkCut,linkEvent]
lemma sp_cut (y) : sp (d.cut x y) = d.loc x + y := by simp [loc,cut,event,linkCut,sp_add]
@[simp] lemma cut_zero : d.cut x 0 = d.event x := by simp [cut,event,linkCut]

end

lemma cut_tendsto {x : h.Space} : Tendsto (d.cut x) (𝓝 0) (𝓝 (d.event x)) := by
  rw [← d.cut_zero]
  exact continuousAt_const.add (continuousAt_const.tx continuousAt_id)

def dates := edge d.s h.j.P d.b.i
def plate (P : h.Desk → V 3 → ℝ) (q : h.Desk) : Plate :=
  ⟨h.metric q.1, unmask q.2, d.lamp q.1, P q⟩

/-- Local primitive choice. -/
structure Lit (q : h.Desk) (P : h.Desk → V 3 → ℝ) : Prop where
  cd : ContDiffAt ℝ (h.order+1) (fun z => P z.1 z.2) (q,0)
  valid : ∀ᶠ z in 𝓝 (q,0), h.d z.1.1 = 0 →
    (d.plate P z.1).Valid h.order d.dates (d.time z.1.1) (d.loc z.1.1) z.2

structure On (x : h.Space) (y : V 4) : Prop where
  active : h.kit.Active h.j (h.metric x) (h.z x) 0 d.w y
  speed : 0 < d.speed x
  df : DifferentiableAt ℝ (d.U x) y

lemma hw : d.w ∈ h.j.c.sockets := by simp [w,d.he]

lemma hn (hj : h.j.Good) : d.n ∈ h.j.c.nodes :=
  hj.valid.socket_bridge d.hw

lemma value (x y) :
    d.U x y = d.speed x * ((d.pick x y).value (d.cell x) h.j.P d.s 0 +
      h.j.P * h.z x (.offset d.n d.s)) := by
  change withClock _ _ _ _ (Reader.phase _ _ _ _ _ (opening _ 0 _) _) = _
  rw [opening_zero]; rfl

lemma pick_i (x y) : (d.pick x y).i = d.b.i := rfl

namespace On
variable {d} {x : h.Space} {y : V 4}
variable (p : d.On x y)
include p

lemma pass : d.b.Pass (d.cell x) h.j.P (h.metric x) d.s y :=
  p.active.pass

lemma valid : (d.pick x y).Valid (d.cell x) h.j.P (h.metric x) d.s :=
  p.pass.visible.valid

lemma pick_time : (d.pick x y).x.1 = y 0 :=
  Mark.reader_time p.pass

lemma direction : (d.pick x y).direction (d.cell x) h.j.P (h.metric x) d.s = normed (d.state x y) :=
  p.active.direction

lemma launched : d.state x y = rescale (d.speed x) (d.load x y) := by
  apply Prod.ext
  · exact (congrArg Prod.fst p.direction.symm : _)
  · have e := p.active.grad_U
    rw [opening_zero] at e
    change grad (d.U x) _ = d.speed x • cov _ _ (d.load x y) at e
    simp [state,e,cov,wav,sp_smul]

end On

lemma On.grad {d : Dial h} {x : h.Space} {a} (p : d.On x (d.cut x a)) :
    grad (d.lamp x) a = (d.state x (d.cut x a)).2 := by
  funext i
  change pd i (d.U x ∘ d.cut x) a = _
  rw [pd_comp p.df]
  · have := pd_tx (i := i) (g := id) (a := a) (differentiableAt_const 0) differentiableAt_id
    unfold cut linkCut
    change pd i (tx 0) a = _ at this
    rw [pd_const_add,this, pd_id, pd_const, tx_single_succ]
    rfl
  · exact ((differentiableAt_const 0).tx differentiableAt_id).const_add _

lemma On.plate {d : Dial h} {q : h.Desk} {a} (p : d.On q.1 (d.cut q.1 a)) (P) :
    (d.plate P q).state (d.loc q.1) a = d.state q.1 (d.cut q.1 a) :=
  Prod.ext (d.sp_cut q.1 a).symm p.grad

lemma On.lives [CellAPI] [TailAPI] {d : Dial h} {x : h.Space} {y}
    (p : d.On x y) (pin : (d.cell x).Pinned h.j.P (h.metric x)) (k : ℕ) :
    Lives (h.metric x) (y 0) (d.state x y) (d.dates k) := by
  rw [p.launched,lives_rescale p.speed,← p.pick_time]
  exact (edge_fact pin p.valid k).1

def observe (q : h.Desk) (k : ℕ) (a : V 3) : ℝ :=
  toll h.j.P d.s (d.cell q.1) (h.metric q.1) (unmask q.2)
    (d.pick q.1 (d.cut q.1 a)) k

lemma On.trunc {d : Dial h} {q : h.Desk} {a} (p : d.On q.1 (d.cut q.1 a)) (P) (k) :
    (d.plate P q).trunc d.dates (d.time q.1) (d.loc q.1) k a =
      d.speed q.1 * d.observe q k a := by
  rw [Plate.trunc,Plate.short,p.plate P,p.launched,action_rescale p.speed,
    ← d.time_cut q.1 a,← p.pick_time]
  rfl

end Dial

namespace Base

variable {Ω : Set (V 4)} {p : Program} {x : h.Space} (hx : h.Base x Ω p) (d : Dial h)
include hx

lemma speed_cd : ContDiff ℝ h.M d.speed := hx.z_cd _

lemma speed_pos : 0 < d.speed x :=
  hx.mounted.calibrated.margins.speed _ (d.hn hx.works.job)

lemma event_cd : ContDiff ℝ h.M d.event :=
  (hx.z_cd _).tx (contDiff_pi.mpr (fun _ => hx.z_cd _))

lemma cut_cd : ContDiff ℝ h.M (fun z : h.Space × V 3 => d.cut z.1 z.2) :=
  ((hx.event_cd d).comp contDiff_fst).add (contDiff_const.tx contDiff_snd)

variable [MarkAPI]

lemma u_cd : ContDiffAt ℝ (h.order + 10 : ℕ) (fun z => d.U z.1 z.2) (x, d.event x) :=
  (hx.sample_cd.U _ d.hw).contDiffAt.of_le (Nat.cast_le.mpr (by unfold order; omega))

lemma lamp_cd : ContDiffAt ℝ (h.order + 10 : ℕ) (fun z => d.lamp z.1 z.2) (x,0) := by
  have hu := hx.u_cd d
  rw [← d.cut_zero x] at hu
  exact hu.comp (f := fun z => (z.1,d.cut z.1 z.2)) (x,0) (contDiffAt_fst.prodMk
    (((hx.cut_cd d).of_le (Nat.cast_le.mpr h.M_le)).contDiffAt))

lemma on : ∀ᶠ z in 𝓝 (x,d.event x), d.On z.1 z.2 := by
  filter_upwards [hx.run.active _ d.hw,
    continuousAt_fst.eventually ((hx.speed_cd d).continuous.continuousAt.eventually
      (eventually_gt_nhds (hx.speed_pos d))),
    (hx.u_cd d).eventually (by simp [-Nat.cast_add])] with z ha hs cd
  exact ⟨ha,hs,(cd.differentiableAt (by norm_cast)).comp z.2
    (f := fun y => (z.1,y)) (by fun_prop)⟩

lemma on_cut : ∀ᶠ z in 𝓝 (x,0), d.On z.1 (d.cut z.1 z.2) := by
  have hon := hx.on d
  rw [← d.cut_zero x] at hon
  exact ((continuousAt_fst (p := (x,0))).prodMk
    (hx.cut_cd d).continuous.continuousAt).eventually hon

lemma pinned : ∀ᶠ y in 𝓝 x, h.d y = 0 → (d.cell y).Pinned h.j.P (h.metric y) :=
  hx.pinned_near.mono fun _ k eq => k eq _ (d.hn hx.works.job)

lemma state_cd :
    ContDiffAt ℝ (h.order + 1 : ℕ) (fun z => d.state z.1 z.2) (x,d.event x) := by
  apply contDiffAt_snd.sp.prodMk
  apply ContDiffAt.sp
  refine contDiffAt_pi.mpr fun i => ?_
  change ContDiffAt ℝ _ (fun z : h.Space × V 4 => fderiv ℝ (d.U z.1) z.2 (Pi.single i 1)) _
  exact (((hx.u_cd d).comp (f := fun z : (_ × _) × V 4 => (z.1.1,z.2))
    ((x,d.event x),d.event x) (contDiffAt_fst.fst.prodMk contDiffAt_snd)).fderiv
      (f := fun z => d.U z.1) (m := (h.order + 1 : ℕ)) contDiffAt_snd (by norm_cast; omega)).clm_apply contDiffAt_const

lemma load_cd :
    ContDiffAt ℝ (h.order + 1 : ℕ) (fun z => d.load z.1 z.2) (x,d.event x) := by
  have hs := hx.state_cd d
  have v : ContDiffAt ℝ (h.order + 1 : ℕ) (fun z => (d.speed z.1)⁻¹) (x,d.event x) :=
    ContDiffAt.inv (((hx.speed_cd d).of_le (Nat.cast_le.mpr
      (by have := h.M_le; omega))).contDiffAt.comp _ contDiffAt_fst) (hx.speed_pos d).ne'
  apply (hs.fst.prodMk (v.smul hs.snd)).congr_of_eventuallyEq
  filter_upwards [hx.on d] with z hz
  change _ = rescale _ _
  rw [hz.launched,← rescale_mul, inv_mul_cancel₀ hz.speed.ne',rescale_one]

lemma flight :
    Flight (h.order+1) h.j.P d.s d.b.i (d.cell ∘ Prod.fst) (h.metric ∘ Prod.fst)
      (x,d.event x) (fun z => d.pick z.1 z.2) where
  valid := (hx.on d).mono fun _ k => ⟨d.pick_i .., k.valid⟩
  coord := ((hx.run.pick _ d.hw).contDiffAt).of_le
    (Nat.cast_le.mpr (by unfold order; omega))
  loaded := hx.load_cd d

lemma cell_plot :
    TendsCellAt (h.order + 4) (⊥ : Filter Unit) (fun _ => d.cell) d.cell x :=
  (hx.run.detunePlot.cell _ (d.hn hx.works.job)).of_le (by unfold order; omega)

lemma span : ∃ v, fderiv ℝ (d.lamp x) 0 v = 1 := by
  have a := (hx.on_cut d).self_of_nhds
  have sl : Sliced (h.metric x (d.cut x 0)) := hx.sliced _ (by
    rw [d.cut_zero]
    exact interior_subset (MarkAPI.event_in hx.works hx.mounted.accepts
      (w := .link d.e) (by simp [d.he])))
  have ne : grad (d.lamp x) 0 ≠ 0 :=
    a.grad ▸ ((optical_iff sl).mp a.active.optical).2
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  change fderiv ℝ (d.lamp x) 0 (Pi.single i 1) ≠ 0 at hi
  refine ⟨(fderiv ℝ (d.lamp x) 0 (Pi.single i 1))⁻¹ • (Pi.single i 1 : V 3),?_⟩
  rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hi]

lemma rapid (fast : 4 ≤ h.j.d.rate d.n - h.j.d.gap) : Rapid h.j.P (d.cell x) := by
  refine Rapid.of_pinched ?_ hx.works.job.1 fast
  have mem : (d.cell x).chart.blocks ∈ h.j.tests d.n := by
    rw [← hx.works.tests _ (d.hn hx.works.job)]
    exact interior_subset ((hx.pinned d).self_of_nhds hx.d_zero).valid.chart.dynamics.tests
  exact mem hx.top

end Base

lemma fields (q : h.Desk) :
    FieldsAt (h.order + 4) (fun z => h.metric z.1) (fun z => unmask z.2) q := by
  have le : h.order + 4 ≤ h.M := by have := h.M_le; omega
  exact ⟨fun z => z.1.1.shape.symm,
    fun _ => ((h.metric_cd.of_le (Nat.cast_le.mpr le)).comp
      (contDiff_fst.fst.prodMk contDiff_snd)).contDiffAt,
    fun _ => ((cd_unmask.of_le (Nat.cast_le.mpr le)).comp
      (contDiff_fst.snd.prodMk contDiff_snd)).contDiffAt⟩

namespace Base

variable [MarkAPI]
  {Ω : Set (V 4)} {p : Program} {q : h.Desk} (hx : h.Base q.1 Ω p) (d : Dial h)
include hx

lemma trail {r : h.Desk → h.Desk} (hr : ContDiffAt ℝ (h.order + 4 : ℕ) r q)
    (eq : r q = q) (pin : ∀ᶠ y in 𝓝 q, h.d (r y).1 = 0)
    (rapid : Rapid h.j.P (d.cell q.1)) :
    TrailAt (h.order + 1) h.j.P (fun z => d.cell (r z).1)
      (fun z => h.metric (r z).1) (fun z => unmask (r z).2) q where
  order := by omega
  plot := by
    have t := hx.cell_plot d
    rw [← eq] at t
    exact t.precomp (f₀ := fun z => (r z).1) hr.fst.tendsCAt
  pinned := by
    have t := hx.pinned d
    rw [← eq] at t
    exact ((hr.continuousAt.fst.eventually t).and pin).mono fun _ k => k.1 k.2
  fields := (hr.eventually (by simp [-Nat.cast_add])).mono fun _ h => (fields _).precomp h
  rapid := by rwa [eq]
  echo s i z := tends_echoed (hr.snd.of_le (by norm_cast; omega)) (by
    have := h.M_le; norm_cast; omega) hx.works.job.1 s i z

variable [CellAPI] [TailAPI] [BridgeAPI] [ShrinkAPI]

lemma primitive (rapid : Rapid h.j.P (d.cell q.1)) :
    ∃ P : h.Desk → V 3 → ℝ,
      ContDiffAt ℝ (h.order + 1 : ℕ) (fun z => P z.1 z.2) (q,0) ∧
      ∀ᶠ z in 𝓝 (q,0), h.d z.1.1 = 0 →
        PrimitiveAt (d.lamp z.1.1) (d.observe z.1) (P z.1) z.2 := by
  obtain ⟨r,hr,e⟩ := hx.retract
  let π (z : h.Desk) : h.Desk := (r z.1,z.2)
  have eq : r q.1 = q.1 := e.self_of_nhds.2 hx.d_zero
  have eq' : π q = q := Prod.ext eq rfl
  have cd : ContDiffAt ℝ (h.order + 4 : ℕ) π q :=
    ((hr.of_le (Nat.cast_le.mpr (by unfold order; omega))).comp _ contDiffAt_fst).prodMk contDiffAt_snd
  have trail := hx.trail d cd eq' ((continuousAt_fst.eventually e).mono fun _ k => k.1) rapid
  let f (z : h.Desk × V 3) := ((π z.1).1, d.cut (π z.1).1 z.2)
  have cf : ContDiffAt ℝ (h.order + 1 : ℕ) (fun z => ((π z.1).1,z.2)) (q,(0:V 3)) :=
    (((cd.fst.comp (f := Prod.fst) (q,0) contDiffAt_fst).prodMk contDiffAt_snd)).of_le
      (by norm_cast; omega)
  have ef : f (q,0) = (q.1,d.event q.1) := by simp [f,eq']
  have fcd : ContDiffAt ℝ (h.order + 1 : ℕ) f (q,0) :=
    cf.fst.prodMk (((hx.cut_cd d).of_le (Nat.cast_le.mpr (by have := h.M_le; omega))).comp_contDiffAt _ cf)
  have fl := hx.flight d
  rw [← ef] at fl
  have lu := hx.lamp_cd d
  have su := hx.span d
  rw [← eq'] at lu su
  obtain ⟨P,hP,prim⟩ := trail.primitive (u := fun z => d.lamp (π z).1) (fl.precomp fcd)
    ((lu.of_le (by norm_cast; omega)).comp (f := fun z => ((π z.1).1,z.2)) (q,0) cf) su (by
      have hs := (hx.speed_cd d).continuous.continuousAt.eventually
        (eventually_gt_nhds (hx.speed_pos d))
      rw [← eq'] at hs
      filter_upwards [continuousAt_fst.eventually (cf.fst.continuousAt.eventually hs)] with z hz
      intro hh
      change d.U _ _ = d.U _ _ at hh
      rw [d.value,d.value] at hh
      exact add_right_cancel (mul_left_cancel₀ hz.ne' hh))
  refine ⟨P,hP,?_⟩
  filter_upwards [prim,continuousAt_fst.fst.eventually e] with z hz hr
  intro pin
  change PrimitiveAt (d.lamp (π z.1).1) (d.observe (π z.1)) _ _ at hz
  rwa [show π z.1 = z.1 from Prod.ext (hr.2 pin) rfl] at hz

/-- Existence of the local smooth reading. -/
lemma lit (rapid : Rapid h.j.P (d.cell q.1)) :
    ∃ P, d.Lit q P := by
  obtain ⟨f,c,prim⟩ := hx.primitive d rapid
  let P (z : h.Desk) := d.speed z.1 • f z
  have le : (h.order : ℕ∞ω) + 1 ≤ h.M := by have := h.M_le; norm_cast; omega
  have cd : ContDiffAt ℝ (h.order + 1) (fun z => P z.1 z.2) (q,0) := by
    push_cast at c
    exact (((hx.speed_cd d).of_le le).comp_contDiffAt _ contDiffAt_fst.fst).smul c
  refine ⟨P, cd, ?_⟩
  have t := (continuousAt_fst (p := (q,(0:V 3)))).fst.prodMk continuousAt_snd
  filter_upwards [prim,t.fst.eventually (hx.pinned d),
    t.eventually ((hx.lamp_cd d).eventually (by simp [-Nat.cast_add])),
    cd.eventually (by rw [← Nat.cast_one, ← Nat.cast_add]; simp [-Nat.cast_add]),
    t.eventually (hx.on_cut d).eventually_nhds] with z pr pin cl cp act
  intro fix
  refine ⟨by unfold order; omega, z.1.1.1.cd.of_le le,
    (cd_unmask.of_le le).comp (contDiff_const.prodMk contDiff_id),
    z.1.1.1.shape.symm,unmask_symm _,?_,?_,fun n => ?_,?_⟩
  · exact (cl.of_le (by norm_cast; omega)).comp (f := fun y => (z.1.1,y)) _
      (contDiffAt_const.prodMk contDiffAt_id)
  · exact cp.comp (f := fun y => (z.1,y)) _ (contDiffAt_const.prodMk contDiffAt_id)
  · have a : d.On z.1.1 (d.cut z.1.1 z.2) := act.self_of_nhds
    rw [a.plate P, ← d.time_cut _ z.2]
    exact a.lives (pin fix) _
  · refine ((pr fix).const_smul (d.speed z.1.1)).congr fun n => ?_
    filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually act] with y a
      using (Dial.On.trunc (q := z.1) a P n).symm

end Base

namespace Dial

variable (d : Dial h)

def trace (x : h.Space) (y : V 4) (t : ℝ) :=
  tx t (ray (h.metric x) (y 0) (d.state x y) t).1

/-- Travel within a local phase sheet. -/
structure Roll (x : h.Space) (y : V 4) (t : ℝ) : Prop where
  on : d.On x (d.trace x y t)
  lives : Lives (h.metric x) (y 0) (d.state x y) t
  label : d.U x (d.trace x y t) = d.U x y
  phase : d.state x (d.trace x y t) = ray (h.metric x) (y 0) (d.state x y) t

lemma On.roll [CellAPI] {d} {x : h.Space} {y t}
    (p : On d x y) (v : (d.cell x).Valid h.j.P (h.metric x))
    (l : Lives (h.metric x) (y 0) (d.state x y) t)
    (a : d.On x (d.trace x y t))
    (r : dist ((d.pick x y).atTime t).x d.b.center ≤ d.b.r) :
    d.Roll x y t := by
  obtain ⟨_, e⟩ := ((CellAPI.facts v).good p.valid.good).time_loaded (t := t)
    (p.valid.onClock ⟨le_rfl,v.chart.bound.le⟩) (by rwa [p.pick_time,p.direction,lives_normed])
  rw [p.pick_time] at e
  have hit : d.pick x (d.trace x y t) = (d.pick x y).atTime t := by
    refine (a.pass.invert ?_ r ?_).symm
    · rfl
    rw [trace,p.launched,ray_rescale p.speed,load,← e]
    rfl
  refine ⟨a,l,?_,?_⟩
  · rw [d.value,d.value,hit]; rfl
  · rw [a.launched,p.launched,ray_rescale p.speed,load,hit,e]; rfl

end Dial

lemma fields_along {x : h.Space} {s e t} (l : Lives (h.metric x) s e t) {k : ℕ∞ω}
    (hk : k ≤ h.M := by have := h.M_le; norm_cast; omega) :
    Along (h.metric x) s e t (fun z => FamilyAt k h.metric (x,z)) :=
  fun _ hu => ⟨h.metric_cd.contDiffAt.of_le hk,
    (h.metric_cd.contDiffAt.continuousAt.eventually
      (l.sub hu).finish.1.sliced.eventually_symm).mono fun y hy => hy (y.1.1.shape.symm _)⟩

lemma trace_aux {x : h.Space} (d : Dial h) {y : V 4} {t : ℝ}
    (c : ContinuousAt (fun z => d.state z.1 z.2) (x,y))
    (l : Lives (h.metric x) (y 0) (d.state x y) t) :
    ContinuousAt (fun z => d.trace z.1.1 z.1.2 z.2) ((x,y),t) ∧
    ∀ᶠ z in 𝓝 ((x,y),t), Lives (h.metric z.1.1) (z.1.2 0) (d.state z.1.1 z.1.2) z.2 := by
  have hz : ContinuousAt (fun z => (z.1.1,z.1.2 0,d.state z.1.1 z.1.2,z.2)) ((x,y),t) :=
    continuousAt_fst.fst.prodMk (((continuous_apply _).continuousAt.comp
      continuousAt_fst.snd).prodMk ((c.comp (x := ((x,y),t)) (f := Prod.fst) continuousAt_fst).prodMk continuousAt_snd))
  exact ⟨continuousAt_snd.tx (ContinuousAt.fst ((l.cd_param (k := 1) le_rfl (by decide)
      (fields_along l)).continuousAt.tendsto.comp hz : _)),
    hz.eventually (l.eventually_param (fields_along l))⟩

lemma Dial.trace_self (d : Dial h) (x y) : d.trace x y (y 0) = y := by
  simp [trace,state]

namespace Base
variable [MarkAPI] [CellAPI] [TailAPI] {Ω : Set (V 4)} {p : Program}
  {x : h.Space} (hx : h.Base x Ω p) (d : Dial h)
include hx

lemma lives_self :
    Lives (h.metric x) (d.event x 0) (d.state x (d.event x)) (d.event x 0) :=
  ((hx.on d).self_of_nhds.lives ((hx.pinned d).self_of_nhds hx.d_zero) 0).sub left_mem_uIcc

lemma rolls :
    ∀ᶠ z in 𝓝 ((x,d.event x),d.event x 0),
      h.d z.1.1 = 0 → d.Roll z.1.1 z.1.2 z.2 := by
  obtain ⟨c,l⟩ := trace_aux d (hx.state_cd d).continuousAt (hx.lives_self d)
  have on := hx.on d
  have a := on.self_of_nhds
  have t := ((continuousAt_fst.fst.prodMk c).eventually
    (show _ from d.trace_self x (d.event x) ▸ on))
  have q : Tendsto (fun z => ((d.pick z.1.1 z.1.2).atTime z.2).x)
      (𝓝 ((x,d.event x),d.event x 0)) (𝓝 (d.pick x (d.event x)).x) := by
    rw [← Prod.eta (d.pick x (d.event x)).x]
    rw [a.pick_time]
    exact continuousAt_snd.tendsto.prodMk_nhds ((hx.flight d).coord.continuousAt.snd.tendsto.comp continuousAt_fst)
  filter_upwards [l,continuousAt_fst.eventually on,t,
    continuousAt_fst.fst.eventually (hx.pinned d),
    q.eventually (Metric.isOpen_ball.eventually_mem a.pass.near)]
    with z l az b pin r
  exact fun det => az.roll (pin det).valid l b (Metric.mem_ball.mp r).le

end Base

namespace Base

variable {Ω : Set (V 4)} {p : Program} {x : h.Space}
  (hx : h.Base x Ω p) (d : Dial h)
include hx

lemma time : d.event x 0 = p.time d.w.cord :=
  hx.mounted.represents.compatible (.linkTime d.e) (h.j.mem_keys.mpr (.inl d.he)) not_false

lemma time_inside : d.event x 0 ∈ Ioo 0 h.j.P :=
  hx.mounted.calibrated.margins.ordered.links _ d.he

lemma inv : (fderiv ℝ ((h.sample x).linkCoords h.j.d d.e) 0).IsInvertible :=
  ⟨(LinearEquiv.ofBijective _ (hx.mounted.calibrated.margins.link _ d.he)).toContinuousLinearEquiv,
    rfl⟩

lemma v_eq : fderiv ℝ ((h.sample x).linkCoords h.j.d d.e) 0 (d.v x) = Pi.single 1 1 :=
  (hx.inv d).self_apply_inverse _

lemma v_ne : d.v x ≠ 0 := by
  intro H
  have e := congrFun (hx.v_eq d) 1
  simp [H] at e

variable [MarkAPI]

lemma normed_state : normed (d.state x (d.event x)) = p.ray d.w.cord :=
  (hx.on d).self_of_nhds.direction.symm.trans (hx.mounted.represents.ray _ d.hw)

lemma transv [ReadingAPI] : fderiv ℝ (d.lamp x) 0 (d.v x) = 0 := by
  have reg : (h.sample x).Regular h.j := hx.run.regular.self_of_nhds
  have e : grad (d.U x) (d.event x) =
      grad ((h.sample x).U (.link d.e .stable)) (linkEvent (h.sample x).z d.e) := by
    obtain ⟨e,s,he⟩ := d
    cases s
    · rfl
    · exact ReadingAPI.link_grad hx.works.job reg hx.mounted.calibrated.rows he
  have g := (hx.on_cut d).self_of_nhds.grad
  change grad (d.lamp x) 0 = sp (grad (d.U x) (d.cut x 0)) at g
  have cc := hx.v_eq d
  rw [ReadingAPI.fderiv_linkCoords hx.works.job reg d.he] at cc
  rw [← grad_dot,g,d.cut_zero,e]
  exact congrFun cc 0

lemma trace (t) : d.trace x (d.event x) t = p.point (h.metric x) d.w.cord t := by
  rw [Dial.trace,Program.point,← hx.time d, ← hx.normed_state d]
  exact congrArg (fun z => tx t z.1) (pRay_normed (h.metric x) (d.event x 0) _ t).symm

end Base

/-- `t` is on the far side of `A` (towards the bridge). -/
def Dial.beyond (d : Dial h) (A t : ℝ) := 0 ≤ signed d.s (t - A)

namespace Dial.beyond

variable {d : Dial h} {A t u : ℝ}

lemma refl (d : Dial h) (A) : d.beyond A A := by
  unfold beyond; cases d.s <;> simp [signed]

lemma trans (ha : d.beyond A t) (hb : d.beyond t u) : d.beyond A u := by
  unfold beyond at *
  cases e : d.s <;> simp [e,signed] at *
  · exact ha.trans hb
  · exact hb.trans ha

lemma sub (ha : d.beyond A t) (hu : u ∈ uIcc A t) : d.beyond A u := by
  unfold beyond at *
  cases e : d.s <;> simp [e,signed] at *
  · exact ((uIcc_of_le ha) ▸ hu : u ∈ Icc A t).1
  · exact ((uIcc_of_ge ha) ▸ hu : u ∈ Icc t A).2

end Dial.beyond

lemma edge_top {p : ℝ} (hp : 0 < p) (i) : Tendsto (edge .stable p i) atTop atTop := by
  unfold edge
  simpa [End.reach] using
    (tendsto_atTop_add_const_left atTop (i : ℝ) tendsto_natCast_atTop_atTop).atTop_mul_const hp

lemma edge_bot {p : ℝ} (hp : 0 < p) (i) : Tendsto (edge .unstable p i) atTop atBot := by
  unfold edge
  simpa [End.reach, sub_eq_add_neg] using
    (tendsto_atBot_add_const_left atTop (i : ℝ)
      (tendsto_neg_atBot_iff.mpr tendsto_natCast_atTop_atTop)).atBot_mul_const hp

namespace Base

variable {Ω : Set (V 4)} {p : Program} {x : h.Space}
  (hx : h.Base x Ω p) (d : Dial h)
include hx

lemma dates_far (A) : ∀ᶠ n in atTop, d.beyond A (d.dates n) := by
  unfold Dial.beyond Dial.dates
  cases d.s <;> simp [signed,-eventually_atTop]
  · exact edge_top hx.works.job.1 _ |>.eventually (eventually_ge_atTop A)
  · exact edge_bot hx.works.job.1 _ |>.eventually (eventually_le_atBot A)

lemma mem_half {t} : t ∈ p.half d.w ↔ d.beyond (d.time x) t := by
  rw [Program.half,← hx.time d]; rfl

variable [MarkAPI] [CellAPI] [TailAPI]

lemma lives {t} (ht : d.beyond (d.time x) t) :
    Lives (h.metric x) (d.time x) (d.state x (d.event x)) t := by
  obtain ⟨n,hn⟩ := (hx.dates_far d t).exists
  exact ((hx.on d).self_of_nhds.lives ((hx.pinned d).self_of_nhds hx.d_zero) n).sub
    (Mark.half_between _ ht hn)

end Base

def Dial.foot (d : Dial h) (x : h.Space) :=
  ray (h.metric x) (d.time x) (d.state x (d.event x))

namespace Base
variable [MarkAPI] [CellAPI] [TailAPI] {Ω : Set (V 4)} {p : Program}

lemma through {x : h.Space} (hx : h.Base x Ω p) (d : Dial h) {A t}
    (ha : d.beyond (d.time x) A) (ht : d.beyond A t)
    {S : Set (V 4)} (he : ∀ u, d.beyond A u → p.point (h.metric x) d.w.cord u ∈ S) :
    Through (h.metric x) S A (d.foot x A) t := by
  have la := hx.lives d ha
  refine ⟨la.changeStart (hx.lives d (ha.trans ht)), fun u hu => ?_⟩
  have f := ht.sub hu
  rw [Dial.foot,la.comp (hx.lives d (ha.trans f))]
  change d.trace x (d.event x) u ∈ S
  exact hx.trace d u ▸ he u f

end Base

namespace Base
variable {Ω : Set (V 4)} {p : Program} {q : h.Desk}
  (hx : h.Base q.1 Ω p) (d : Dial h) {P : h.Desk → V 3 → ℝ}
include hx

lemma valid (lit : d.Lit q P) :
    ∀ᶠ y in 𝓝 0, (d.plate P q).Valid h.order d.dates (d.time q.1) (d.loc q.1) y :=
  ((continuousAt_const.prodMk continuousAt_id).eventually lit.valid).mono fun _ h => h hx.d_zero

variable [MarkAPI]

lemma center (P) : (d.plate P q).state (d.loc q.1) 0 = d.state q.1 (d.event q.1) :=
  ((hx.on_cut d).self_of_nhds.plate P).trans (congrArg _ (d.cut_zero _))

lemma foot (P A) :
    (d.plate P q).emit A (d.time q.1) (d.loc q.1) 0 0 = d.foot q.1 A := by
  simp [Plate.emit,Plate.run,hx.center,Dial.foot]
  rfl

lemma dock [ReadingAPI] [CellAPI] [TailAPI] (lit : d.Lit q P) {A}
    (ha : d.beyond (d.time q.1) A) :
    (d.plate P q).Dock h.order d.dates A (d.time q.1) (d.loc q.1) (d.v q.1) :=
  ⟨hx.valid d lit, by rw [hx.center]; exact hx.lives d ha, hx.transv d⟩

end Base

/-- Quiet on the half track from `A` out towards this dial's bridge. -/
structure Dial.Mute (d : Dial h) (p : Program) (W : Set Socket) (A : ℝ) (q r : h.Desk) :
    Prop where
  hush : h.Hushed W q.1 r.1
  quiet : Quiet h.j p W (h.metric q.1) (h.metric r.1)
  along : ∀ t, d.beyond A t →
    h.metric q.1 =ᶠ[𝓝 (p.point (h.metric q.1) d.w.cord t)] h.metric r.1
  mode : ∀ t, d.beyond A t →
    unmask q.2 =ᶠ[𝓝 (p.point (h.metric q.1) d.w.cord t)] unmask r.2

namespace Base
variable {Ω : Set (V 4)} {p : Program}

lemma seam {x : h.Space} (hx : h.Base x Ω p) (d : Dial h) {A} (a : A ∈ Ioo 0 h.j.P) :
    d.beyond A (d.b.i * h.j.P) := by
  have hp : h.j.P ≤ h.kit.depth * h.j.P :=
    le_mul_of_one_le_left hx.works.job.1.le (by have := hx.works.depth; norm_cast; omega)
  rw [Dial.b, hx.works.seam _ d.hw]
  change 0 ≤ signed d.s ((h.kit.seam d.s : ℝ) * _ - _)
  cases d.s
  · simpa [signed, MarkKit.seam] using a.2.le.trans hp
  · simp [signed,MarkKit.seam]
    exact add_nonneg a.1.le (hx.works.job.1.le.trans hp)

variable [MarkAPI] [CellAPI] [TailAPI]
  {q : h.Desk} (hx : h.Base q.1 Ω p) (d : Dial h) {A : ℝ} {W : Set Socket}
include hx

/-- Half-track privacy at a time A shortly bridge-ward from the socket,
even when the metric changes between A and socket. Chirality matters
here (seam must lie beyond A). -/
lemma pre_privacy [BridgeAPI] [TransferAPI] (a : d.beyond (d.time q.1) A)
    (ai : A ∈ Ioo 0 h.j.P) (roll : d.Roll q.1 (d.event q.1) A)
    (on : ∀ᶠ x in 𝓝 q.1, d.On x (d.trace q.1 (d.event q.1) A)) :
    ∀ᶠ r in 𝓝 q, d.Mute p W A q r →
      d.U r.1 =ᶠ[𝓝 (d.trace q.1 (d.event q.1) A)] d.U q.1 := by
  let y := d.trace q.1 (d.event q.1) A
  have ey : y 0 = A := rfl
  have pin := (hx.pinned d).self_of_nhds hx.d_zero
  have hn := d.hn hx.works.job
  let l := 𝓝[{r | d.Mute p W A q r}] q
  have m : ∀ᶠ r in l, d.Mute p W A q r := self_mem_nhdsWithin
  have t : Tendsto Prod.fst l (𝓝 q.1) := continuousAt_fst.continuousWithinAt
  have same : ∀ᶠ r in l, d.b.phase (d.cell q.1) h.j.P (h.metric q.1) d.s 0 =ᶠ[𝓝 y]
      d.b.phase (d.cell r.1) h.j.P (h.metric r.1) d.s 0 := by
    refine Mark.reader_privacy pin roll.on.pass (hx.seam d ai)
      (((hx.cell_plot d).box₀.of_le (by omega)).reindex t) ?_
    filter_upwards [m,t.eventually on,t.eventually (hx.pinned d)] with r hr o p'
    refine ⟨p' hr.hush.detune,o.pass,(hr.hush.priv.bridge _ hn).symm,rfl,rfl,
      ⟨(pin.valid.bridge pin.zero).lives, fun t ht => ?_⟩,?_⟩
    · rw [show (d.cell q.1).dir 0 = p.bridge d.n from hx.mounted.represents.bridge _ hn]
      rw [uIcc_of_le hx.works.job.1.le] at ht
      exact hr.quiet.bridges _ hn _ ht
    · change (d.pick q.1 y).half _ _ _ _ _
      unfold Address.half
      rw [roll.on.direction,roll.on.pick_time,roll.phase]
      intro t ht
      rw [through_normed]
      exact hx.through d a ht hr.along
  apply eventually_nhdsWithin_iff.mp
  filter_upwards [m,same] with r hr hs
  filter_upwards [hs] with z hz
  rw [d.value,d.value,Dial.speed,Dial.speed,hr.hush.z]
  congr 2
  exact hz.symm

lemma mute_raw (a : d.beyond (d.time q.1) A)
    {r} (hr : d.Mute p W A q r) (P) :
    ∀ᶠ n in atTop, (d.plate P q).raw d.dates A n =ᶠ[𝓝 (d.foot q.1 A)]
      (d.plate P r).raw d.dates A n := by
  filter_upwards [hx.dates_far d A] with n hn
  have hm := hx.through d (S := {y | h.metric q.1 =ᶠ[𝓝 y] h.metric r.1}) a hn hr.along
  have hf := hx.through d (S := {y | unmask q.2 =ᶠ[𝓝 y] unmask r.2}) a hn hr.mode
  exact Plate.raw_agree hm.1 hm.2 hf.2

end Base

namespace Dial.Roll

variable {d : Dial h} {q : h.Desk} {P : h.Desk → V 3 → ℝ}

lemma hit {y} (a : d.Roll q.1 y (d.time q.1))
    (v : (d.plate P q).Valid h.order d.dates (d.time q.1) (d.loc q.1)
      (sp (d.trace q.1 y (d.time q.1)) - d.loc q.1)) :
    (d.plate P q).Hit h.order d.dates (y 0) (d.time q.1) (d.loc q.1)
      (d.state q.1 y) (d.U q.1 y) := by
  let x := (d.plate P q).foot (y 0) (d.time q.1) (d.loc q.1) (d.state q.1 y)
  let z := d.trace q.1 y (d.time q.1)
  have ex : x = sp z - d.loc q.1 := by simp [x,Plate.foot,z,Dial.trace]; rfl
  have e : d.cut q.1 x = z := by
    calc
      _ = tx (d.cut q.1 x 0) (sp (d.cut q.1 x)) := by simp
      _ = tx (z 0) (sp z) := by rw [d.time_cut,d.sp_cut,ex,add_sub_cancel]; rfl
      _ = z := by simp
  have hx : d.On q.1 (d.cut q.1 x) := by rw [e]; exact a.on
  refine ⟨?_,a.lives,?_,?_⟩
  · change Plate.Valid _ _ _ _ _ x
    rw [ex]
    exact v
  · rw [hx.plate,e]
    exact a.phase.symm
  · change d.U _ (d.cut q.1 x) = _
    rw [e]
    exact a.label

lemma grad_congr {n} {f g : V n → ℝ} {x} (h : f =ᶠ[𝓝 x] g) :
    grad f x = grad g x := by
  funext i
  change fderiv ℝ f x _ = fderiv ℝ g x _
  rw [h.fderiv_eq]

lemma return_hit {x A} (on : d.On q.1 (d.cut q.1 x)) (a : d.Roll q.1 (d.cut q.1 x) A)
    {r : h.Desk} (e : h.z r.1 = h.z q.1) {y}
    (ey : d.trace q.1 (d.cut q.1 x) A = y)
    (priv : d.U r.1 =ᶠ[𝓝 y] d.U q.1)
    (hit : (d.plate P r).Hit h.order d.dates (y 0) (d.time r.1) (d.loc r.1)
      (d.state r.1 y) (d.U r.1 y)) :
    (d.plate P r).Hit h.order d.dates A (d.time q.1) (d.loc q.1)
      ((d.plate P q).emit A (d.time q.1) (d.loc q.1) 0 x) ((d.plate P q).u x) := by
  subst y
  rw [show d.loc r.1 = d.loc q.1 by simp [loc,event,e],
    show d.time r.1 = d.time q.1 by simp [time,e],priv.eq_of_nhds,a.label,
    show d.state r.1 _ = d.state q.1 _ from Prod.ext rfl (congrArg sp (grad_congr priv)),
    a.phase,d.time_cut] at hit
  simp [Plate.emit,Plate.run,on.plate P]
  exact hit

end Dial.Roll

namespace Base
variable [MarkAPI] [CellAPI] [TailAPI] {Ω : Set (V 4)} {p : Program}
  {q : h.Desk} (hx : h.Base q.1 Ω p) (d : Dial h) {P : h.Desk → V 3 → ℝ}
include hx

lemma hits (lit : d.Lit q P) :
    ∀ᶠ z in 𝓝 (q,d.event q.1), h.d z.1.1 = 0 →
      (d.plate P z.1).Hit h.order d.dates (z.2 0) (d.time z.1.1) (d.loc z.1.1)
        (d.state z.1.1 z.2) (d.U z.1.1 z.2) := by
  let u := d.event q.1
  have ce := ((hx.event_cd d).continuous.tendsto q.1).comp
    (continuousAt_fst (p := (q,u))).fst
  have t := ((continuousAt_fst (p := (q,u))).fst.prodMk continuousAt_snd).tendsto.prodMk_nhds
    ((continuous_apply 0).continuousAt.tendsto.comp ce)
  have tr := (trace_aux _ (hx.state_cd d).continuousAt
    (hx.lives_self d)).1.tendsto.comp t
  have c : Tendsto (fun z => sp (d.trace z.1.1 z.2 (d.time z.1.1)) - d.loc z.1.1)
      (𝓝 (q,u)) (𝓝 0) := by
    rw [← sub_self (sp u)]
    have s := (continuousAt_id (x := u)).sp.tendsto
    change Tendsto _ _ (𝓝 (d.trace _ u (u 0))) at tr
    rw [d.trace_self] at tr
    exact (s.comp tr).sub (s.comp ce)
  filter_upwards [t.eventually (hx.rolls d),
    (continuousAt_fst.tendsto.prodMk_nhds c).eventually lit.valid] with z a v
  exact fun e => (a e).hit (v e)

/-- Thus short probes preserve attachment as required for plate
comparison, including when phase *does* change at the socket. -/
lemma attaches [BridgeAPI] [TransferAPI] (lit : d.Lit q P) (W : Set Socket) :
    ∀ᶠ A in 𝓝 (d.time q.1), d.beyond (d.time q.1) A →
      ∀ᶠ r in 𝓝 q, d.Mute p W A q r →
        (d.plate P q).Attached (d.plate P r) h.order d.dates A (d.time q.1) (d.loc q.1) := by
  let u := d.event q.1
  have tu : Tendsto (d.trace q.1 u) (𝓝 (d.time q.1)) (𝓝 u) := by
    conv_rhs => rw [← d.trace_self q.1 u]
    exact ((trace_aux d (hx.state_cd d).continuousAt (hx.lives_self d)).1.tendsto.comp
      (tendsto_const_nhds.prodMk_nhds tendsto_id) : _)
  filter_upwards [
    (tendsto_const_nhds.prodMk_nhds tu).eventually (hx.on d).eventually_nhds,
    (tendsto_const_nhds.prodMk_nhds tu).eventually (hx.hits d lit).eventually_nhds,
    (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (hx.rolls d).eventually_nhds,
    isOpen_Ioo.eventually_mem (hx.time_inside d)] with A on hit roll ai
  intro a
  have trip := roll.self_of_nhds hx.d_zero
  have pri := hx.pre_privacy d (W := W) a ai trip ((continuousAt_id.prodMk continuousAt_const).eventually on)
  filter_upwards [pri,(continuousAt_id.prodMk continuousAt_const).eventually hit.eventually_nhds]
    with r priv hr
  intro m
  refine ⟨?_, by rw [hx.foot]; exact hx.mute_raw d a m P⟩
  have c : Tendsto (d.cut q.1) (𝓝 0) (𝓝 u) := d.cut_tendsto
  have t := ((tendsto_const_nhds (x := q.1)).prodMk_nhds c).prodMk_nhds
    (tendsto_const_nhds (x := A))
  have tr := (trace_aux d (hx.state_cd d).continuousAt trip.lives).1.tendsto.comp t
  filter_upwards [t.eventually roll,tr.eventually (priv m).eventually_nhds,
    (tendsto_const_nhds.prodMk_nhds tr).eventually hr,
    (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (hx.on_cut d)]
    with x trip' pri' hit' on'
  exact Dial.Roll.return_hit on' (trip' hx.d_zero) m.hush.z rfl pri' (hit' m.hush.detune)

end Base

def Dial.read (d : Dial h) (P : h.Desk → V 3 → ℝ) (q : h.Desk) : ℝ :=
  fderiv ℝ (P q) 0 (d.v q.1)

namespace Dial
variable {x : h.Space} (d : Dial h)

lemma cut_phase {s : Sample} (e : s.z = h.z x)
    (u : s.U d.w =ᶠ[𝓝 (d.event x)] d.U x) :
    s.cutPhase d.e d.s =ᶠ[𝓝 0] d.lamp x := by
  unfold Sample.cutPhase
  rw [e]
  exact u.comp_tendsto d.cut_tendsto

lemma coords {s : Sample} (z : s.z = h.z x)
    (u : s.U (.link d.e .stable) =ᶠ[𝓝 (d.event x)] (h.sample x).U (.link d.e .stable)) :
    s.linkCoords h.j.d d.e =ᶠ[𝓝 0] (h.sample x).linkCoords h.j.d d.e := by
  have e : s.cutPhase d.e .stable =ᶠ[𝓝 0] (h.sample x).cutPhase d.e .stable :=
    cut_phase ⟨_,.stable,d.he⟩ z u
  change s.z = (h.sample x).z at z
  filter_upwards [e] with a hu
  rw [Sample.linkCoords,Sample.linkCoords,hu,e.eq_of_nhds,z]

end Dial

namespace Hushed
variable {W : Set Socket} {x y : h.Space} (p : h.Hushed W x y) (d : Dial h)
include p

lemma time : d.time y = d.time x := by simp [Dial.time,p.z]
lemma loc : d.loc y = d.loc x := by simp [Dial.loc,Dial.event,p.z]

lemma label (m : d.w ∈ W) : d.U y =ᶠ[𝓝 (d.event x)] d.U x := by
  unfold Dial.U sample
  rw [p.z]
  exact p.priv.U _ d.hw m

lemma lamp (m : d.w ∈ W) : d.lamp y =ᶠ[𝓝 0] d.lamp x :=
  d.cut_phase p.z (p.label d m)

lemma coords (m : .link d.e .stable ∈ W) :
    (h.sample y).linkCoords h.j.d d.e =ᶠ[𝓝 0] (h.sample x).linkCoords h.j.d d.e :=
  d.coords p.z (p.label ⟨_,.stable,d.he⟩ m)

lemma v (m : .link d.e .stable ∈ W) : d.v y = d.v x := by
  unfold Dial.v across
  rw [(p.coords d m).fderiv_eq]

end Hushed

namespace Base
variable [MarkAPI] [ReadingAPI] {Ω : Set (V 4)} {p : Program}
  {q : h.Desk} (hx : h.Base q.1 Ω p) (d : Dial h) {P : h.Desk → V 3 → ℝ}
include hx

lemma read_quiet [CellAPI] [TailAPI] (lit : d.Lit q P)
    {W : Set Socket} (m : d.w ∈ W) (ms : .link d.e .stable ∈ W) :
    ∀ᶠ r in 𝓝 q, d.Mute p W (d.time q.1) q r → d.read P r = d.read P q := by
  have v := (hx.valid d lit).self_of_nhds
  filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually lit.valid]
    with r v'
  intro hr
  unfold Dial.read
  rw [hr.hush.v d ms]
  symm
  refine v.reads.equal_of_eventually
    ((v' hr.hush.detune).reads.left (hr.hush.lamp d m)) ?_ (hx.transv d)
  filter_upwards [hx.mute_raw d (Dial.beyond.refl ..) hr P] with n hn
  rw [Dial.foot,ray_self, ← hx.center d P] at hn
  filter_upwards [v.cd_state.continuousAt.eventually hn,
    (hr.hush.lamp d m).eventually_nhds] with y hs hu
  have eq : (d.plate P r).state (d.loc q.1) y = (d.plate P q).state (d.loc q.1) y :=
    Prod.ext rfl (Dial.Roll.grad_congr hu)
  rw [id_eq,hr.hush.time d,hr.hush.loc d, Plate.trunc,Plate.trunc,eq]
  exact hs

end Base

namespace Base

variable [MarkAPI] [ReadingAPI] {Ω : Set (V 4)} {p : Program}

lemma v_cd {x : h.Space} (hx : h.Base x Ω p) (d : Dial h) :
    ContDiffAt ℝ h.order d.v x := by
  have c := ((ReadingAPI.tends hx.sample_cd hx.works.job
    (fun _ ha => (hx.run.regular.self_of_nhds.tetrad _ ha).scale.ne')).coords _ d.he).contDiffAt
  let f := fun z => (h.sample z).linkCoords h.j.d d.e
  exact ((hx.inv d).contDiffAt_map_inverse.comp (f := fun z => fderiv ℝ (f z) 0) x
    (c.fderiv (f := f) contDiffAt_const (by unfold order; norm_cast; omega))).clm_apply contDiffAt_const

lemma read_cd {q : h.Desk} (hx : h.Base q.1 Ω p) (d : Dial h) {P}
    (lit : d.Lit q P) :
    ContDiffAt ℝ h.order (d.read P) q :=
  (lit.cd.fderiv (f := P) contDiffAt_const le_rfl).clm_apply
    ((hx.v_cd d).comp q contDiffAt_fst)

end Base

/-- The truncation in the public readings for one of the dials. -/
def Dial.test (d : Dial h) (s : Sample) (g m : Met) (t : ℝ) : ℝ :=
  deriv (fun y : ℝ => action g m (s.z (.linkTime d.e))
    (launch s d.e d.s (y • across s h.j.d d.e)) t) 0

/-- Weak equivalence of the actual and reported geometry at one socket. -/
structure Dial.Report (d : Dial h) (p : Program) (q : h.Desk) (s : Sample) (g m : Met) :
    Prop where
  z : s.z = h.z q.1
  label (b) : s.U (.link d.e b) =ᶠ[𝓝 (d.event q.1)] (h.sample q.1).U (.link d.e b)
  metric : ∀ u ∈ p.half d.w, h.metric q.1 =ᶠ[𝓝 (p.point (h.metric q.1) d.w.cord u)] g
  mode : ∀ u ∈ p.half d.w, unmask q.2 =ᶠ[𝓝 (p.point (h.metric q.1) d.w.cord u)] m

namespace Dial.Report

variable {d : Dial h} {p : Program} {q : h.Desk} {s : Sample} {g m : Met}
  (r : d.Report p q s g m)
include r

lemma across_eq : across s h.j.d d.e = d.v q.1 := by
  unfold across
  rw [(d.coords r.z (r.label _)).fderiv_eq]
  rfl

lemma state {Ω : Set (V 4)} [MarkAPI] (hx : h.Base q.1 Ω p) (P) :
    launch s d.e d.s =ᶠ[𝓝 0] (d.plate P q).state (d.loc q.1) := by
  unfold Sense.launch; rw [r.z]
  filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually (hx.on_cut d),
    d.cut_tendsto.eventually (r.label d.s).eventually_nhds] with y on e
  rw [Dial.On.plate (q := q) (a := y) on P]
  exact Prod.ext rfl (congrArg sp (Dial.Roll.grad_congr e))

end Dial.Report

/-- The reading matches the actual public sensor, along a cofinal
truncation. Thus no need to handle arbitrary truncations for sensing. -/
lemma Base.report [MarkAPI] [ReadingAPI] [CellAPI] [TailAPI]
    {Ω : Set (V 4)} {p : Program} {q : h.Desk} (hx : h.Base q.1 Ω p)
    (d : Dial h) {P} (lit : d.Lit q P)
    {s : Sample} {g m : Met} (r : d.Report p q s g m) :
    Tendsto (d.test s g m ∘ d.dates) atTop (𝓝 (d.read P q)) := by
  have v := (hx.valid d lit).self_of_nhds
  refine (v.reads.tendsto (d.v q.1) (hx.transv d)).congr' ?_
  filter_upwards [hx.dates_far d (d.time q.1)] with n hn
  have agree := (v.lives n).action_agree (g' := g) (m := unmask q.2) (m' := m) ?_ ?_
  · have lin : HasDerivAt (fun y : ℝ => y • d.v q.1) (d.v q.1) 0 := by
      simpa using (hasDerivAt_id' (0:ℝ)).smul_const (d.v q.1)
    have df := (v.reads.finite n).hasFDerivAt.comp_hasDerivAt_of_eq 0 lin (zero_smul _ _).symm
    rw [Function.comp_apply,Dial.test,r.z,r.across_eq]
    refine (df.congr_of_eventuallyEq ?_).deriv.symm
    have t := lin.continuousAt.tendsto
    rw [zero_smul] at t
    filter_upwards [t.eventually (r.state hx P),
      (tendsto_const_nhds.prodMk_nhds ((v.cd_state.continuousAt.tendsto.comp t).prodMk_nhds
        tendsto_const_nhds)).eventually agree] with y ey eq
    rw [ey]
    exact eq.symm
  · rw [hx.center]
    intro t ht
    have he := r.metric t ((hx.mem_half d).mpr (hn.sub ht))
    rw [← hx.trace d] at he
    exact he
  · rw [hx.center]
    intro t ht
    have he := r.mode t ((hx.mem_half d).mpr (hn.sub ht))
    rw [← hx.trace d] at he
    exact he

lemma Dial.Lit.eventually {d : Dial h} {P} {q} (lit : d.Lit q P) :
    ∀ᶠ r in 𝓝 q, d.Lit r P := by
  have c := (continuousAt_id (x := q)).prodMk (continuousAt_const (y := (0:V 3)))
  filter_upwards [c.eventually (lit.cd.eventually (by
      rw [← Nat.cast_one,← Nat.cast_add]; simp [-Nat.cast_add])),
    c.eventually lit.valid.eventually_nhds] with _ a b using ⟨a,b⟩

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Panel
