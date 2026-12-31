module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Duct.ThirdLensDuctUse
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdLensGateClock
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneLow
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutTapes
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTransmitWireOn
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitCast
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.ThirdLensClock
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstCLM
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Hamilton
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort

/-!
# From caustic-free flights to ray ducts

General construction for Far.1/Beam.3. Take a family of rays on a
padded interval, phase-consistent launch given by three labels. Assume
the flights are nonfocusing, with sharp estimates under a resection
by a common spacetime clock. This file inverts the clock to define the
embedding, establishes the local estimates and injectivity, and
constructs the inverse even on world balls of aperture radius.
Main results `Pipe.Open.sound` (at any point),
`Pipe.Open.clear` (packaging for whole aperture). Ends with actual duct
recipe (`Plant.frame`); see Installed for installation and Street for
application.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens

set_option autoImplicit false

local infix:50 " ≲ " => StableAttractors.Ep.K.g.Dom

noncomputable section

open scoped Accelerate

open Ep Filter Topology Gauge

@[expose] public section

/-- Inputs for a ray duct. `pad`: cushion at each end of cylinder-time interval
from birth to stop. `clock`: spacetime clock. -/
structure Pipe where
  birth : ℝ
  stop : ℝ
  radius : ℝ
  pad : ℝ
  launch : X 3 → Pose
  g : Field
  clock : X 4 → ℝ

namespace Pipe

section
variable (P : Pipe)

def lo : ℝ := P.birth - P.pad
def hi : ℝ := P.stop + P.pad
def span := Set.Icc P.lo P.hi

def point (t : ℝ) (y : X 3) : X 4 :=
  Shot.pt P.g P.birth (t, P.launch y)

def now (y : X 3) (t : ℝ) : ℝ := P.clock (P.point t y)
def fwd (t : ℝ) (y : X 3) : X 4 := X.cons (P.now y t) y

/-- Cylinder time as function of tube coordinates (clock and labels). -/
def when (q : X 4) : ℝ :=
  Classical.epsilon fun t => t ∈ Set.Ioo P.lo P.hi ∧ P.now (X.tail q) t = q 0

def emb (q : X 4) : X 4 := P.point (P.when q) (X.tail q)

/-- Take clock of x, and (when available) a smallest-label preimage at
that clock. -/
def back (x : X 4) : X 4 :=
  let ok y := P.emb (X.cons (P.clock x) y) = x
  X.cons (P.clock x) (Classical.epsilon fun y => ok y ∧ ∀ z, ok z → ‖y‖ ≤ ‖z‖)

def duct : Duct := ⟨P.birth, P.stop, P.radius, P.emb, P.back, P.launch⟩

end

/-- Cheap low derivatives at a flat section (used on printing ducts). -/
structure Low (P : ℋ Pipe) (t : ℋ ℝ) (y : ℋ (X 3)) : Prop where
  flat : Ev (P.clock =ᶠ[𝓝 (P.point t y)] fun x => x 0)
  two : K.g.Drift 2 (Shot.pose P.g P.birth) (t, P.launch y) (fun _ => 1) 1

/-- A caustic-free bright flight, at cost exponents `a b` for time and labels.
Furthermore, even after multiplying a label derivative cost by the aperture, we
get something small; or, alternatively, easy second derivatives as in `Low`. -/
structure Day (P : ℋ Pipe) (t : ℋ ℝ) (y : ℋ (X 3)) (a b : ℝ) : Prop extends
    Bright P.g P.clock P.birth t (P.launch y) (K.val ^ a) (K.val ^ b) where
  /-- Spatial nonconjugacy at fixed cylinder time. -/
  rank {v : ℋ (X 3)} : K.Mag 0 v →
    K.Lo 0 ((fderiv ℝ (Ray.flow P.g 0 P.birth t) (P.launch y))
      (fderiv ℝ P.launch y v)).1
  nonneg : 0 ≤ b
  ordered : b ≤ a
  tight : (¬ K.Lo 0 (P.radius * K.val ^ b)) ∨ Low P t y

/-- Hypotheses: such flights throughout the padded span, phase-compatible
launch, end conditions on clock. -/
structure Open (P : ℋ Pipe) : Prop where
  radius : Ev (0 < P.radius)
  tiny : ¬ K.Lo 0 P.radius
  pad : Ev (0 < P.pad)
  room : ¬ K.Lo 0 (P.radius / P.pad)
  stop : Ev (P.birth < P.stop)
  launch {y : ℋ (X 3)} : y ≲ P.radius →
    K.g.Drift ⊤ P.launch y (fun _ => 1) 1
  phase {y : ℋ (X 3)} : y ≲ P.radius →
    Ev (∀ v, Ray.taut (P.launch y) (fderiv ℝ P.launch y v) = v 2)
  ends {y : ℋ (X 3)} : y ≲ P.radius →
    Ev (P.now y P.lo = P.lo ∧ P.now y P.hi = P.hi)
  start {y : ℋ (X 3)} : y ≲ P.radius →
    P.now y P.birth - P.birth ≲ P.radius
  finish {y : ℋ (X 3)} : y ≲ P.radius → Ev (P.now y P.stop = P.stop)
  day {t : ℋ ℝ} {y : ℋ (X 3)} :
    Ev (t ∈ P.span) → y ≲ P.radius → ∃ a b : ℝ, Day P t y a b

def widen (P : Pipe) (R : ℝ) : Pipe := { P with radius := R }

/-- Extra assumption only for openness to aperture radius: a
power-larger working radius. -/
def Spare (P : ℋ Pipe) : Prop :=
  ∃ R : ℋ ℝ, (¬ K.Lo 0 (P.radius / R)) ∧ Open (P.widen R)

end Pipe
end

namespace Pipe
open Extensions
open scoped Dominance EvRW VDom

open Duct Set

variable {P : ℋ Pipe} {y : ℋ (X 3)} {q : ℋ (X 4)} {a b : ℝ} {t u : ℋ ℝ}

/-! ### Finding the cylinder time: monotonicity and range -/

lemma Day.deriv (d : Day P t y a b) :
    Ev (HasDerivAt (P.now y)
      (pd (.inl ()) (Shot.read P.g P.birth P.clock) (t, P.launch y)) t) := by
  evt [d.read.diff le_top] with r
  exact r.along_left

namespace Open
variable (h : Open P)
include h

lemma both : Ev (P.birth ∈ P.span ∧ P.stop ∈ P.span) := by
  evt [h.pad, h.stop] with p s
  simp only [Pipe.span, mem_Icc, lo, hi]
  constructor <;> constructor <;> linarith only [p, s]

lemma continuous (m : y ≲ P.radius) :
    Ev (ContinuousOn (P.now y) P.span) := by
  unfold ContinuousOn; rw [Ev.forall_iff]; intro t; rw [Ev.imp_iff]; intro i
  obtain ⟨_, _, d⟩ := h.day i m
  exact d.deriv.mono fun a => a.continuousAt.continuousWithinAt

lemma mono (m : y ≲ P.radius) :
    Ev (StrictMonoOn (P.now y) P.span) := by
  have a : Ev (∀ t ∈ P.span, 0 < deriv (P.now y) t) := by
    rw [Ev.forall_iff]; intro t; rw [Ev.imp_iff]; intro i
    obtain ⟨_, _, d⟩ := h.day i m
    evt [d.deriv, d.pos] with g p
    rwa [g.deriv]
  evt [h.continuous m, a] with c a
  exact strictMonoOn_of_deriv_pos (convex_Icc ..) c (fun _ i => a _ (interior_subset i))

lemma room_clock (m : Here P.duct q) : Ev (q 0 ∈ Set.Ioo P.lo P.hi) := by
  have b : Ev (P.duct.over (q 0) < P.pad) := by
    have l : P.duct.over (q 0) ≲ P.radius := m.time
    dominance only [h.room, h.pad, l]
  evt [b]; simp only [over, max_lt_iff, duct] at b
  constructor
  · unfold lo; linarith only [b.1.1]
  · unfold hi; linarith only [b.1.2]

lemma read (m : Here P.duct q) :
    Ev (P.when q ∈ Ioo P.lo P.hi ∧ P.now (X.tail q) (P.when q) = q 0) := by
  evt [h.continuous m.labels, h.ends m.labels, h.room_clock m] with c e i
  refine Classical.epsilon_spec (p := fun t => t ∈ Ioo P.lo P.hi ∧ P.now (X.tail q) t = q 0) ?_
  exact intermediate_value_Ioo (i.1.trans i.2).le c (by rwa [e.1, e.2])

public lemma on_span (m : Here P.duct q) : Ev (P.when q ∈ P.span) :=
  (h.read m).mono fun b => Ioo_subset_Icc_self b.1

lemma clock (m : Here P.duct q) :
    Ev (P.clock (P.emb q) = q 0) :=
  (h.read m).mono And.right

lemma unique (m : Here P.duct q) :
    Ev (∀ t ∈ P.span, P.now (X.tail q) t = q 0 → t = P.when q) := by
  evt [h.mono m.labels, h.read m] with a b
  exact fun t i e => a.injOn i (Ioo_subset_Icc_self b.1) (e.trans b.2.symm)

end Open

/-! ### Local estimates for the embedding

Now that we can solve uniquely for cylinder time on the aperture, all
the representatives on germs from Bright are actual, so we get the
estimates on the image with their label caps.
-/

def load (P : Pipe) (q : X 4) : Shot := (q 0, P.launch (X.tail q))

section localEst
variable (h : Open P) (m : Here P.duct q)
include h m

lemma load_drift : K.g.Drift ⊤ P.load q (fun _ => 1) 1 := by
  have i := unit_drift K.g ⊤ q
  have u : K.g.Drift ⊤ X.tail q (fun _ => 1) 1 := i.clm (X.tailL 3)
  exact (i.apply 0).prodMk (u.fits_one.then_drift (h.launch m.labels))

variable (d : Day P (P.when q) (X.tail q) a b)
include d

lemma jac_load (i) :
    K.g.Sym ⊤ (pd i P.load) q (cap a b) 1 :=
  (((load_drift h m).pd i le_top).mono (by vdom)).cost fun _ => by
    unfold cap; split <;> vdom [d.nonneg, d.ordered]

lemma load_fits :
    K.g.Fits ⊤ P.load q (cap a b) (Shot.rates (K.val^a) (K.val^b)) := by
  have u : K.g.Drift ⊤ P.load q (cap a b) (K.val ^ b)⁻¹ := by
    exact ((load_drift h m).raise_unit (t := K.val ^ b) (by vdom [d.nonneg])).cost fun _ => by
      unfold cap; split <;> vdom [d.ordered]
  have z : K.g.Fits ⊤ (fun v => v 0) q (cap a b) (fun _ => K.val ^ a) := by
    refine Fits.of_scaled u.fst.uc fun _ => ?_
    exact (Fits.id (c := cap a b)).scaled 0
  exact z.prodMk u.snd.fits_inv

lemma load_germ :
    ∃ F : ℋ (Shot → Shot),
      Resection P.g P.clock P.birth F (P.load q) (K.val ^ a) (K.val ^ b) ∧
      Ev (F ∘ P.load =ᶠ[𝓝 q] fun r => (P.when r, P.launch (X.tail r))) := by
  obtain ⟨F, e, k⟩ := d.section_at (q := P.load q)
    ((h.clock m).mono fun b => Prod.ext b.symm rfl)
  refine ⟨F, k, ?_⟩
  -- Use local continuity: the germ gives a local actual solution for cylinder time.
  have u := m.onnhds h.radius
    (P := fun r => ∀ t ∈ P.span, P.now (X.tail r) t = r 0 → t = P.when r)
    (fun _ m => h.unique m)
  evt [u, k.ok, k.uc.continuous, (load_drift h m).uc.continuous, e, h.read m] with u ok b j e f
  have c := (b.comp j).fst
  have r : P.span ∈ 𝓝 (F (P.load q)).1 := by
    rw [e]; exact Icc_mem_nhds f.1.1 f.1.2
  filter_upwards [u, j.eventually ok, c r] with x h g m
  refine Prod.ext (h _ m ?_) g.2
  have a := g.1
  rwa [Shot.read, Shot.pt, Shot.pose, g.2] at a

lemma metric :
    K.g.Sym ⊤ (P.g ∘ P.emb) q (cap a b) 1 := by
  obtain ⟨F, k, e⟩ := load_germ h m d
  refine ((load_fits h m d).then_sym k.metric).congr ?_
  evt [e]
  exact e.mono fun x b => congrArg (P.g ∘ Shot.pt P.g P.birth) b.symm

lemma par :
    K.g.Sym ⊤ (P.duct.par P.g) q (cap a b) 1 := by
  obtain ⟨F, k, e⟩ := load_germ h m d
  refine ((load_fits h m d).then_sym k.par).congr ?_
  evt [e]
  exact e.mono fun x b => congrArg (Shot.par P.g P.birth) b.symm

lemma emb_sym : UCAt ⊤ P.emb q ∧ K.g.Sym ⊤ (jac P.emb) q (cap a b) 1 := by
  obtain ⟨F, k, e⟩ := load_germ h m d
  have ca : UCAt ⊤ (Shot.pt P.g P.birth) (F (P.load q)) := by
    evrw [show Ev (F (P.load q) = (P.when q, P.launch (X.tail q))) from
      e.mono fun b => b.self_of_nhds]
    exact d.pt_uc
  have eq : Ev (P.emb =ᶠ[𝓝 q] (Shot.pt P.g P.birth ∘ F) ∘ P.load) := by
    evt [e]; exact e.mono fun _ b => congrArg _ b.symm
  have f := load_fits h m d
  refine ⟨((ca.comp k.uc).comp f.uc).congr eq, Sym.pi fun i => Sym.pi fun j => ?_⟩
  exact ((f.pd_chain (ca.comp k.uc) k.jac (jac_load h m d j)).congr
    (eq.mono fun b => pd_congr_ev _ b)).apply i

end localEst

/-! ### Rank persists after resection -/

section
variable (P : Pipe) (q : X 4)

@[expose] public def out : Pose := Ray.flow P.g 0 P.birth (P.when q) (P.launch (X.tail q))
def mom := Ray.momentum P.g 0 (P.when q) (P.out q)
def slant : X 3 := (Ray.rhs P.g 0 (P.when q) (P.out q)).1
def cross (v : X 3) : Pose :=
  fderiv ℝ (Ray.flow P.g 0 P.birth (P.when q)) (P.launch (X.tail q))
    (fderiv ℝ P.launch (X.tail q) v)
end

namespace Open
variable (h : Open P) (m : Here P.duct q)
include h m

lemma section_day : ∃ a b : ℝ, Day P (P.when q) (X.tail q) a b :=
  h.day (h.on_span m) m.labels

lemma uc : UCAt ⊤ P.emb q := by
  obtain ⟨_, _, d⟩ := h.section_day m; exact (emb_sym h m d).1

lemma deriv_bd : fderiv ℝ P.emb q ≲ 1 := by
  obtain ⟨_, _, d⟩ := h.section_day m
  have z := (emb_sym h m d).2.val
  exact Dom.of_clm fun v b => by simpa using (z.mv b).congr (.all (jac_mv ..))

lemma good : Ev (Ray.Good P.g 0 (P.when q) (P.out q)) := by
  obtain ⟨_, _, d⟩ := h.section_day m; exact d.flows.mono fun b => b.good

lemma adm : K.g.Adm (P.g (P.emb q)) := by
  obtain ⟨_, _, d⟩ := h.section_day m
  exact ⟨(h.good m).mono fun b => b.metric.eventually_temporal.self_of_nhds,
    Scale.Bd.zero_iff.mp d.temporal⟩

lemma slant_bd : P.slant q ≲ 1 :=
  ((h.adm m).speed (P.out q).2).congr ((h.good m).mono fun b => b.rhs_fst.symm)

lemma when_diff : Ev (DifferentiableAt ℝ P.when q) := by
  evt [(h.uc m).ev_one le_top] with c
  change DifferentiableAt ℝ ((fun x : X 4 => x 0) ∘ P.emb) q
  exact (differentiable_apply 0).differentiableAt.comp _ (c.diff le_rfl)

lemma D : Ev (∀ v,
    fderiv ℝ P.emb q v =
      X.cons (fderiv ℝ P.when q v)
        (fderiv ℝ P.when q v • P.slant q + (P.cross q (X.tail v)).1)) := by
  obtain ⟨_, _, d⟩ := h.section_day m
  evt [d.flows, h.when_diff m, (h.launch m.labels).uc.ev_one le_top] with F w l
  intro v
  have k := (hasFDerivAt_const P.birth q).prodMk (w.hasFDerivAt.prodMk
    ((l.diff le_rfl).hasFDerivAt.comp q (X.tailL 3).hasFDerivAt))
  have r := ((F.reg.diff le_rfl).hasFDerivAt.comp q k).fst
  refine (X.fderiv_cons w r.differentiableAt v).trans (congrArg (X.cons _) ?_)
  rw [r.fderiv]
  refine (congrArg Prod.fst (F.fderiv_all 0 (fderiv ℝ P.when q v)
    (fderiv ℝ P.launch (X.tail q) (X.tail v)))).trans ?_
  rw [zero_smul, sub_zero]; rfl

lemma clock_germ :
    Ev (P.clock ∘ P.emb =ᶠ[𝓝 q] fun r => r 0) :=
  m.onnhds (P := fun r => P.clock (P.emb r) = r 0) h.radius fun _ u => h.clock u

lemma speed_eq : Ev (P.duct.speed q = fderiv ℝ P.when q (X.cons 1 0)) := by
  evt [h.D m] with a
  change fderiv ℝ P.emb q (axis _ 0) 0 = _
  rw [a, X.cons_zero, X.cons_one_zero]

lemma speed :
    K.Mag 0 (P.duct.speed q) ∧ Ev (0 < P.duct.speed q) := by
  obtain ⟨_, _, d⟩ := h.section_day m
  have e : Ev (pd (.inl ()) (Shot.read P.g P.birth P.clock) (P.when q, P.launch (X.tail q)) *
      P.duct.speed q = 1) := by
    evt [d.deriv, h.clock_germ m, h.when_diff m, h.speed_eq m] with z c f e
    have dr := X.hasDerivAt_time (q 0) (X.tail q)
    have b := f.along_path dr (X.cons_tail q)
    have g := z.comp_of_eq _ b (by simp)
    rw [e, X.cons_one_zero]
    refine g.unique ((hasDerivAt_id' _).congr_of_eventuallyEq ?_)
    have nh := dr.continuousAt.tendsto
    simp only [X.cons_tail] at nh
    filter_upwards [nh.eventually c] with s hs
    change P.now (X.tail (X.cons s (X.tail q))) _ = _ at hs
    simpa using hs
  refine ⟨by dominance! only [e, d.rate], ?_⟩
  evt [e, d.pos] with e p
  exact pos_of_mul_pos_right (by rw [e]; norm_num) p.le

lemma rank : Rank (fderiv ℝ P.emb q) := by
  obtain ⟨_, _, d⟩ := h.section_day m
  intro v z; by_contra n
  have e : Ev (‖fderiv ℝ P.emb q v‖ =
      max ‖fderiv ℝ P.when q v‖
        ‖fderiv ℝ P.when q v • P.slant q + (P.cross q (X.tail v)).1‖) := by
    evt [h.D m] with e
    rw [e, X.norm_cons]
  have ev : Ev (‖v‖ = max ‖v 0‖ ‖X.tail v‖) := .all (by intro; rw [← X.norm_cons, X.cons_tail])
  by_cases a : K.Lo 0 (X.tail v)
  · -- Spatial rank suffices once the time component is small.
    have b : K.Lo 0 (P.cross q (X.tail v)).1 := d.rank ⟨by dominance only [ev, z], a⟩
    dominance! only [e, b, n, h.slant_bd m]
  -- v nearly pure time: the speed alone suffices.
  have dt : ¬ K.Lo 0 (fderiv ℝ P.when q v) := by dominance! only [e, n]
  have e : Ev (fderiv ℝ P.when q v =
      v 0 * P.duct.speed q + fderiv ℝ P.emb q (X.cons 0 (X.tail v)) 0) := by
    evt [h.speed_eq m, h.D m] with g r
    rw [r, X.cons_zero, g, ← smul_eq_mul, ← map_smul, ← map_add, ← X.cons_smul,
      ← X.cons_add]; simp
  have i : fderiv ℝ P.emb q (X.cons 0 (X.tail v)) 0 ≲ ‖X.tail v‖ := by
    have i : X.cons 0 (X.tail v) ≲ ‖X.tail v‖ := Dom.cons .zero .self_norm
    simpa using! ((h.deriv_bd m).clm_apply i).clm (Axes.coord 0)
  dominance only [e, dt, i, a, ev, z, (h.speed m).1]

/-! ### Injectivity

At fixed clock, cheap derivatives in labels force a small variation of
Jacobian, so no collision. At different clocks, trivially no collision.
We only need the former (our `back` looks for preimages at the right clock).
-/

lemma when_flat (l : Low P (P.when q) (X.tail q)) :
    Ev (P.when =ᶠ[𝓝 q] fun r => r 0) := by
  evt [l.flat, (h.uc m).ev_one le_top, h.clock_germ m] with c d e
  change P.clock =ᶠ[𝓝 (P.emb q)] _ at c
  filter_upwards [e, d.continuousAt.eventually c] with r e f
  exact f.symm.trans e

lemma low_emb (l : Low P (P.when q) (X.tail q)) :
    K.g.Drift 2 P.emb q (fun _ => 1) 1 := by
  have p : K.g.Drift 2 (Shot.pose P.g P.birth) (P.load q) (fun _ => 1) 1 := by
    unfold load
    evrw [← (h.when_flat m l).mono fun g => g.self_of_nhds]
    exact l.two
  have e := (load_drift h m).lower (k := ⊤) (l := 2) le_top
  have z := p.comp e.fits_one
  refine ((e.fst.prodMk z.fst).clm
    (X.consEquiv 3).toContinuousLinearEquiv.toContinuousLinearMap).congr ?_
  evt [h.when_flat m l] with g
  filter_upwards [g] with r e
  rw [emb, e]; rfl

lemma cheap :
    ∃ r : ℋ ℝ, (¬ K.Lo 0 (P.radius * r)) ∧
      ∀ i : Fin 4, i ≠ 0 → pd i (jac P.emb) q ≲ r := by
  obtain ⟨_, b, d⟩ := h.section_day m
  rcases d.tight with g|l
  · refine ⟨_, g, fun i n => ?_⟩
    simpa [cap, n] using ((emb_sym h m d).2.pd i (l := 0) le_top).val
  · refine ⟨1, by simpa using h.tiny, fun i _ => ?_⟩
    have u : K.g.Sym 1 (jac P.emb) q (fun _ => 1) 1 :=
      Sym.pi fun j => Sym.pi fun k =>
        (((h.low_emb m l).pd k le_rfl).mono (by vdom)).apply j
    simpa using (u.pd i (l := 0) (by decide)).val

variable {r : ℋ (X 4)}

lemma close_jac (dr : r-q ≲ P.radius) (c : Ev (r 0 = q 0)) :
    ¬ K.Lo 0 (jac P.emb r - jac P.emb q) := by
  obtain ⟨z, d, b⟩ := mvt_segment (x := q) (y := r) (f := jac P.emb) (by
    intro z e
    have n := m.add (seg_dom dr e)
    obtain ⟨_, _, k⟩ := h.section_day n
    exact (emb_sym h n k).2.uc.diff le_top)
  obtain ⟨a, g, u⟩ := h.cheap (m.add (seg_dom dr d))
  have i : fderiv ℝ (jac P.emb) z (r-q) ≲ P.radius * a := by
    simp_rw [fderiv_eq_sum]
    refine Dom.sum _ fun i _ => ?_
    by_cases n : i = 0
    · subst i
      evrw [show Ev (Axes.coord 0 (r-q) = 0) from c.mono fun e => sub_eq_zero.mpr e]
      simpa only [zero_smul] using Dom.zero
    exact (dr.clm _).smul (u i n)
  dominance! only [i, b, g]

lemma inj (n : Here P.duct r) (t : Ev (r 0 = q 0)) (e : Ev (P.emb r = P.emb q)) :
    Ev (q = r) := by
  have d : r-q ≲ P.radius := by
    evrw [show Ev (r-q = X.cons 0 (X.tail r-X.tail q)) by
      evt [t]; apply X.ext_tail <;> simp [t]]
    exact Dom.cons .zero (n.labels.sub m.labels)
  let A : ℋ (X 4 →L[ℝ] X 4) := fderiv ℝ P.emb q
  obtain ⟨z, w, b⟩ := mvt_offset (f := P.emb) (x := q) (y := r) (A (r-q))
    (fun _ g => (h.uc (m.add (seg_dom d g))).diff le_top)
  let M : ℋ (Mat 4) := jac P.emb z - jac P.emb q
  have s : ¬ K.Lo 0 M := h.close_jac m (seg_dom d w) (by
    evt [w, t]; obtain ⟨_, _, _, _, eq, v⟩ := w; rw [← v]
    simp [t, ← add_mul, eq])
  have i : Ev (‖A (r-q)‖ ≤ ‖M.mv (r-q)‖) := by
    evt [e, b]
    unfold M
    rw [Mat.sub_mv, jac_mv, jac_mv]
    rwa [e, sub_self, zero_sub, norm_neg] at b
  have u : M.mv (r-q) ≲ ‖M‖*‖r-q‖ := Dom.self_norm.mv .self_norm
  have k : r-q ≲ ‖A (r-q)‖ := (h.rank m).lower (r-q)
  have : Ev (r-q = 0) := by dominance only [i, u, s, k]
  exact this.mono fun e => (sub_eq_zero.mp e).symm

lemma back_eq : Ev (P.back (P.emb q) = q) := by
  have a : Ev (∀ z, P.emb (X.cons (q 0) z) = P.emb q →
      ‖z‖ ≤ ‖X.tail q‖ → q = X.cons (q 0) z) := by
    rw [Ev.forall_iff]
    intro z; rw [Ev.imp_iff]; intro e; rw [Ev.imp_iff]; intro j
    exact h.inj m ⟨m.time, by simpa using m.labels.mono_left j⟩ (.all rfl) e
  evt [a, h.clock m] with a c
  unfold Pipe.back
  rw [c]
  let ok z := P.emb (X.cons (q 0) z) = P.emb q
  have b : ok (X.tail q) := by simp [ok]
  obtain ⟨e, i⟩ := Classical.epsilon_spec
    (p := fun y => ok y ∧ ∀ z, ok z → ‖y‖ ≤ ‖z‖)
    ⟨_, b, fun z h => le_of_not_gt fun j => j.ne (by
      simpa using congrArg (fun p => ‖X.tail p‖) (a z h j.le).symm)⟩
  exact (a _ e (i _ b)).symm

/-! ### Inversion, eikonal, estimates at any point -/

lemma back_germ : Ev (P.back ∘ P.emb =ᶠ[𝓝 q] id) :=
  m.onnhds (P := fun r => P.back (P.emb r) = r) h.radius fun _ d => h.back_eq d

lemma inverse : UCAt ⊤ P.back (P.emb q) ∧ Ev (P.emb ∘ P.back =ᶠ[𝓝 (P.emb q)] id) := by
  obtain ⟨f, d, l, r⟩ := uc_inverse (h.uc m) (h.rank m).bij
  have e : Ev (P.back =ᶠ[𝓝 (P.emb q)] f) := by
    evt [d.ev_one le_top, l, r, h.back_germ m] with a l r b
    have w := a.continuousAt.tendsto
    rw [l] at w
    filter_upwards [w.eventually b, r] with x e v
    exact (congrArg _ v.symm).trans e
  refine ⟨d.congr e, ?_⟩
  evt [r, e]; filter_upwards [r, e] with x a b; rw [Function.comp_apply, b]; exact a

lemma taut :
    Ev (∀ v, P.mom q ⬝ᵥ fderiv ℝ P.emb q v = v 3) := by
  obtain ⟨_, _, d⟩ := h.section_day m
  evt [h.D m, h.good m, d.flows, h.phase m.labels] with e b g p
  intro v
  have k : (P.out q).2 ⬝ᵥ P.slant q = Ray.H P.g 0 (P.when q) (P.out q) := b.taut_rhs
  have c : (P.out q).2 ⬝ᵥ (P.cross q (X.tail v)).1 = v 3 :=
    (g.contact _).trans (p (X.tail v))
  have f : P.mom q = X.cons (-Ray.H P.g 0 (P.when q) (P.out q)) (P.out q).2 := rfl
  rw [f, e, X.dot_cons, dotProduct_add, dotProduct_smul, k, c, smul_eq_mul]; ring

lemma cov : Ev (P.duct.cov (P.emb q) = P.mom q) := by
  evt [h.taut m, h.back_eq m, (h.inverse m).1.diff le_top, (h.inverse m).2,
    (h.uc m).diff le_top] with a b c g k
  have i := g.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ (b.symm ▸ k) c, b, fderiv_id] at i
  funext j
  have d := a (fderiv ℝ P.back (P.emb q) (Pi.single j 1))
  rw [← ContinuousLinearMap.comp_apply, i, ContinuousLinearMap.id_apply,
    dotProduct_single, mul_one] at d
  exact d.symm

public lemma pose : Ev (P.duct.pose (P.emb q) = P.out q) := by
  evt [h.cov m] with c
  rw [Duct.pose, c, mom, Ray.momentum, Ray.cov, X.tail_cons]
  exact Prod.ext (X.tail_cons (P.when q) (P.out q).1) rfl

lemma velocity : Ev (P.duct.k P.g (P.emb q) = Ray.velocity P.g 0 (P.when q) (P.out q)) := by
  evt [h.cov m] with c
  rw [Duct.k, c]; rfl

lemma tangent :
    Ev (pd 0 P.emb q = P.duct.speed q • Ray.event 1
      (Ray.rhs P.g 0 (P.when q) (P.out q))) := by
  evt [h.D m, h.speed_eq m] with a k
  unfold pd
  rw [← X.cons_one_zero]
  rw [a, X.tail_cons]
  simp [Ray.event, ← X.cons_smul, slant, cross, k]

lemma works : Ev (P.duct.Works P.g q) := by
  obtain ⟨_, _, d⟩ := h.section_day m
  evt [h.back_germ m, (h.inverse m).2, (h.speed m).2, d.flows, h.pose m, h.cov m,
     h.good m, h.tangent m, h.velocity m] with l r s f p c g t v
  rw [show P.emb = P.duct.emb from rfl] at p c v t
  refine ⟨l, r, s, f, p, by rw [p, c]; rfl, by rw [v]; exact g.velocity_pos, ?_, ?_⟩
  · rw [c]
    exact (Ray.inv_bil_cov g.metric.eventually_temporal.self_of_nhds g.rad.le).trans (neg_zero)
  · rw [v, t, g.base, g.tick_eq, smul_smul, smul_smul]
    rw [div_mul_cancel₀ _ s.ne', mul_inv_cancel₀ g.velocity_pos.ne', one_smul]

lemma kmag : K.Mag 0 (P.duct.k P.g (P.emb q) 0) := by
  obtain ⟨_, _, d⟩ := h.section_day m
  evrw [h.velocity m]
  change K.Mag 0 (Ray.vel (P.g (P.emb q)) 0 (P.out q).2 0)
  have p : K.Mag 0 (P.out q).2 := Scale.Mag.of_len d.freq
  have i : Ray.vel (P.g (P.emb q)) 0 (P.out q).2 0 ≲ ‖(P.out q).2‖ :=
    ((h.adm m).vel _).clm (Axes.coord 0)
  dominance! only [p, i, (h.adm m).lo_vel (P.out q).2]

lemma drift_back {n : ℕ∞} {c : ℋ ℝ} (z : Ev (c ≠ 0))
    (a : K.g.Drift n P.emb q (fun _ => c) c⁻¹) :
    K.g.Drift n P.back (P.emb q) (fun _ => c) c⁻¹ := by
  refine Drift.inverse (g := P.emb) ?_ z ((h.inverse m).1.lower le_top)
    (h.inverse m).2 fun v => ?_
  · evrw [h.back_eq m]; exact a
  · evrw [h.back_eq m]; exact (h.rank m).lower v

public lemma low_back (l : Low P (P.when q) (X.tail q)) :
    K.Bd 0 (fderiv ℝ (jac P.back) (P.emb q)) := by
  have u : K.g.Drift 2 P.back (P.emb q) (fun _ => 1) (1 : ℝ)⁻¹ :=
    h.drift_back m (by vdom) (by simpa using h.low_emb m l)
  have b : K.g.Sym 1 (jac P.back) (P.emb q) (fun _ => 1) 1 :=
    Sym.pi fun i => Sym.pi fun j => ((u.pd j le_rfl).apply i).mono (by vdom)
  exact Scale.Bd.zero_iff.mpr (b.D_one 0).val

variable (d : Day P (P.when q) (X.tail q) a b)
include d

lemma back_sym :
    K.g.Sym ⊤ (jac P.back) (P.emb q) (fun _ => K.val ^ a) 1 := by
  have u : K.g.Sym ⊤ (jac P.emb) q (fun _ => K.val ^ a) 1 :=
    (emb_sym h m d).2.cost fun _ => by unfold cap; split <;> vdom [d.ordered]
  have z : K.g.Drift ⊤ P.emb q (fun _ => K.val ^ a) (K.val ^ a)⁻¹ :=
    .of_pd_top (h.uc m) fun i => Sym.pi fun j => ((u.apply j).apply i).mono (by vdom)
  exact Sym.pi fun i => Sym.pi fun j =>
    (((h.drift_back m (by vdom) z).pd j le_top).apply i).mono (by vdom)

lemma pull_sym :
    K.g.Sym ⊤ (jac P.back ∘ P.emb) q (cap a b) 1 := by
  have a : Ev (∀ᶠ p in 𝓝 q, (jac P.emb p).det ≠ 0 ∧
      (jac P.emb p).inv = jac P.back (P.emb p)) := by
    evt [h.back_germ m, (h.uc m).ev_one le_top, (h.inverse m).1.ev_one le_top] with e c b
    filter_upwards [e.eventuallyEq_nhds, c.ev_nat, c.continuousAt.eventually b.ev_nat] with x e c b
    have i := jac_congr e
    rw [jac_comp (b.diff le_rfl) (c.diff le_rfl), jac_id] at i
    exact ⟨Mat.det_ne_of_left_inv i, Mat.inv_eq_left_inv i⟩
  refine ((emb_sym h m d).2.mat_inv (a.mono fun b => b.self_of_nhds.1)
    ((h.back_sym m d).val.congr (a.mono fun b => b.self_of_nhds.2.symm))).congr ?_
  exact a.mono fun b => b.mono fun _ p => p.2.symm

lemma par_inv :
    K.g.Sym ⊤ (fun p => (P.duct.par P.g p).inv) q (cap a b) 1 := by
  obtain ⟨_, _, g⟩ := h.day (h.both.mono And.left) m.labels
  refine (par h m d).mat_inv (d.flows.mono fun b => b.transport_det_pos.ne')
    (Lab.inv_bd (par h m d).val (d.toTraces.par_det_lo ?_))
  refine ⟨g.flows.mono fun b => b.start.metric.eventually_temporal.self_of_nhds, ?_⟩
  exact Scale.Bd.zero_iff.mp (by simpa only [Shot.pt, Shot.pose, Ray.flow_self] using g.temporal)

public lemma sound : Sound P.duct P.g q a b where
  works := h.works m
  clock := by
    have i := d.clock
    change ¬ K.Lo 0 (P.clock (P.emb q) - P.when q) at i
    change ¬ K.Lo 0 (P.when q - q 0)
    vdom [i, h.clock m]
  speed := (h.speed m).1
  k := h.kmag m
  temporal := d.temporal
  emb := h.uc m
  back := (h.inverse m).1
  jac_emb := (emb_sym h m d).2
  jac_back := h.back_sym m d
  jac_pull := h.pull_sym m d
  metric := metric h m d
  par := par h m d
  par_inv := h.par_inv m d

omit d in
lemma sound_here : ∃ a b, Sound P.duct P.g q a b := by
  obtain ⟨_, _, k⟩ := h.section_day m; exact ⟨_, _, h.sound m k⟩

end Open

/-! ### Openness by continuation

Continue along world segments in the rim (image of a closed ball around
q). If the segment length is power-small compared with the aperture,
there's always room to continue: back estimates along the segment thus
far put us well inside the ball. Then using spare room we can actually
handle lengths O(aperture), as required in `Clear.halo`.
-/

lemma induction_segment {S : Set (X 4)} {x y : X 4} (s : IsClosed S) (hx : x ∈ S)
    (i : ∀ z ∈ segment ℝ x y, segment ℝ x z ⊆ S → S ∈ 𝓝 z) :
    segment ℝ x y ⊆ S := by
  rw [segment_eq_image_lineMap] at i ⊢
  rw [image_subset_iff]
  refine IsClosed.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset
    ((s.preimage AffineMap.lineMap_continuous).inter isClosed_Icc) (by simpa) ?_
  intro t ht d
  refine mem_nhdsWithin_of_mem_nhds (AffineMap.lineMap_continuous.continuousAt
    (i _ (mem_image_of_mem _ ⟨ht.1, ht.2.le⟩) ?_))
  simpa only [← image_subset_iff, ← uIcc_of_le ht.1, ← segment_eq_uIcc,
    image_segment, AffineMap.lineMap_apply_zero] using d

namespace Open
variable (h : Open P) (m : Here P.duct q) {x : ℋ (X 4)}
include h m

def rim (P : Pipe) (q : X 4) : Set (X 4) := P.emb '' Metric.closedBall q P.radius

lemma rim_closed : Ev (IsClosed (rim P q)) := by
  have c : Ev (ContinuousOn P.emb (Metric.closedBall q P.radius)) := by
    unfold ContinuousOn
    rw [Ev.forall_iff]; intro p; rw [Ev.imp_iff]; intro e
    simp only [Metric.mem_closedBall, dist_eq_norm] at e
    exact ((h.uc (m.add (show p-q ≲ P.radius by vdom [e]))).ev_one le_top).mono
      fun b => b.continuousAt.continuousWithinAt
  exact c.mono fun b => ((isCompact_closedBall ..).image_of_continuousOn b).isClosed

lemma rim_inside (i : Ev (x ∈ rim P q)) :
    Inside P.duct x := by
  obtain ⟨r, d⟩ := Ev.exists_iff.mp i
  have k := d.mono And.left
  simp only [Metric.mem_closedBall, dist_eq_norm] at k
  have a : Here P.duct r := m.add (show r-q ≲ P.radius by vdom [k])
  evrw [← d.mono And.right]
  obtain ⟨_, _, s⟩ := h.sound_here a
  exact s.inside a

lemma rim_lip (i : Ev (segment ℝ (P.emb q) x ⊆ rim P q)) :
    P.back x - q ≲ ‖x - P.emb q‖ := by
  suffices P.back x - P.back (P.emb q) ≲ ‖x - P.emb q‖ by
    evrw [h.back_eq m] at this; exact this
  apply dom_segment'
  intro z e
  have u := h.rim_inside m ((i.and e).mono fun b => b.1 b.2)
  evrw [← (show Ev (P.emb (P.back z) = z) from u.eq)]
  obtain ⟨_, _, s⟩ := h.sound_here u.here
  refine ⟨s.back.diff le_top, ?_⟩
  simpa only [jac_mv, one_mul] using! s.jac_back.val.mv (Dom.self_norm (x := x-P.emb q))

lemma rim_ball (d : ¬ K.Lo 0 (‖x-P.emb q‖/P.radius)) :
    Ev (segment ℝ (P.emb q) x ⊆ rim P q) := by
  have i : Ev (∀ z ∈ segment ℝ (P.emb q) x,
      segment ℝ (P.emb q) z ⊆ rim P q → rim P q ∈ 𝓝 z) := by
    rw [Ev.forall_iff]; intro z; rw [Ev.imp_iff]; intro e; rw [Ev.imp_iff]; intro s
    have r : Ev (dist (P.back z) q < P.radius) := by
      have a : z-P.emb q ≲ ‖x-P.emb q‖ := seg_dom Dom.self_norm e
      simp only [dist_eq_norm]
      dominance only [(h.rim_lip m s).trans a.norm, h.radius, d]
    have u := h.rim_inside m (s.mono fun b => b (right_mem_segment ..))
    have e : Ev (P.emb (P.back z) = z) := u.eq
    evt [e, r, (h.inverse u.here).1.ev_one le_top, (h.inverse u.here).2] with e r c g
    change CAt _ P.back (P.emb (P.back z)) at c
    change P.emb ∘ P.back =ᶠ[𝓝 (P.emb (P.back z))] id at g
    rw [e] at c g
    filter_upwards [c.continuousAt (Metric.closedBall_mem_nhds_of_mem r), g]
      with y hy b using ⟨_, hy, b⟩
  evt [i, h.radius, h.rim_closed m] with i p s
  exact induction_segment s ⟨q, Metric.mem_closedBall_self p.le, rfl⟩ i

omit h in
lemma halo (s : Spare P) (d : x-P.emb q ≲ P.radius) :
    Inside P.duct x ∧ P.back x-q ≲ ‖x-P.emb q‖ := by
  obtain ⟨R, a, k⟩ := s
  have rp : Ev (0 < R) := k.radius
  have m' : Here (P.widen R).duct q :=
    let r : P.radius ≲ R := by dominance only [a, rp]
    ⟨m.time.trans r, m.labels.trans r⟩
  have i := k.rim_ball m' (show ¬ K.Lo 0 (‖x-P.emb q‖/R) by dominance only [rp, a, d])
  have g := k.rim_inside m' (i.mono fun b => b (right_mem_segment ..))
  have b : (P.widen R).back x-q ≲ ‖x-P.emb q‖ := k.rim_lip m' i
  exact ⟨⟨m.add (b.trans d.norm), g.eq⟩, b⟩

/-! ### Whole aperture and coverage -/

omit h in
lemma along {r p : ℋ (X 4)} (n : Here P.duct r) (e : Ev (p ∈ segment ℝ q r)) :
    Here P.duct p := by
  have i : Ev (p 0 ∈ uIcc (q 0) (r 0)) := by
    evt [e]
    rw [← segment_eq_uIcc]
    obtain ⟨a, b, u, v, w, g⟩ := e
    exact ⟨a, b, u, v, w, congrArg (fun y => y 0) g⟩
  refine ⟨(m.time_between n i).time, ?_⟩
  have j : Ev (X.tail p ∈ segment ℝ (X.tail q) (X.tail r)) := by
    evt [e]
    obtain ⟨a, b, u, v, w, g⟩ := e
    exact ⟨a, b, u, v, w, congrArg X.tail g⟩
  vdom [seg_dom (n.labels.sub m.labels) j, m.labels]

lemma lip {r : ℋ (X 4)} (n : Here P.duct r) :
    P.emb r - P.emb q ≲ ‖r-q‖ := by
  apply dom_segment'
  intro z e
  have a := along m n e
  refine ⟨(h.uc a).diff le_top, ?_⟩
  simpa only [one_mul] using (h.deriv_bd a).eval
    (show r-q ≲ ‖r-q‖ from Dom.self_norm)

omit m in
lemma lip_now (v : y ≲ P.radius) (i : Ev (t ∈ P.span)) (j : Ev (u ∈ P.span)) :
    max (P.now y t - P.now y u) 0 ≲ max (t-u) 0 := by
  by_cases e : Ev (u < t)
  · have k : P.now y t - P.now y u ≲ 1*‖t-u‖ := by
      apply dom_interval; intro z d
      obtain ⟨_, _, b⟩ := h.day (show Ev (z ∈ P.span) by
        evt [i, j, d]
        rw [← segment_eq_uIcc] at d
        exact (convex_Icc ..).segment_subset j i d) v
      exact ⟨_, b.deriv, Scale.Bd.zero_iff.mp b.rate.bd⟩
    vdom [k, e]
  · have w : Ev (P.now y t ≤ P.now y u) := by
      evt [i, j, Ev.not_iff.mpr e, h.mono v] with i j r g
      exact g.monotoneOn i j (not_lt.mp r)
    vdom [w]

public lemma fwd_here : Here P.duct (P.fwd (q 0) (X.tail q)) := by
  refine ⟨?_, by simpa [fwd] using m.labels⟩
  have g : Ev (q 0 ∈ P.span) :=
    (h.room_clock m).mono fun b => Ioo_subset_Icc_self b
  have x := h.lip_now m.labels (h.both.mono And.left) g
  have y := h.lip_now m.labels g (h.both.mono And.right)
  have t := m.time
  simp only [over, duct, fwd, X.cons_zero] at t ⊢
  vdom [x, y, t, h.start m.labels, h.finish m.labels]

lemma when_fwd : Ev (P.when (P.fwd (q 0) (X.tail q)) = q 0) := by
  evt [h.unique (h.fwd_here m), h.room_clock m] with g i
  exact (g _ (Ioo_subset_Icc_self i) (by simp [fwd])).symm

public lemma emb_fwd :
    Ev (P.emb (P.fwd (q 0) (X.tail q)) = P.point (q 0) (X.tail q)) := by
  evt [h.when_fwd m] with g
  rw [emb, g]; simp [fwd]

omit m in
public lemma clear (s : Spare P)
    (d : ∀ q : ℋ (X 4), Here P.duct q → Sound P.duct P.g q a b) :
    Clear P.duct P.g a b where
  pos := h.radius
  stop := h.stop
  sound := fun m => d _ m
  halo := fun m => halo m s
  lip := fun m => h.lip m
  mono := by
    intro t u y m n
    have my : y ≲ P.radius := by simpa using! m.labels
    evt [h.read m, h.read n, h.mono my] with g k p
    simp only [X.tail_cons, X.cons_zero] at g k
    exact (p.le_iff_le (Ioo_subset_Icc_self g.1) (Ioo_subset_Icc_self k.1)).symm.trans
      (by rw [g.2, k.2])
  cover := fun m => ⟨_, h.fwd_here m, h.when_fwd m⟩

omit m in
public lemma near (m : Here P.duct q) :
    ¬ K.Lo 0 (P.when q - q 0) := by
  obtain ⟨_, _, a⟩ := h.sound_here m; exact a.clock

end Open

end Pipe

/-! ### Particular duct for the tuned metric

Here we specify all entering choices for the particular application,
including the full clock on a track. The global clock adds together
all the localized adjustments: near the launch and arrival gates,
and near each shutter.
-/

namespace Plant

open Kit

@[expose] public section
open scoped Price
variable [Epoch] [Cur]

def W (p : Port) := txWire tuned.1 p

def gate (p : Port) := sillAt p.gate 0

def dst (p : Port) := sillAt (board.dst p).gate (board.shift p)

def launch (p : Port) := (gate p).pose (optic.label p) (optic.chirp p)

def face (s : Sill) :=
  blend s.clock (s.time-margin) (s.time+margin) margin

def localClock (p : Port) (j : ℕ) :=
  clockOf (uTubeOn tuned ⟨p, j, 0⟩) ((W p).leg j).t

def localSum (p : Port) (x : X 4) :=
  ∑ j ∈ Finset.range (W p).n, (localClock p j x - x 0)

def civil (p : Port) (x : X 4) :=
  open Classical in face (gate p) x +
    if board.IsWire p then face (dst p) x - x 0 + localSum p x else 0

@[price_unfold] def padding := H.val ^ (-0.1:ℝ)

def frame (p : Port) : Pipe where
  birth := (gate p).time
  stop := open Classical in
    if board.IsWire p then (Cast.stem (board.dst p) (board.shift p)).stop 50
    else (Cast.stem p 0).stop 50
  pad := padding
  g := ER.tensor g0
  launch := launch p
  clock := civil p
  radius := ductRadius p

end
end Plant

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens
