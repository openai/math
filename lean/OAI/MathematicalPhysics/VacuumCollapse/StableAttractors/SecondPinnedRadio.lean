module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.FilmData
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Steer.Dye
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.JEq
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.ChartAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Velocity
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTapeJets
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Coeff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Cv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.Contact
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.StateAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.VelocityAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsLaw
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySlice

/-!
# Model dynamics at a source

For the source exclusion. Fix a play `q` and
a comparison equation `B` on the torus. Use Eulerian variables:
a metric perturbation in laboratory coordinates composed with the fixed
chart for `q` (not perturbing the chart). Alongside it we track slot
variations (including pose). Use augmented states as in the actual
dynamics but interpret wave data as Cauchy data in these Eulerian variables,
**not** snapshots after the chart/cusp correction.

* `drive` expresses slot variation speed at the source. The Eulerian
  wave is read only via its spacetime jet at focus. `drive_wave`:
  agreement with laboratory velocity via the tape Jacobian.
  `drive_kick`: pose part uses only spatial jets.
* `track` evolves this model system between arbitrary times:
  wave propagation (`film`) and a forced linear ODE depending on it.
* `OnAir`: sufficient regularity so that this works at level workHi.
  `Master` also good for smooth trajectories. `Band`: model-family
  convergence hypotheses; gives propagation of strong convergence of
  data. For the slots even bounded weak convergence suffices (use strong
  convergence one level down).

The next step (Badge) is a triangular state correction to match the actual
snapshots from below.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

open Set Filter Topology
open ContinuousLinearMap

/-! ## Complexifying a linear map -/

namespace Steer.Dye
variable {E F X Y : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [SMul ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [SMul ℂ Y]
  (a : Dye X E) (b : Dye Y F)

/-- Complexification of an ℝ-linear map, itself as a continuous linear map. -/
def paint : (E →L[ℝ] F) →L[ℝ] (X →L[ℝ] Y) :=
  compL ℝ X _ Y b.both ∘L
    (piEquivL ℝ X (fun _ : Bool => F)).toContinuousLinearMap ∘L
    ContinuousLinearMap.pi (fun i => (compL ℝ X E F).flip (a.part i))

lemma part_paint (L : E →L[ℝ] F) (x : X) (i) :
    b.part i (a.paint b L x) = L (a.part i x) := b.read i _

lemma paint_smul (L : E →L[ℝ] F) (x : X) (z : ℂ) :
    a.paint b L (z • x) = z • a.paint b L x :=
  b.ext fun i => by rw [part_paint, b.smul, a.smul, part_paint, part_paint]; simp

end Steer.Dye

namespace Pinned.Mirage
open StableAttractors.Extensions
open scoped Source.Config
open Aug ER Cyl Steer
open Source (Config Slots Pose GTape)

/-! ## Source and motor -/

/-- The source in aligned coordinates (image under φ is the ray in the laboratory). -/
def line (t : ℝ) := X.cons t focus

abbrev Knob (c : Config) := Source.Key c → ℂ
abbrev Ribbon (c : Config) := Tape (Fin 4) (Ten ℂ) c.arity

def dial (c : Config) : Dye (Knob c) (Pose c) := scalar.rows _
def reader (c : Config) : Dye (Ribbon c) (GTape c.arity) := ten.rows _

variable {c : Config}

/-- Inject perturbations of the lab metric and slots into the Jacobian argument;
frozen data, rates and time stay fixed. -/
def pilot (c : Config) :
    GTape c.arity × Slots c →L[ℝ] (Source.DTape c.arity × GTape c.arity × Rates × ℝ × Slots c) :=
  (0 : _ →L[ℝ] Source.DTape c.arity).prod ((fst ..).prod
    ((0 : _ →L[ℝ] Rates).prod ((0 : _ →L[ℝ] ℝ).prod (snd ..))))

def engine (q : Play c) (t : ℝ) : (GTape c.arity × Slots c) →L[ℝ] Slots c :=
  (Source.velJac (tape _ q.par.base.data (q.ray t)) (tape _ q.g (q.ray t))
    q.rates (q.slots t)).comp (pilot c)

/-- The velocity Jacobian on these inputs, complexified. -/
def motor (q : Play c) (t : ℝ) : (Ribbon c × Panel c) →L[ℝ] Panel c :=
  ((reader c).prod (desk c)).paint (desk c) (engine q t)

/-- The metric tape for the motor. -/
def printout (q : Play c) (u : Tensor ℂ) (t : ℝ) : Ribbon c :=
  tape _ (u ∘ q.psi) (q.ray t)

/-- Drive the slots, reading an Eulerian wave (aligned). -/
def drive (q : Play c) (t : ℝ) (u : Tensor ℂ) (z : Panel c) : Panel c :=
  motor q t (printout q u t, z)

variable {q : Play c} {s t : ℝ} {u v : Tensor ℂ}

private lemma motor_part [c.Ready] (h : q.Host) (hu : CAt (c.arity + 1) u (q.ray t))
    (z : Panel c) (i) :
    (desk c).part i (motor q t (tape _ u (q.ray t), z)) =
      Source.linVelocity q.par.base q.g (fun y => ten.part i (u y)) q.rates 0 t (q.slots t)
        ((desk c).part i z) := by
  have hu' := hu.lower (show (c.arity : ℕ∞) ≤ _ from le_self_add)
  simp only [motor, Dye.part_paint, Source.linVelocity_eq (h.usable t) (hu.clm (ten.part i)),
    Play.event_ray, tape_clm _ hu']
  rfl

section
variable (hc : q.Charts ⊤)
include hc

/-- Drive on a wave in laboratory coordinates (composed with φ) is precisely
the complexified linearized velocity. -/
lemma drive_wave [c.Ready] (h : q.Host) {x : Run c ℂ}
    (hx : CAt (c.arity + 1) x.g (q.ray t)) :
    drive q t (x.g ∘ q.phi) (x.slots t) = Steer.velocity q x t := by
  have he : (x.g ∘ q.phi) ∘ q.psi = x.g := funext fun _ => congrArg x.g (hc.phi_psi _)
  unfold drive printout
  rw [he]
  apply (desk c).ext
  intro i
  rw [motor_part h hx, velocity_part]
  rfl

lemma through_psi : q.psi (q.ray t) = line t := hc.psi_phi _

private lemma laboratory {k} (hu : CAt k u (line t)) :
    CAt k (u ∘ q.psi) (q.ray t) :=
  CAt.thenPost ((hc.psi_reg _).lower le_top) ((through_psi hc).symm ▸ hu)

lemma drive_congr (h : JEq (line t) c.arity u v) (z) : drive q t u z = drive q t v z := by
  rw [← through_psi hc] at h
  unfold drive printout
  rw [(h.pre ((hc.psi_reg _).lower le_top)).tape le_rfl]

lemma drive_sub (hu : CAt c.arity u (line t)) (hv : CAt c.arity v (line t)) (z w) :
    drive q t (u - v) (z - w) = drive q t u z - drive q t v w := by
  unfold drive
  rw [← map_sub]
  exact congrArg (motor q t) (Prod.ext (tape_sub (laboratory hc hu) (laboratory hc hv)) rfl)

private lemma drive_smul (hu : CAt c.arity u (line t)) (z) (a : ℂ) :
    drive q t (a • u) (a • z) = a • drive q t u z := by
  unfold drive motor
  rw [← Dye.paint_smul]
  exact congrArg (motor q t) (Prod.ext (tape_clm (a • ContinuousLinearMap.id ℝ (Ten ℂ))
    (laboratory hc hu)) rfl)

lemma drive_zero : drive q t 0 0 = 0 := by
  simpa using drive_smul hc (t := t) (u := 0) contDiffAt_const 0 0

lemma read_reg {k} (hu : CAt (k + c.arity) u (line t)) : CAt k (printout q u) t :=
  ((hc.ray_reg _).lower le_top).thenPost ((laboratory hc hu).tape _ le_rfl)

end

/-! ## Spatial reading for pose component -/

/-- Pose part of the drive via a still (freeze the aligned wave in time). -/
def kick (q : Play c) (t : ℝ) (v : X 3 → Ten ℂ) (z : Panel c) : Knob c :=
  (drive q t (v ∘ X.tail) z).1.1

private lemma pose_part [c.Ready] (h : q.Host) {g g' : TenF}
    (hg : CAt (c.arity + 1) g (q.ray t)) (hg' : CAt (c.arity + 1) g' (q.ray t))
    (he : ∀ y, g (X.cons t y) = g' (X.cons t y)) (z) :
    (Source.linVelocity q.par.base q.g g q.rates 0 t (q.slots t) z).1.1 =
      (Source.linVelocity q.par.base q.g g' q.rates 0 t (q.slots t) z).1.1 := by
  have h₁ := (Source.linVelocity_hasDerivAt (h.usable t) hg 0 z).fst_val.fst_val
  have h₂ := (Source.linVelocity_hasDerivAt (h.usable t) hg' 0 z).fst_val.fst_val
  refine h₁.unique (h₂.congr_of_eventuallyEq (.of_forall fun a => ?_))
  simp [Source.velocity, Source.frameVel, tensor, he]

lemma line_tail : (line t).tail = focus := by simp [line]

section
variable {f g : X 3 → Ten ℂ}

private lemma still {k} (hf : CAt k f focus) : CAt k (f ∘ X.tail) (line t) := by
  rw [← line_tail (t := t)] at hf
  exact hf.comp _ (X.tailL 3).contDiff.contDiffAt

variable (hc : q.Charts ⊤)
include hc

/-- The still suffices for pose velocity because its nonlinear counterpart
reads the lab metric on a single time slice, and the charts preserve time. -/
lemma drive_kick [c.Ready] (h : q.Host) (hu : CAt (c.arity + 1) u (line t)) (z) :
    (drive q t u z).1.1 = kick q t (Wave.slice u t) z := by
  let v := Wave.slice u t ∘ X.tail
  have hv : CAt (c.arity + 1) v (line t) := still (Wave.cAt_slice hu)
  have hu' := laboratory hc hu
  have hv' := laboratory hc hv
  apply (dial c).ext
  intro i
  change ((desk c).part i (drive q t u z)).1.1 = ((desk c).part i (drive q t v z)).1.1
  unfold drive printout
  rw [motor_part h hu', motor_part h hv']
  refine pose_part h (hu'.clm _) (hv'.clm _) (fun y => congrArg (ten.part i) ?_) _
  change u _ = u (X.cons t (q.psi (X.cons t y)).tail)
  exact congrArg u (by simpa using (X.cons_tail (q.psi (X.cons t y))).symm)

lemma kick_congr (he : JEq focus c.arity f g) (z) : kick q t f z = kick q t g z := by
  rw [← line_tail (t := t)] at he
  unfold kick
  rw [drive_congr hc (he.pre (X.tailL 3).contDiff.contDiffAt)]

lemma kick_sub (hf : CAt c.arity f focus) (hg : CAt c.arity g focus) (z w) :
    kick q t (f - g) (z - w) = kick q t f z - kick q t g w :=
  congrArg (fun u : Panel c => u.1.1) (drive_sub hc (still hf) (still hg) z w)

lemma kick_smul (hf : CAt c.arity f focus) (z) (a : ℂ) :
    kick q t (a • f) (a • z) = a • kick q t f z :=
  congrArg (fun u : Panel c => u.1.1) (drive_smul hc (still hf) z a)

lemma kick_zero : kick q t 0 0 = 0 :=
  congrArg (fun u : Panel c => u.1.1) (drive_zero hc)

end

lemma motor_shift (h : q.Host) : Function.Periodic (motor q) q.L := by
  have he := (h.settings.periodic.base 1).data.shift_eq
  simp only [Int.cast_one, one_mul] at he
  have hp : Periodic q.par.base.data q.L := congrFun he
  intro t
  unfold motor engine
  simp only [h.solves.charts.ray_shift_one, Function.Periodic.tape_jet hp _ _,
    Function.Periodic.tape_jet h.solves.periodic.g _ _, h.solves.periodic.slots t]

lemma kick_shift (h : q.Host) (t f z) : kick q (t + q.L) f z = kick q t f z := by
  have hc := h.solves.charts
  have hp : Periodic ((f ∘ X.tail) ∘ q.psi) q.L := fun x => by simp [hc.psi_shift_one]
  unfold kick drive printout
  rw [hc.ray_shift_one, motor_shift h, Function.Periodic.tape_jet hp]

/-! ## Forced linear ODE -/

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {m : ℝ → (F × E) →L[ℝ] E} {f : ℝ → F}

private lemma driven (hm : Continuous m) (hf : Continuous f) (s t : ℝ) (x : E) :
    Ode.Flows (fun r z => m r (f r, z)) s t x := by
  let A (r : ℝ) := (m r).comp (inr ..)
  let g (r : ℝ) := m r (f r, 0)
  have ha : Continuous A := hm.clm_comp continuous_const
  have hg : Continuous g := hm.clm_apply (hf.prodMk continuous_const)
  have hs (r z) : m r (f r, z) = A r z + g r := by
    change _ = m r (0, z) + m r (f r, 0)
    rw [← map_add]; simp
  simp_rw [hs]
  exact Ode.Coeff.flows_affine (fun _ _ => (contDiff_zero.mpr ha).contDiffAt)
    (fun _ _ => (contDiff_zero.mpr hg).contDiffAt) _

private lemma driven_cv {M : ℋ (ℝ → (F × E) →L[ℝ] E)} {G : ℋ (ℝ → F)}
    {S T : ℋ ℝ} {X : ℋ E} {x} {k} (hk : 1 ≤ k)
    (hm : ∀ {r : ℋ ℝ} {u}, Cv r u → CvJet k M r m u)
    (hf : ∀ {r : ℋ ℝ} {u}, Cv r u → CvJet k G r f u)
    (hs : Cv S s) (ht : Cv T t) (hx : Cv X x) :
    CvJet k (fun u => Ode.flow (fun r z => M r (G r, z)) S u X) T
      (fun u => Ode.flow (fun r z => m r (f r, z)) s u x) t := by
  let := Axes.ofBasis (Module.finBasis ℝ E)
  have cm : Continuous m :=
    continuous_iff_continuousAt.mpr fun _ => (hm cv_const).reg.continuousAt
  have cf : Continuous f :=
    continuous_iff_continuousAt.mpr fun _ => (hf cv_const).reg.continuousAt
  have hc := Ode.cvJet_flow_of_family (v := fun r z => M r (G r, z)) hk
    (driven cm cf _ _ _) hs ht hx (fun _ _ _ _ hr _ hz =>
      let id := CvJet.id (k := k) (hr.prodMk_nhds hz)
      ((hm hr).comp id.fst).eval (((hf hr).comp id.fst).prodMk id.snd))
  have hpath := (CvJet.const (k := k) hs).prodMk ((CvJet.id ht).prodMk (CvJet.const hx))
  exact hpath.thenPost hc.2

end

/-! ## Tracking -/

abbrev Eqn := Wave.LinearEq IdS

def film (B : Eqn) (s : ℝ) (x : State c) : Tensor ℂ :=
  flight B s x.wave

def ticks (q : Play c) (B : Eqn) (s : ℝ) (x : State c) (t : ℝ) : Panel c :=
  Ode.flow (fun r => drive q r (film B s x)) s t x.slots

/-- Augmented comparison dynamics in aligned Eulerian data: torus propagation
for the wave and forced ODE for the slots. -/
def track (q : Play c) (B : Eqn) (s t : ℝ) (x : State c) : State c :=
  (ticks q B s x t, relay B s t x.wave)

/-- Sufficient high regularity. -/
structure OnAir (q : Play c) (B : Eqn) : Prop extends q.Charts ⊤ where
  motor_cont : Continuous (motor q)
  closed : Closed (workHi c) B

/-- Smooth-model hypotheses. -/
structure Master (q : Play c) (B : Eqn) : Prop extends q.Charts ⊤ where
  motor_reg (s : ℝ) : CAt ⊤ (motor q) s
  closed : Closed ⊤ B

variable {B : Eqn} {x : State c}

lemma Master.finite (h : Master q B) : OnAir q B :=
  ⟨h.toCharts, continuous_iff_continuousAt.mpr fun t => (h.motor_reg t).continuousAt,
    h.closed.lower le_top⟩

def couple (u : Tensor ℂ) (t : ℝ) (y : X 3) : Pair :=
  (u (X.cons t y), pd 0 u (X.cons t y))

lemma ten_workHi : 10 ≤ workHi c := by unfold workHi; omega

namespace OnAir
variable (h : OnAir q B)
include h

private lemma fly (hx : Hi x) : Relay (workHi c) B s x.wave :=
  h.closed.relay ten_workHi (State.has_wave hx)

lemma track_hi (hx : Hi x) : Hi (track q B s t x) :=
  State.has_iff_wave.mpr ((h.fly (s := s) hx).has t)

lemma init (hx : Hi x) : track q B s s x = x :=
  Prod.ext Ode.flow_self (h.fly hx).self

lemma value (hx : Hi x) : data (track q B s t x) = couple (film B s x) t :=
  funext ((h.fly hx).value t)

lemma wave (hx : Hi x) (z) :
    pds [0, 0] (film B s x) z = (B z).acc (film B s x) z :=
  (h.fly hx).wave _

variable [c.Ready]

lemma film_reg (hx : Hi x) (z) : CAt c.W (film B s x) z :=
  ((h.fly hx).reg z trivial).lower (by budget c [])

lemma flows (hx : Hi x) :
    Ode.Flows (fun r => drive q r (film B s x)) s t x.slots :=
  driven h.motor_cont (continuous_iff_continuousAt.mpr fun _ =>
    (read_reg (k := 0) h.toCharts ((h.film_reg hx _).lower (by budget c []))).continuousAt)
    s t x.slots

lemma tick (hx : Hi x) (t) :
    HasDerivAt (ticks q B s x) (drive q t (film B s x) (ticks q B s x t)) t :=
  (h.flows hx).hasDerivAt

/-- Reset both the wave and slot trajectories at any intermediate time. -/
lemma paste (hx : Hi x) (u : ℝ) :
    track q B t u (track q B s t x) = track q B s u x := by
  refine Prod.ext ?_ (h.closed.relay_relay ten_workHi _ _ _ (State.has_wave hx))
  have he : film B t (track q B s t x) = film B s x :=
    h.closed.takeoff ten_workHi _ _ (State.has_wave hx)
  change Ode.flow (fun r => drive q r (film B t (track q B s t x))) t u _ = _
  rw [he]
  exact (h.flows hx).flow_change (h.flows hx)

lemma ticks_zero : ticks q B s 0 t = 0 := by
  have hf : film B s (0 : State c) = 0 := by
    funext z
    obtain ⟨_, ho⟩ := h.closed.op ten_workHi s (z 0)
    change ((relay B s _ 0).value _).1 = _
    rw [ho.zero]
    change (data (0 : State c) _).1 = _
    rw [data_zero]
    rfl
  refine (h.flows (nil_hi c)).flow_of_sol (z := fun _ => 0) (fun _ _ => ?_) rfl
  rw [hf, drive_zero h.toCharts]
  exact hasDerivWithinAt_const ..

end OnAir

open scoped _root_.ContDiff

namespace Master
variable (h : Master q B)
include h

lemma film_smooth (hx : Deep x) : ContDiff ℝ ∞ (film B s x) := by
  refine contDiff_infty.mpr fun n => contDiff_iff_contDiffAt.mpr fun z => ?_
  have hv := (h.closed.lower le_top).relay (s := s) (Nat.le_add_left 10 n) (State.has_wave (hx _))
  simpa [CAt, film] using (hv.reg z trivial).lower (Nat.cast_le.mpr (by omega : n ≤ _))

lemma ticks_smooth (hx : Deep x) : ContDiff ℝ ∞ (ticks q B s x) :=
  contDiff_iff_contDiffAt.mpr fun t => (driven_cv (k := ⊤) le_top
    (fun hc => CvJet.fixed (h.motor_reg _) hc)
    (fun hc => CvJet.fixed (read_reg h.toCharts (h.film_smooth hx).contDiffAt) hc)
    (cv_const (a := s)) (cv_const (a := t)) (cv_const (a := x.slots))).reg

end Master

/-! ## Convergence -/

/-- The metric value component of state data ("position" side). -/
def side (x : State c) (y : X 3) := (data x y).1

/-- Convergence at the source sufficient for reading and tracking. -/
structure Band (p : ℋ (Play c)) (q : Play c) (A : ℋ Eqn) (B : Eqn) : Prop where
  mirror : Mirror A B
  limit : q.Charts ⊤
  psi {x : ℋ (X 4)} {y} : Cv x y → CvJet ⊤ p.psi x q.psi y
  ray {s : ℋ ℝ} {t} : Cv s t → CvJet ⊤ p.ray s q.ray t
  mot {s : ℋ ℝ} {t} : Cv s t → CvJet ⊤ (motor p) s (motor q) t

namespace Band
variable {p : ℋ (Play c)} {A : ℋ Eqn} (h : Band p q A B) {S T : ℋ ℝ}
include h

lemma master : Master q B :=
  ⟨h.limit, fun _ => (h.mot cv_const).reg, h.mirror.limit⟩

lemma steady : Band q q B B where
  mirror := h.mirror.steady
  limit := h.limit
  psi hc := CvJet.fixed (h.limit.psi_reg _) hc
  ray hc := CvJet.fixed (h.limit.ray_reg _) hc
  mot hc := CvJet.fixed (h.master.motor_reg _) hc

private lemma read_cv {U : ℋ (Tensor ℂ)} (ht : Cv T t)
    (hu : ∀ {z : ℋ (X 4)} {y}, Cv z y → CvJet (1 + c.arity) U z u y) :
    CvJet 1 (printout p U) T (printout q u) t := by
  have hr := h.ray ht
  have hp := h.psi hr.val
  exact (((hu hp.val).comp (hp.lower le_top)).tape_jet le_rfl).comp (hr.lower le_top)

variable [c.Ready] {z : ℋ (State c)}

private lemma film_cv (hs : Cv S s) (hz : Haze z x) {y : ℋ (X 4)} {v} (hy : Cv y v) :
    CvJet (1 + c.arity) (film A S z) y (film B s x) v :=
  (h.mirror.converge_jet (by budget c []) hz.wave hs hy).lower (by budget c [])

lemma ticks_cv (hs : Cv S s) (ht : Cv T t) (hz : Haze z x) :
    Cv (ticks p A S z T) (ticks q B s x t) :=
  (driven_cv (k := 1) le_rfl (fun hc => (h.mot hc).lower le_top)
    (fun hc => h.read_cv hc (fun hy => h.film_cv hs hz hy))
    hs ht hz.slots).val

lemma track_cv (hs : Cv S s) (ht : Cv T t) (hz : Sharp z x) :
    Sharp (track p A S T z) (track q B s t x) :=
  levelCv_iff.mpr ⟨h.ticks_cv hs ht hz.haze, h.mirror.converge ten_workHi hz.wave hs ht⟩

omit h [c.Ready] in
private lemma still_side {n : ℕ} (hn : 10 ≤ n) (hb : Closed n B) (hx : x.Has n) :
    side x ∘ X.tail = film B 0 x ∘ X.cons 0 ∘ X.tail := by
  have e := hb.relay (s := 0) hn (State.has_wave hx)
  funext y
  have he := e.value 0 y.tail
  rw [e.self] at he
  exact (congrArg Prod.fst he :)

lemma kick_cv (ht : Cv T t) (hz : Haze z x) :
    Cv (kick p T (side z) z.slots) (kick q t (side x) x.slots) := by
  suffices hr : CvJet 1 (printout p (side z ∘ X.tail)) T (printout q (side x ∘ X.tail)) t by
    have hm := (h.mot ht).val.clm_apply (hr.val.prodMk_nhds hz.slots)
    exact (hm.post continuousAt_fst).post continuousAt_fst
  have hn : 10 ≤ workHi c - 1 := by budget c []
  apply h.read_cv ht
  intro y v hy
  have hc := CvJet.fixed (show CAt (1 + c.arity) (X.cons 0 ∘ X.tail) v by unfold CAt; fun_prop) hy
  refine ((h.film_cv (cv_const (a := 0)) hz hc.val).comp hc).congr ?_ ?_
  · evt [h.mirror.closed (workHi c - 1), hz.ev] with hb hz
    rw [still_side hn hb hz]
  · rw [still_side hn (h.mirror.limit.lower le_top) hz.has]

end Band

/-- Input for the steering argument: comparison equation comes from
a steering model on a neighborhood of the line through one period. -/
def Calibrated (q : Play c) (B : Eqn) : Prop :=
  q.Host ∧ Steerable q ∧ ∃ g, Model q g ∧
    ∀ t ∈ Icc 0 q.L, B =ᶠ[𝓝 (line t)] (q.par.base.eWave g).align q.phi

end Pinned.Mirage

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
