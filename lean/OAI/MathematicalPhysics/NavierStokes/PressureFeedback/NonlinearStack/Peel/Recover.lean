module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Peeler
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.AnalyticInfrastructure
public import OAI.Analysis.AsymptoticField.GaugeSpace.DifferentialLayer.LayerNaturality
public import OAI.Analysis.AsymptoticField.GaugeSpace.DifferentialLayer.PullPush
import OAI.Tactic.TinyLinarith.SmallLinearGoals

/-!
# Recovering a parent

The main technical lemma `Kit.recover` for factoring a leaf. Works in
a single cell (coordinates in that slot's wavelength units). Given
child Y, finds a slow parent motion P and relabel velocity v

* reproducing Y,
* satisfying the mean condition that pushing v gives zero.

This part needs **no** momentum hypotheses. To do the recovery:

* Linear model, at the Jacobian M of avg Y.
* Estimate its inverse via Piola.
* Update a pair of velocities, solving a linear system.
* Find a fixed point. The update preserves analytic discs and
  takes a ball strictly inside itself in the stock gauges.

We work throughout on velocities (with launch positions fixed) to avoid
paying for time derivatives, even of cheap fields.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.GaugeSpace
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.NonlinearStack.Peel

open Analysis.AsymptoticField DifferentialLayer Matrix

section
variable {A : Type} [Scale] [NormedCommRing A] [IsUltrametricDist A]
variable [Algebra ℚ A] [NormedAlgebra 𝓡 A]

/-- Volume-preserving input Y.

* W is the subalgebra corresponding to the slot prefix constraint.
* K is the ideal corresponding to support in the core.
* Launch position is slow; velocity oscillation is supported in the
  core. We have price p on velocity oscillation and deformation
  (Jacobian together with rate of change). -/
structure Shot (c : DifferentialLayer.Cell A) (u : Gauge A) (p : ℝ)
    (W K : A → Prop) (Y : DifferentialLayer.Vec A) : Prop where
  full : c.Inv1 W
  ideal : c.Ideal K
  pref : DifferentialLayer.VPred W Y
  init : c.Slow (c.init ∘ Y)
  vol : c.Volume Y
  cost : u.defo.B (c.deform Y) p
  osc : u.vec.B (c.osc ∘ c.velocity Y) p
  core : DifferentialLayer.VPred K (c.osc ∘ c.velocity Y)

/-- Preliminary output, before restoring the momentum equation. -/
structure Recovery (c : DifferentialLayer.Cell A) (u : Gauge A) (p : ℝ) (W K : A → Prop)
    (Y P v : DifferentialLayer.Vec A) : Prop where
  pref : DifferentialLayer.VPred W P
  slow : c.Slow P
  fee : u.defo.B (c.deform P) p
  v_fee : u.vec.B v (10 * p)
  full : DifferentialLayer.VPred W v
  core : DifferentialLayer.VPred K v
  lift : c.lift P v = Y
  mean : c.push (c.h v) ∘ v = 0

end

/-! ## Algebra of the update -/

section Algebra
variable {A : Type} [CommRing A] (c : DifferentialLayer.Cell A)

/-- Transport increment rate v by matrix F (conjugating by integration,
so applying F to *displacements*, not velocities). -/
def stride (F : DifferentialLayer.Mat3 A) (v : DifferentialLayer.Vec A) : DifferentialLayer.Vec A :=
  F *ᵥ v + F.map c.dt *ᵥ c.h v

lemma stride_sub (F u v) : stride c F (u - v) = stride c F u - stride c F v := by
  have : c.h (u - v) = c.h u - c.h v := funext fun i => c.prim.map_sub ..
  simp only [stride, this, mulVec_sub, add_sub_add_comm]

/-- Jacobian of the slow barycenter. -/
def floorJac (Y : DifferentialLayer.Vec A) :
    DifferentialLayer.Mat3 A := DifferentialLayer.jacobian c.d (c.avg ∘ Y)

/-- Frozen reference deformation used for the update. -/
def floorPair (Y : DifferentialLayer.Vec A) : DifferentialLayer.Defo A :=
  (floorJac c Y, floorJac c (c.velocity Y))

/-- Candidate parent with velocity correction avg x. -/
def parent (Y x : DifferentialLayer.Vec A) : DifferentialLayer.Vec A := (c.avg ∘ Y) + c.h (c.avg ∘ x)

variable {c} (l : c.Laws)
include l

lemma stride_eq (F u) : stride c F u = c.dt ∘ (F *ᵥ c.h u) := by
  have : c.dt ∘ c.h u = u := funext fun _ => l.dt_prim _
  rw [stride, DifferentialLayer.der_mulVec, this, add_comm]

lemma stride_prim (F u) : c.h (stride c F u) = F *ᵥ c.h u := by
  rw [stride_eq l]
  funext i
  change c.prim (c.dt _) = _
  rw [l.prim_dt, sub_eq_self]
  simp only [mulVec, dotProduct, Cell.h, Function.comp_apply, map_sum, map_mul,
    l.init_prim, mul_zero, Finset.sum_const_zero]

lemma stride_inv {F G} (hg : F * G = 1) (u) : stride c F (stride c G u) = u := by
  rw [stride_eq l, stride_prim l, mulVec_mulVec, hg, one_mulVec]
  exact funext fun _ => l.dt_prim _

lemma stride_avg {F} (hf : c.SlowM F) (u) :
    c.avg ∘ stride c F u = stride c F (c.avg ∘ u) := by
  rw [stride_eq l, stride_eq l]
  funext i
  simp only [Function.comp_apply, ← l.dt_avg _, mulVec, dotProduct, map_sum,
    l.avg_mul_left (hf _ _), Cell.h, ← l.prim_avg _]

lemma stride_osc {F} (hf : c.SlowM F) (u) :
    stride c F (c.osc ∘ u) = c.osc ∘ stride c F u := by
  change stride c F (u - (c.avg ∘ u)) = _
  rw [stride_sub, ← stride_avg l hf]
  rfl

lemma floorJac_slow (Y) : c.SlowM (floorJac c Y) :=
  l.slow_jacobian fun _ => l.slow_avg _

lemma floorJac_eq (Y) : floorJac c Y = (DifferentialLayer.jacobian c.d Y).map c.avg :=
  Matrix.ext fun _ j => l.d_avg j _

lemma floorJac_dt (Y) :
    (floorJac c Y).map c.dt = floorJac c (c.velocity Y) := by
  ext
  simp only [floorJac, DifferentialLayer.jacobian_apply,
    map_apply, Function.comp_apply, Cell.velocity, l.dt_d _ _,
    l.dt_avg _]

/-- The average adjugate is an approximate right inverse to the average
Jacobian. Indeed on the RHS we have only the slow divergence. -/
lemma floorJac_piola {Y : DifferentialLayer.Vec A} (hy : c.Volume Y) (i j) :
    (1 - floorJac c Y * (DifferentialLayer.jacobian c.d Y).adjugate.map c.avg) i j =
      ∑ k, c.d k (c.avg (c.osc (Y i) * (DifferentialLayer.jacobian c.d Y).adjugate k j)) := by
  have inv (i j) : (1 : DifferentialLayer.Mat3 A) i j =
      c.avg ((DifferentialLayer.jacobian c.d Y *
        (DifferentialLayer.jacobian c.d Y).adjugate) i j) := by
    unfold Cell.Volume at hy
    rw [mul_adjugate, hy, one_smul, one_apply]
    split
    · exact l.avg_one.symm
    · exact (map_zero _).symm
  rw [Matrix.sub_apply, mul_apply, inv]
  simp_rw [l.d_avg _ _, DifferentialLayer.der_mul]
  rw [← map_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    (DifferentialLayer.jacobian_rows l.dd Y).piola, mul_zero,
    add_zero]
  have e (k) : c.d k (c.osc (Y i)) = DifferentialLayer.jacobian c.d Y i k - floorJac c Y i k :=
    map_sub (c.d k) (Y i) (c.avg (Y i))
  simp only [e, sub_mul, mul_apply, map_sum, map_sub, l.avg_mul_left (floorJac_slow l Y i _),
    Finset.sum_sub_distrib, map_apply]

lemma parent_slow (Y x) : c.Slow (parent c Y x) :=
  fun _ => (l.slow_avg _).add (l.slow_prim (l.slow_avg _))

lemma parent_init {Y} (hy : c.Slow (c.init ∘ Y)) (x) :
    c.init ∘ parent c Y x = c.init ∘ Y := by
  funext i
  simp only [parent, Function.comp_apply, Pi.add_apply, Cell.h, map_add, l.init_avg _,
    l.init_prim, add_zero]
  exact hy i

lemma parent_vel (Y x) :
    c.velocity (parent c Y x) = (c.avg ∘ c.velocity Y) + (c.avg ∘ x) := by
  funext i
  simp only [parent, Cell.velocity, Cell.h, Function.comp_apply, Pi.add_apply, map_add,
    l.dt_avg _, l.dt_prim]

lemma parent_deform (Y x) :
    c.deform (parent c Y x) = floorPair c Y +
      (floorJac c (c.h x), floorJac c x) := by
  have : c.h (c.avg ∘ x) = c.avg ∘ c.h x := funext fun _ => l.prim_avg _
  rw [Cell.deform, parent_vel l, parent, this,
    DifferentialLayer.jacobian_add, DifferentialLayer.jacobian_add]
  rfl

omit l
variable [Algebra ℚ A] [TopologicalSpace A]
variable (c)

/-- Gap from the linear model on pushing the relabel velocity. -/
def defect (v : DifferentialLayer.Vec A) : DifferentialLayer.Vec A :=
  (c.push (c.h v) ∘ v) - (c.avg ∘ v)

/-- Gap from the linear model on lifting parent velocities. -/
def error (Y x v : DifferentialLayer.Vec A) : DifferentialLayer.Vec A :=
  (c.displ (c.deform (parent c Y x)) v).2 - stride c (floorJac c Y) v

/-- Update blending slow and fast parts. From input (x,v), compute
the errors e and b from the linear model; b is slow. Return (x',v')
solving

* avg v' = -b
* avg x' + stride M v' = u - e

where u is the child velocity oscillation and M the barycenter Jacobian
(with inverse G). Thus at a fixed point, pushing v gives zero and the
lifted velocity of P matches the child velocity.

We ask also that osc x' = stride M (osc v'). Then we can read off
x' directly, and then v' using G. -/
def step (Y : DifferentialLayer.Vec A) (G : DifferentialLayer.Mat3 A) (xv : DifferentialLayer.Vec
    A × DifferentialLayer.Vec A) : DifferentialLayer.Vec A × DifferentialLayer.Vec A :=
  let u := c.osc ∘ c.velocity Y
  let e := error c Y xv.1 xv.2
  let b := defect c xv.2
  let x' := u - e + stride c (floorJac c Y) b
  (x', (c.osc ∘ stride c G x') - b)

variable {c}

lemma step_spec {Y : DifferentialLayer.Vec A} {G : DifferentialLayer.Mat3 A}
    {x v : DifferentialLayer.Vec A} (t : c.Shift v) (hi : c.Slow (c.init ∘ Y))
    (hinv : floorJac c Y * G = 1)
    (fix : step c Y G (x, v) = (x, v)) :
    c.lift (parent c Y x) v = Y ∧ c.push (c.h v) ∘ v = 0 := by
  let M := floorJac c Y
  let u := c.osc ∘ c.velocity Y
  let e := error c Y x v
  let b := defect c v
  have xe : u - e + stride c M b = x := congrArg Prod.fst fix
  have ve : (c.osc ∘ stride c G x) - b = v := by
    rw [← xe]
    exact congrArg Prod.snd fix
  have l := t.toLaws
  constructor
  · have pay : stride c M v + e = c.velocity Y - c.velocity (parent c Y x) := by
      rw [← ve, stride_sub, stride_osc l (floorJac_slow l Y), stride_inv l hinv,
        parent_vel l, ← sub_sub]
      change x - (c.avg ∘ x) - stride c M b + e = u - (c.avg ∘ x)
      rw [← xe]
      abel
    have sp := parent_slow l Y x
    dsimp [e, M, error] at pay
    rw [add_sub_cancel, ← t.displ_lift sp] at pay
    have hv : c.velocity (c.lift (parent c Y x) v) = c.velocity Y :=
      sub_left_inj.mp pay
    have hi' := (t.init_lift sp).trans (parent_init l hi x)
    exact funext fun i => l.ext_time (congrFun hi' i) (congrFun hv i)
  · have sb (i) : c.avg (b i) = b i := (t.slow_push _).sub (l.slow_avg _)
    funext i
    change c.push (c.h v) (v i) = 0
    have hi := congrArg c.avg (congrFun ve i)
    simp only [Pi.sub_apply, Function.comp_apply, map_sub, l.avg_osc, sb i] at hi
    calc
      _ = b i + c.avg (v i) := (sub_add_cancel _ _).symm
      _ = 0 := by rw [← hi, add_sub_cancel]

end Algebra

/-! ## Support through a factoring step -/

section Support
variable {A : Type} [CommRing A] [Algebra ℚ A] [TopologicalSpace A]
variable {c : DifferentialLayer.Cell A} {W K : A → Prop}

def both (W : A → Prop) (xv : DifferentialLayer.Vec A × DifferentialLayer.Vec A) : Prop :=
  DifferentialLayer.VPred W xv.1 ∧ DifferentialLayer.VPred W xv.2

lemma vec_closed {X : Type} [TopologicalSpace X] {P : X → Prop}
    (h : IsClosed {x | P x}) : IsClosed {v | VPred P v} := by
  simp only [DifferentialLayer.VPred, Set.ofPred_forall]
  exact isClosed_iInter fun i => h.preimage (continuous_apply i)

variable {Y x v : DifferentialLayer.Vec A} {G : DifferentialLayer.Mat3 A}
  {xv : DifferentialLayer.Vec A × DifferentialLayer.Vec A}

section
variable (w : c.Inv W)
include w

lemma stride_pref (hw : DifferentialLayer.VPred W v) (hg : DifferentialLayer.MPred W G) :
    DifferentialLayer.VPred W (stride c G v) :=
  w.addV (w.mulVec hg hw) (w.mulVec (fun i j => w.dt (hg i j)) (w.h hw))

lemma floorJac_pref (hy : DifferentialLayer.VPred W Y) : DifferentialLayer.MPred W (floorJac c Y) :=
  w.jacobian (w.avgV hy)

lemma parent_pref (hy : DifferentialLayer.VPred W Y) (hx : DifferentialLayer.VPred W x) :
    DifferentialLayer.VPred W (parent c Y x) :=
  w.addV (w.avgV hy) (w.h (w.avgV hx))

lemma step_pref (l : c.Laws) (hy : DifferentialLayer.VPred W Y) (hg : DifferentialLayer.MPred W G)
    (cv : c.Converges (c.h xv.2)) (h : both W xv) :
    both W (step c Y G xv) := by
  have hf := floorJac_pref w hy
  have e : DifferentialLayer.VPred W (error c Y xv.1 xv.2) :=
    w.subV (w.displ l cv (w.deform (parent_pref w hy h.1)) h.2).2 (stride_pref w h.2 hf)
  have b : DifferentialLayer.VPred W (defect c xv.2) :=
    w.subV (fun i => w.push cv (w.h h.2) (h.2 i)) (w.avgV h.2)
  have up := w.addV (w.subV (w.oscV (w.velocity hy)) e) (stride_pref w b hf)
  exact ⟨up, w.subV (w.oscV (stride_pref w up hg)) b⟩

end

variable (k : c.Ideal K)
include k

lemma stride_core (hw : DifferentialLayer.VPred K v) : DifferentialLayer.VPred K (stride c G v) :=
  k.addV (k.mulVec_left _ hw) (k.mulVec_left _ (k.h hw))

lemma step_core (hy : DifferentialLayer.VPred K (c.osc ∘ c.velocity Y)) (h : both K xv) :
    both K (step c Y G xv) := by
  have e : DifferentialLayer.VPred K (error c Y xv.1 xv.2) :=
    k.subV (k.displ_core _ h.2).2 (stride_core k h.2)
  have b : DifferentialLayer.VPred K (defect c xv.2) :=
    k.subV (fun i => k.push_core _ (h.2 i)) (k.avgV h.2)
  have up := k.addV (k.subV hy e) (stride_core k (G := floorJac c Y) b)
  exact ⟨up, k.subV (k.oscV (stride_core k up)) b⟩

end Support

/-! ## Invertibility of the slow Jacobian -/

open scoped Matrix.Norms.Elementwise

open scoped Pointwise in
/-- A convenient form of the rigid fixed point theorem. -/
lemma fixed_point [Scale] {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    [IsUltrametricDist X] [CompleteSpace X]
    {u : Gauge X} (pay : u.Pay) {p q : ℝ} (hq : q < p)
    {F : X → X} (rig : RigOn F {x | u.B x p})
    (bound : ∀ x, u.B x p → u.B (F x) q)
    {P : X → Prop} (cls : IsClosed {x | P x}) (zero : P 0)
    (inv : ∀ x, u.B x p → P x → P (F x)) :
    ∃ x, u.B x q ∧ P x ∧ F x = x := by
  let b := {x | u.B x p}
  have hb : IsBox b := pay.box p
  have hm : Set.MapsTo F b b := fun x hx => (bound x hx).mono hq.le
  have hc (x) (hx : x ∈ b) : F x - F 0 ∈ cpowN (q - p) • b :=
    ⟨_, (pay.cpow ((bound x hx).sub (bound 0 hb.zero)) (p - q)).mono (by tiny_linarith only),
      by simp [smul_smul, ← cpowN_add]⟩
  obtain ⟨x, hx, he, lim⟩ := hb.fixed rig (by simp [hq]) hm hc
  refine ⟨x, he ▸ bound x hx, cls.mem_of_tendsto (lim 0 hb.zero) (.of_forall fun n => ?_), he⟩
  induction n with
  | zero => exact zero
  | succ n ih => rw [Function.iterate_succ_apply']; exact inv _ (hm.iterate n hb.zero) ih

variable {A : Type} [Scale] [NormedCommRing A] [IsUltrametricDist A]
variable [Algebra ℚ A] [NormedAlgebra 𝓡 A]
variable {c : DifferentialLayer.Cell A} {u : Gauge A} {p g : ℝ} {W K : A → Prop}

namespace Kit

variable (k : Kit c u p g)
include k

lemma osc {x r} (hx : u.vec.B x r) : u.vec.B (c.osc ∘ x) r :=
  fun i => (hx i).sub (k.avg (hx i))

lemma prim {x r} (hx : u.vec.B x r) : u.vec.B (c.h x) r :=
  fun i => k.primitive (hx i)

lemma prod : Gauge.Product u u u := ⟨k.flat.mul (a := 0) (b := 0) (c := 0) (d := 0)⟩

lemma d_avg_fee (i) {x r} (hx : u.B x r) : u.B (c.d i (c.avg x)) (r - g) := by
  have := k.gap_cost 0 0 i (k.avg hx)
  beta_reduce at this
  rwa [k.toLaws.b_zero i (k.toLaws.slow_avg x), sub_zero] at this

lemma floor_cost {x r} (hx : u.vec.B x r) :
    u.mat3.B (floorJac c x) (r - g) :=
  fun _ i => k.d_avg_fee i (hx _)

/-- Neumann series. Like the main update, a rigid contraction. -/
lemma neumann [CompleteSpace A] (w : c.Inv1 W)
    {E : DifferentialLayer.Mat3 A} (he : u.mat3.B E (-p)) (hw : DifferentialLayer.MPred W E) :
    ∃ T : DifferentialLayer.Mat3 A, u.mat3.B T 0 ∧ DifferentialLayer.MPred W T ∧ (1 - E) * T = 1 := by
  let F (X : DifferentialLayer.Mat3 A) : DifferentialLayer.Mat3 A := 1 + E * X
  have : IsUltrametricDist (DifferentialLayer.Mat3 A) := inferInstanceAs
    (IsUltrametricDist (DifferentialLayer.Vec (DifferentialLayer.Vec A)))
  have : CompleteSpace (DifferentialLayer.Mat3 A) := inferInstanceAs
    (CompleteSpace (DifferentialLayer.Vec (DifferentialLayer.Vec A)))
  have rig : RigOn F {x | u.mat3.B x p} := by
    intro f hf _
    have m := k.toCellLaw.analytic
    apply Mark.ana.mat.mp
    exact m.toLaws.mat.add (fun _ _ => Disc.const _)
      (m.mm (fun _ _ => Disc.const _) (Mark.ana.mat.mpr hf))
  have fee (x) (hx : u.mat3.B x p) : u.mat3.B (F x) 0 := by
    have ho : u.B 1 0 := k.flat.one
    exact ho.matrix_one.add ((k.prod.mmul he hx).mono (by simp))
  have pay : u.mat3.Pay := k.flat.pay_S
  have closed : IsClosed {x | MPred W x} := vec_closed (vec_closed w.closed)
  obtain ⟨T, bound, wp, fix⟩ := fixed_point pay k.positive rig fee
    closed w.zeroM (fun _ _ hx => w.addM w.oneM (w.matMul hw hx))
  exact ⟨T, bound, wp, by rw [sub_mul, one_mul]; exact sub_eq_iff_eq_add.mpr fix.symm⟩

lemma le : p ≤ 10 * p := by tiny_linarith only [k.positive]

lemma tax_lt : tax (10 * p) < g := by tiny_linarith only [k.room, k.positive]

lemma bill : LayerSplice.Est.Bill (.flat u) c (Gauge.norm A) (10 * p) g :=
  k.toCellLaw.bill k.flat k.tax_lt

section

variable {Y : DifferentialLayer.Vec A} (s : Shot c u p W K Y)
include s

lemma osc_pos : u.vec.B (c.osc ∘ Y) p := by
  have : c.osc ∘ Y = c.h (c.osc ∘ c.velocity Y) := by
    funext i
    symm
    simp only [Function.comp_apply, Cell.h, Cell.velocity, ← k.toLaws.dt_osc _,
      k.prim_dt, sub_eq_self]
    exact (map_sub c.init (Y i) _).trans
      (sub_eq_zero.mpr ((k.init_avg (Y i)).trans (s.init i)).symm)
  rw [this]
  exact k.prim s.osc

lemma floor_bound : u.defo.B (floorPair c Y) p := by
  rw [floorPair, floorJac_eq k.toLaws, floorJac_eq k.toLaws]
  exact ⟨fun i j => k.avg (s.cost.1 i j), fun i j => k.avg (s.cost.2 i j)⟩

lemma inverse_rate {G : DifferentialLayer.Mat3 A}
    (hinv : floorJac c Y * G = 1) (hg : u.mat3.B G (p + p)) :
    u.mat3.B (G.map c.dt) (5 * p) := by
  have hz : ((1 : DifferentialLayer.Mat3 A).map c.dt) = 0 := by
    ext
    rw [map_apply, one_apply]
    split
    · exact c.dt.map_one_eq_zero
    · exact map_zero _
  rw [← hinv, DifferentialLayer.der_mulMat, floorJac_dt k.toLaws] at hz
  have e := congrArg (G * ·) hz
  rw [mul_add, mul_zero, ← mul_assoc G (floorJac c Y), mul_eq_one_comm.mp hinv, one_mul] at e
  rw [eq_neg_of_add_eq_zero_right e]
  exact (k.prod.mmul hg (k.prod.mmul (k.floor_bound s).2 hg)).neg.mono (by tiny_linarith only)

/-- Invert the slow Jacobian. This is where volume preservation is used. -/
lemma inverse [CompleteSpace A] :
    ∃ G : DifferentialLayer.Mat3 A, floorJac c Y * G = 1 ∧ DifferentialLayer.MPred W G ∧
      u.mat3.B G (p + p) ∧ u.mat3.B (G.map c.dt) (5 * p) := by
  let C := (DifferentialLayer.jacobian c.d Y).adjugate.map c.avg
  let E := 1 - floorJac c Y * C
  have adj := k.prod.adjugate s.cost.1
  have e : u.mat3.B E (-p) := by
    intro i j
    unfold E C
    rw [floorJac_piola k.toLaws s.vol]
    apply u.sum_bound
    intro d _
    exact (k.d_avg_fee d (k.prod.mul (k.osc_pos s i) (adj d j))).mono
      (by tiny_linarith only [k.nn, k.bill.wide])
  have wc : DifferentialLayer.MPred W C := s.full.avgM (s.full.adjugate (s.full.jacobian s.pref))
  have we : DifferentialLayer.MPred W E :=
    s.full.subM s.full.oneM (s.full.matMul (floorJac_pref s.full.toInv s.pref) wc)
  obtain ⟨T, ft, wt, inv⟩ := k.neumann s.full e we
  unfold E at inv
  rw [sub_sub_cancel, mul_assoc] at inv
  have fee : u.mat3.B C (p + p) := fun i j => k.avg (adj i j)
  have hg : u.mat3.B (C * T) (p + p) := (k.prod.mmul fee ft).mono (by rw [add_zero])
  exact ⟨C * T, inv, s.full.matMul wc wt, hg, k.inverse_rate s inv hg⟩

end

/-! ## Bounds for the update -/

lemma model (Y v) :
    (c.fDispl (floorPair c Y) v).2 = stride c (floorJac c Y) v := by
  have h : c.parent (floorPair c Y) = floorPair c Y :=
    Prod.ext (ext (floorJac_slow k.toLaws _)) (ext (floorJac_slow k.toLaws _))
  rw [Cell.fDispl, Cell.fSlip, h, stride, floorJac_dt k.toLaws]
  rfl

variable {Y v x : DifferentialLayer.Vec A}

lemma stride_fee {M : DifferentialLayer.Mat3 A} {r s}
    (hm : u.mat3.B M r) (hd : u.mat3.B (M.map c.dt) r)
    (hv : u.vec.B v s) :
    u.vec.B (stride c M v) (r + s) :=
  (k.prod.mulVec hm hv).add (k.prod.mulVec hd (k.prim hv))

/-- Velocity corrections cost almost nothing at deformation level:
the spatial derivatives they enter through are slow. -/
lemma diff (hx : u.vec.B x (10 * p)) :
    u.defo.B (c.deform (parent c Y x) - floorPair c Y) (-tax (10 * p)) := by
  rw [parent_deform k.toLaws, add_sub_cancel_left]
  exact u.defo.mono ⟨k.floor_cost (k.prim hx), k.floor_cost hx⟩
    (by tiny_linarith only [k.room])

lemma parent_fee (s : Shot c u p W K Y) (hx : u.vec.B x (10 * p)) :
    u.defo.B (c.deform (parent c Y x)) p :=
  ((k.diff hx).mono (by unfold tax; tiny_linarith only [k.positive])).of_sub (k.floor_bound s)

section

variable [CompleteSpace A]

lemma shift (hv : u.vec.B v (10 * p)) : c.Shift v :=
  k.toGood.transfer k.bill.wide (fun i => k.flat.bound (hv i))

lemma est [CellTheory] : CellEst (.flat u) c (10 * p) g :=
  CellTheory.est k.flat k.toCellLaw k.tax_lt

/-- The push-vs-average defect is small on the big ball. -/
lemma defect_fee (hv : u.vec.B v (10 * p)) : u.vec.B (defect c v) 0 := by
  intro i
  exact (k.bill.push_gap (i := 0) (j := 0) hv (hv i)).mono
    (by tiny_linarith only [k.bill.wide, k.positive])

variable [CellTheory]

/-- The update error is also small there: we compare first to the
displacement for the averaged Jacobian, then its frozen version. -/
lemma error_fee (s : Shot c u p W K Y) (hx : u.vec.B x (10 * p)) (hv : u.vec.B v (10 * p)) :
    u.vec.B (error c Y x v) 0 := by
  rw [error, ← k.model]
  have fee := (k.floor_bound s).mono k.le
  have diff := k.est.displ_lip ((k.parent_fee s hx).mono k.le) hv fee hv (k.diff hx)
    u.vec.refl
  have freeze := (k.bill.displ_gap fee hv).mono (sub_nonpos.mpr k.bill.wide.le)
  rw [neg_add_cancel] at diff
  exact (diff.trans freeze).2

lemma step_fee (s : Shot c u p W K Y) {G : DifferentialLayer.Mat3 A}
    (hg : u.mat3.B G (p + p)) (hd : u.mat3.B (G.map c.dt) (5 * p))
    (xv) (h : (u.vec.prod u.vec).B xv (10 * p)) :
    (u.vec.prod u.vec).B (step c Y G xv) (5 * p + p) := by
  -- First output costs p.
  have d := k.defect_fee h.2
  have e := k.error_fee s h.1 h.2
  have bm := k.floor_bound s
  rw [floorPair, ← floorJac_dt k.toLaws] at bm
  have db := k.stride_fee bm.1 bm.2 d
  rw [add_zero] at db
  have up := (s.osc.sub (e.mono k.positive.le)).add db
  -- Second output also pays for G (including rate).
  have Gfee : p + p ≤ 5 * p := by tiny_linarith only [k.positive]
  have le : p ≤ 5 * p + p := by tiny_linarith only [k.positive]
  exact ⟨up.mono le,
    (k.osc (k.stride_fee (hg.mono Gfee) hd up)).sub (d.mono (k.positive.le.trans le))⟩

end

/-! ## Rigidity and fixed point -/

variable [CompleteSpace A] [CellTheory]

lemma rig (Y G) :
    RigOn (step c Y G) {x | (u.vec.prod u.vec).B x (10 * p)} := by
  intro f hf hb
  let m := Mark.analytic A
  have law : m.CellOK c := k.toCellLaw.analytic
  have mk := law.toLaws
  have st (M) {v} (hv : m.vec.ok v) : m.vec.ok (fun z => stride c M (v z)) :=
    mk.vec.add (law.mv (fun _ _ => Disc.const _) hv)
      (law.mv (fun _ _ => Disc.const _) (law.relabel hv))
  obtain ⟨hx, hv⟩ := Mark.ana.disp.mpr hf
  have vb (z : 𝓡) (hz : ‖z‖ < 1) : u.vec.B (f z).2 (10 * p) := (hb z hz).2
  have b : m.vec.ok (fun z => defect c (f z).2) :=
    mk.vec.sub (fun i => k.est.push_mark law hv (hv i) vb) (fun i => law.avg (hv i))
  have pf : m.defo.ok (fun z => c.deform (parent c Y (f z).1)) := by
    simp_rw [parent_deform k.toLaws]
    exact mk.defo.add ⟨fun _ _ => Disc.const _, fun _ _ => Disc.const _⟩
      ⟨law.jacobian (fun i => law.avg (law.relabel hx i)),
        law.jacobian (fun i => law.avg (hx i))⟩
  have e : m.vec.ok (fun z => error c Y (f z).1 (f z).2) :=
    mk.vec.sub (k.est.displ_mark law pf hv vb).2 (st _ hv)
  have n : m.vec.ok (fun _ => c.osc ∘ c.velocity Y) := fun _ => Disc.const _
  have up := mk.vec.add (mk.vec.sub n e) (st (floorJac c Y) b)
  exact Mark.ana.disp.mp ⟨up, mk.vec.sub (fun i => law.osc (st G up i)) b⟩

/-- Recover an admissible parent of the shot. -/
theorem recover (s : Shot c u p W K Y) : ∃ P v, Recovery c u p W K Y P v := by
  obtain ⟨G, inv, wp, fee, d⟩ := k.inverse s
  have cl : IsClosed {x | both W x ∧ both K x} := by
    have w := vec_closed s.full.closed
    have a := vec_closed s.ideal.closed
    exact (w.prod w).inter (a.prod a)
  have pay : (u.vec.prod u.vec).Pay := k.flat.pay_disp
  have lt : 5 * p + p < 10 * p := by tiny_linarith only [k.positive]
  obtain ⟨⟨x, v⟩, bill, wp', fix⟩ := fixed_point pay lt (k.rig _ _) (k.step_fee s fee d) cl
    ⟨⟨s.full.zeroV, s.full.zeroV⟩, s.ideal.zeroV, s.ideal.zeroV⟩
    (fun _ hx hp =>
      ⟨step_pref s.full.toInv k.toLaws s.pref wp (k.shift hx.2).converges hp.1,
        step_core s.ideal s.core hp.2⟩)
  have bill' := bill.mono lt.le
  obtain ⟨lift, push⟩ := step_spec (k.shift bill'.2) s.init inv fix
  exact ⟨_, v, parent_pref s.full.toInv s.pref wp'.1.1, parent_slow k.toLaws _ _,
    k.parent_fee s bill'.1, bill'.2, wp'.1.2, wp'.2.2, lift, push⟩

end Kit

end PressureFeedback.NonlinearStack.Peel

end

end OAI.MathematicalPhysics.NavierStokes
