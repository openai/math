module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.AdditionalToolsForEstimates
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RankOneShear.Flow
public import OAI.Analysis.AsymptoticField.Flow.FlowDerivativeBounds

import OAI.Analysis.AsymptoticField.MatrixJet
import OAI.Analysis.AsymptoticField.Flow.Quantitative
import OAI.Analysis.AsymptoticField.Proper
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RankOneShear.Damping

/-!
# Real slit: flow labels and reference motion
-/

open OAI.Analysis.AsymptoticField.Flow OAI.Analysis.AsymptoticField.Tropical
open OAI.Analysis.PotentialTheory.BiotSavart OAI.LinearAlgebra.CrossProduct
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.RankOneShear

open Analysis.AsymptoticField Set Function
open scoped FastCol Matrix Matrix.Norms.Elementwise FastMatrix

variable [Scale]

open MovingDomain

/-! ## Frames and base equations in labels -/

section

open scoped MatRules VectorCost

section Time

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {f : Sheet3 X}

variable [ModelVectorSpace X X₀]

lemma slit_mvt {f : 𝓡 → X} (hf : RegularOn f slit) {A}
    (h : ∀ s ∈ slit, ‖dirDerivWithin univ 1 f s‖ ≤ A) {s} (hs : s ∈ slit) :
    ‖f s - f 0‖ ≤ A := by
  have hp := ordConnected_slit.uIcc_subset zero_mem_slit hs
  refine ((hf.ni.mono hp).norm_sub_le' ?_ (fun t ht => h t (hp ht))).trans ?_
  · intro t ht
    rw [dirDerivWithin_one, derivWithin_univ]
    exact (hf.regAt (isOpen_slit.mem_nhds (hp ht))).diff.hasDerivAt.hasDerivWithinAt
  · rw [sub_zero]
    exact mul_le_of_le_one_left ((norm_nonneg _).trans (h s hs)) (norm_le_of_slit hs)

lemma small_of_dt (hf : Smooth slit f) {A} (hz : ∀ x, ‖f 0 x‖ ≤ A)
    (h : Small slit (dt f) A) :
    Small slit f A := by
  have : IsUltrametricDist X := ModelVectorSpace.ultraDist
  intro s hs x
  rw [← sub_add_cancel (f s x) (f 0 x)]
  refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_ (hz x))
  exact slit_mvt (hf.timeReg x) (fun t ht => by simpa only [dt_dirDerivWithin] using h ht x) hs

end Time

/-- Basic unknowns in labels: position, velocity and relative vorticity. -/
structure Pose where
  Y : Field3
  U : Field3
  W : Field3

namespace Pose
variable (p : Pose)

/-- Displacement -/
def X := p.Y - (fun _ x => x)
/-- Frame (label Jacobian of position) -/
def F := jac p.Y
/-- Label Jacobian of velocity -/
def G := jac p.U
/-- Adjugate frame; inverse frame in the volume-preserving case. -/
def B : Sheet3 AsymptoticMatrix3 := fun s x => cof (p.F s x) (p.F s x)
/-- Velocity gradient along the motion, in the volume-preserving case. -/
def A : Sheet3 AsymptoticMatrix3 := p.G * p.B

lemma position (s x) : p.Y s x = x + p.X s x := (add_sub_cancel ..).symm

lemma adj (s x) : p.B s x = (p.F s x).adjugate := cof_self _

end Pose

/-- Structure common to true motion and the straight reference. -/
structure Moves (w : Window) (p : Pose) : Prop where
  Y : Smooth slit p.Y
  U : Smooth slit p.U
  W : Smooth slit p.W
  start : p.Y 0 = id
  speed : EqOn (dt p.Y) (w.j • p.U) slit
  tiny : Small slit p.U w.tiny

namespace Moves
variable {w : Window} {p : Pose} (h : Moves w p)
include h

lemma X : Smooth slit p.X := h.Y.sub .space
lemma F : Smooth slit p.F := h.Y.jac
lemma G : Smooth slit p.G := h.U.jac
lemma B : Smooth slit p.B := Bi.cof.smooth h.F h.F

lemma X_start (x) : p.X 0 x = 0 := sub_eq_zero.mpr (congrFun h.start x)

lemma F_start (x) : p.F 0 x = 1 := by rw [Pose.F, jac, h.start, jacobianWithin_id]

lemma B_start (x) : p.B 0 x = 1 := by rw [p.adj, h.F_start, Matrix.adjugate_one]

lemma dF {s} (hs : s ∈ slit) (x) :
    dt p.F s x = w.j • p.G s x := by
  rw [Pose.F, ← jac_dt h.Y hs, jac, h.speed hs]
  exact jacobianWithin_scale _ (p.U s) x

lemma dX {s} (hs : s ∈ slit) (x) :
    dt p.X s x = w.j • p.U s x :=
  ((h.Y.slope hs x).sub_const x).deriv.trans (congrFun (h.speed hs) x)

open scoped CostScope

lemma displacement : Small slit p.X w.tiny := by
  refine small_of_dt h.X (fun x => ?_) ?_
  · rw [h.X_start]
    trop []
  · intro s hs x
    rw [h.dX hs]
    trop [h.tiny hs x]

end Moves

end

/-! ## Actual labels and their frames -/

section

open scoped CostScope MatRules VectorCost

variable {w : Window} {z b : Stage} {μ : 𝓡}

section Definitions
variable (w z)

/-- Evaluate Eulerian field in labels. -/
def followAt {X : Type} (f : Sheet3 X) : Sheet3 X :=
  fun s x => f (w.run s) (cflow z.u 0 (w.run s) x)

/-- The label description of a stage: compose with its motion, in
normalized slit time. We will compare `lab w z` with `lab w b`
(the nominal stage in labels), and the latter with `ref w b`
(the straight-path approximation). -/
def lab : Pose where
  Y s := cflow z.u 0 (w.run s)
  U := followAt w z z.u
  W := followAt w z z.ω

def backwards : Field3 := fun s => cflow z.u (w.run s) 0

lemma at_labels {X : Type} (f : Sheet3 X) (s x) :
    followAt w z f s x = f (w.run s) ((lab w z).Y s x) := rfl

lemma run_speed (s) : HasDerivAt w.run w.j s := by
  simpa only [mul_one] using! (hasDerivAt_id' s).const_mul w.j

end Definitions

namespace Trial

variable [NearlyInternal.ColKernelTheory] (h : Trial w z b μ)
include h

private lemma motion {i j : 𝓡 → 𝓡}
    (hi : Regular i) (hj : Regular j) (mi : MapsTo i slit w.long) (mj : MapsTo j slit w.long) :
    Smooth slit (fun s => cflow z.u (i s) (j s)) :=
  .of_regularOn isOpen_slit (h.flowing.reg.comp
    ((hi.after RegularOn.id.fst).prod ((hj.after RegularOn.id.fst).prod RegularOn.id.snd))
    (fun _ hs => ⟨mi hs.1, mj hs.1, trivial⟩))

lemma position : Smooth slit (lab w z).Y :=
  h.motion (.const 0) w.run_regular (fun _ _ => w.long_zero) w.long_mem

lemma backward : Smooth slit (backwards w z) :=
  h.motion w.run_regular (.const 0) w.long_mem (fun _ _ => w.long_zero)

lemma forward {s} (hs : s ∈ slit) (x) :
    backwards w z s ((lab w z).Y s x) = x := h.flowing.inverse w.long_zero (w.long_mem hs) x

lemma reverse {s} (hs : s ∈ slit) (x) :
    (lab w z).Y s (backwards w z s x) = x := h.flowing.inverse (w.long_mem hs) w.long_zero x

lemma speed {s} (hs : s ∈ slit) (x) :
    HasDerivAt ((lab w z).Y · x) (w.j • (lab w z).U s x) s :=
  (((h.flowing.path w.long_zero x).deriv _ (w.long_mem hs)).scomp s
    (run_speed w s).hasDerivWithinAt w.long_mem).hasDerivAt (isOpen_slit.mem_nhds hs)

section Follow
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {f : Sheet3 X}

lemma ride_long (hf : Smooth w.long f) : Smooth slit (followAt w z f) :=
  (hf.retime w.run_regular w.long_mem).pull h.position

lemma dt_ride (hf : Smooth w.short.I f) {s} (hs : s ∈ slit) (x) :
    dt (followAt w z f) s x =
      w.j • (dt f (w.run s) ((lab w z).Y s x) +
        dx ((lab w z).U s x) f (w.run s) ((lab w z).Y s x)) := by
  have d := along hf (J := univ) (run_speed w s).hasDerivWithinAt
    (h.speed hs x).hasDerivWithinAt (w.short_mem hs)
  unfold dx at d ⊢
  rw [dirDerivWithin_smul_dir, ← smul_add] at d
  exact (d.hasDerivAt Filter.univ_mem).deriv

end Follow

lemma jac_follow {u} (hu : Smooth w.short.I u) {s} (hs : s ∈ slit) (x) :
    jac (followAt w z u) s x = followAt w z (jac u) s x * (lab w z).F s x :=
  jacobianWithin_comp (hu.sliceAt (w.short_mem hs) _).diff (h.position.sliceAt hs x).diff

lemma moves : Moves w (lab w z) where
  Y := h.position
  U := h.ride_long h.velocity.smooth
  W := h.ride_long h.ω
  start := by simp [lab, w.run_zero]; exact funext fun _ => cflow_self
  speed := fun _ hs => funext fun x => (h.speed hs x).deriv
  tiny := (h.u_size.retime w.long_mem).pull _

lemma gradient {s} (hs : s ∈ slit) (x) :
    (lab w z).G s x = followAt w z (jac z.u) s x * (lab w z).F s x :=
  h.jac_follow (h.velocity.smooth.mono w.short_sub) hs x

lemma det {s} (hs : s ∈ slit) (x) : ((lab w z).F s x).det = 1 := by
  rw [← Matrix.det_one (n := Fin 3), ← h.moves.F_start x]
  have chart : CFlowChart z.u (cflow z.u 0) w.long univ :=
    RegOn.chart h.velocity.smooth.joint (h.flowing.reg.holdLeft w.long_zero) isOpen_univ
      (fun y _ => (h.flowing.path w.long_zero y).deriv)
  exact chart.det_eq w.long_ord (mem_univ x)
    (fun _ ht => congrFun (h.velocity.sol ht) _) (w.long_mem zero_mem_slit) (w.long_mem hs)

lemma FB {s} (hs : s ∈ slit) (x) : (lab w z).F s x * (lab w z).B s x = 1 := by
  rw [Pose.adj, Matrix.mul_adjugate, h.det hs, one_smul]

lemma BF {s} (hs : s ∈ slit) (x) : (lab w z).B s x * (lab w z).F s x = 1 := by
  rw [Pose.adj, Matrix.adjugate_mul, h.det hs, one_smul]

lemma ride_jac {u} (hu : Smooth w.short.I u) {s} (hs : s ∈ slit) (x) :
    followAt w z (jac u) s x = jac (followAt w z u) s x * (lab w z).B s x := by
  rw [h.jac_follow hu hs, mul_assoc, h.FB hs, mul_one]

lemma gradient_eq {s} (hs : s ∈ slit) (x) :
    (lab w z).A s x = jac z.u (w.run s) ((lab w z).Y s x) :=
  (h.ride_jac (h.velocity.smooth.mono w.short_sub) hs x).symm

lemma AF {s} (hs : s ∈ slit) (x) : (lab w z).A s x * (lab w z).F s x = (lab w z).G s x := by
  rw [h.gradient_eq hs, h.gradient hs]; rfl

lemma trace {s} (hs : s ∈ slit) (x) : ((lab w z).A s x).trace = 0 := by
  rw [h.gradient_eq hs, h.velocity.trace (w.long_mem hs)]

lemma axial_A {s} (hs : s ∈ slit) (x) :
    axial ((lab w z).A s x) = axial (jac z.H (w.run s) ((lab w z).Y s x)) + (lab w z).W s x := by
  rw [h.gradient_eq hs]
  exact h.velocity.ax (w.long_mem hs) _

lemma inverse_eq {s} (hs : s ∈ slit) (x) : ((lab w z).F s x)⁻¹ = (lab w z).B s x :=
  Matrix.inv_eq_right_inv (h.FB hs x)

lemma dB {s} (hs : s ∈ slit) (x) :
    dt (lab w z).B s x = -(w.j • ((lab w z).B s x * (lab w z).A s x)) := by
  have he : EqOn (fun s x => ((lab w z).F s x)⁻¹) (lab w z).B slit :=
    fun _ ht => funext fun y => h.inverse_eq ht y
  rw [← dt_congr isOpen_slit he hs, dt_dirDerivWithin,
    ((h.moves.F.cdt hs x).matInv (by rw [h.det hs]; exact one_ne_zero)).eqn,
    h.moves.dF hs, h.inverse_eq hs, mul_smul_comm, smul_mul_assoc, mul_assoc]
  rfl

lemma home_at {X : Type} [Zero X] {f : Sheet3 X} {R} (hr : w.tiny ≤ R)
    (hf : Home w.short.I R f) : Home slit R (followAt w z f) := by
  intro s hs x hx
  rw [at_labels, Pose.position]
  exact hf (w.short_mem hs) (by trop [h.moves.displacement hs x, hr, hx])

lemma W_home : Home slit w.R (lab w z).W :=
  h.home_at (by trop []) (h.ω_home.shrink w.short_sub)

end Trial

lemma small_at {X : Type} [NormedAddCommGroup X] {f : Sheet3 X} {R}
    (hf : Small w.short.I f R) (z) : Small slit (followAt w z f) R :=
  (hf.retime w.short_mem).pull _

end

/-! ## Spatial jet rates in labels -/

section

open scoped CostScope MatRules VectorCost

variable {w : Window} {z b : Stage} {μ : 𝓡}
variable {D : ℝ}

section
variable [NearlyInternal.ColKernelTheory]

private theorem position_jet (h : Trial w z b μ) (hd : 0 < D)
    (hv : Band w.short.I D z.u) {s} (hs : s ∈ slit) (x) :
    PositiveOrderJetBound (dirs D) ((lab w z).Y s) x (dirs D) := by
  have hi := w.short_ord.uIcc_subset w.short_zero (w.short_mem hs)
  have hu := h.velocity.smooth.mono w.short_sub
  have lin := h.flowing.lin w.long_zero (w.long_mem hs) x
  have hl : ‖w.run s - 0‖ ≤ 1 := (by rw [sub_zero]; exact w.short_bound (w.short_mem hs))
  rw [stretch, max_eq_left hl] at lin
  have hy := (h.flowing.good w.long_zero (w.long_mem hs) x).traj
  have d : dirs D = Metric.closedBall 0 D⁻¹ := um_box_eq
  rw [d, ← show cflow z.u 0 0 x = x from cflow_self]
  have hpos := inv_pos.mpr hd
  refine CFlowJetTheory.spatial (F := D⁻¹) (hu.mono hi).joint hy lin hpos.le hpos
    le_rfl (fun t ht => ?_) (by rw [one_mul]) (by trop [hd, hl])
  rw [← d]
  exact PositiveOrderJetBound.of_jacobianWithin_ball (hu.sliceAt (hi ht) _)
    ((hv.jac hd).jet hu.jac (h.ju_size.shrink w.short_sub) (hi ht) _) (one_mul _).le

end

/-- Jet control; actual gets rate L, nominal also the cheaper P.
The `position` property ensures the rate survives pullback by the flow. -/
structure Rates (w : Window) (z : Stage) (D : ℝ) : Prop where
  pos : 0 < D
  ω : Band w.short.I D z.ω
  r : Band w.short.I D (selfVel z.η)
  position : ∀ ⦃s⦄, s ∈ slit → ∀ x, PositiveOrderJetBound (dirs D) ((lab w z).Y s) x (dirs D)

namespace Rates

lemma ride {X : Type} {X₀ : ℕ → Type} [Model X X₀]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀]
    (h : Rates w z D) {f : Sheet3 X} (hf : Band w.short.I D f) :
    Band slit D (followAt w z f) :=
  (hf.retime w.short_mem).pull (fun _ hs => h.position hs)

lemma F_size (h : Rates w z D) : Small slit (lab w z).F 1 := by
  intro s hs x
  have hd := inv_pos.mpr h.pos
  exact ((h.position hs x).cjac hd um_box_eq.ge).norm.trans (div_self hd.ne').le

end Rates

variable [NearlyInternal.ColKernelTheory]

private theorem rates_of (h : Trial w z b μ) (hd : w.R ≤ D)
    (hf : Band w.short.I D z.ω) (hg : Band w.short.I D z.η) : Rates w z D :=
  have hp := w.R_pos.trans_le hd
  have ha := (h.H_band.mono w.R_pos hd).shrink w.short_sub
  ⟨hp, hf, hg.selfVel (h.η.mono w.short_sub) (h.η_home.shrink w.short_sub),
    fun _ hs => position_jet h hp ((h.velocity.shrink w.short_sub).band ha hf) hs⟩

lemma Nominal.rates (h : Nominal w b) : Rates w b w.P :=
  rates_of h.trial (by trop []) (h.ω_band.shrink w.short_sub) (h.η_band.shrink w.short_sub)

lemma Trial.rates (h : Trial w z b μ) : Rates w z w.L :=
  rates_of h (by trop []) h.damp.1 h.damp.2

end

/-! ## Straight reference (comparison pose) -/

section

open scoped CostScope MatRules VectorCost DiffRules VectorDiff

variable {w : Window} {z b : Stage} {μ : 𝓡}

/-- Static gradient for comparison. -/
def initial (b : Stage) : AsymptoticVector3 → AsymptoticMatrix3 := jac b.u 0

/-- Straight-path reference. Unlike the actual labels, this need
not preserve volume. The non-position unknowns here are static. -/
def ref (w : Window) (b : Stage) : Pose where
  Y s x := x + w.run s • b.u 0 x
  U _ := b.u 0
  W _ x := axial (initial b x)

lemma straight_G (s x) : (ref w b).G s x = initial b x := rfl
lemma straight_dW (s x) : dt (ref w b).W s x = 0 := deriv_const ..

lemma Window.run_size (w : Window) {s} (hs : s ∈ slit) : ‖w.run s‖ ≤ 1 :=
  w.short_bound (w.short_mem hs)

lemma Smooth.run : Smooth slit (fun s _ => w.run s) :=
  Smooth.time.scale w.j

namespace Nominal
variable (h : Nominal w b)
include h

lemma initial_shear (x) : ∃ M, Shear M ∧ ‖initial b x - M‖ ≤ w.shearFee :=
  h.at_point w.long_zero x

lemma initial_size (x) : ‖initial b x‖ ≤ 1 := h.ju_size w.long_zero x

lemma initial_sq (x) : ‖initial b x * initial b x‖ ≤ w.shearFee := by
  obtain ⟨M, hM, e⟩ := h.initial_shear x
  rw [← sub_zero (initial b x * _), ← hM.square]
  trop [e, h.initial_size x]

lemma initial_ax (x) : ‖initial b x *ᵥ axial (initial b x)‖ ≤ w.shearFee := by
  obtain ⟨M, hM, e⟩ := h.initial_shear x
  rw [← sub_zero (initial b x *ᵥ _), ← hM.axial_kernel]
  trop [e, h.initial_size x]

lemma initial_adj (x) : ‖(initial b x).adjugate‖ ≤ w.shearFee := by
  obtain ⟨M, hM, e⟩ := h.initial_shear x
  rw [← sub_zero (initial b x).adjugate, ← hM.adj, ← cof_self, ← cof_self]
  trop [e, h.initial_size x]

variable [NearlyInternal.ColKernelTheory]

lemma initial_trace (x) : (initial b x).trace = 0 := h.velocity.trace w.long_zero x

lemma initial_regular : Regular (initial b) := h.velocity.smooth.jac.slice w.long_zero

lemma straight_moves : Moves w (ref w b) where
  Y := Smooth.space.add (Smooth.run.smul (.static (h.velocity.smooth.slice w.long_zero)))
  U := .static (h.velocity.smooth.slice w.long_zero)
  W := Lin.ax.smooth (.static h.initial_regular)
  start := funext fun x => by simp [ref, w.run_zero]
  speed := fun s _ => funext fun x => (((run_speed w s).smul_const _).const_add x).deriv
  tiny := fun _ _ => h.u_size w.long_zero

lemma straight_F (s x) :
    (ref w b).F s x = 1 + w.run s • initial b x := by
  have hu := h.velocity.smooth.sliceAt w.long_zero x
  have hg : RegularAt (w.run s • b.u 0) x := (RegularAt.const _).smul hu
  exact (jacobianWithin_add differentiableAt_id hg.diff).trans
    (congrArg₂ (· + ·) (jacobianWithin_id x) (jacobianWithin_scale _ _ _))

lemma straight_F_size : Small slit (ref w b).F 1 := by
  intro s hs x
  rw [h.straight_F]
  trop [w.run_size hs, h.initial_size x]

lemma straight_B (s x) :
    (ref w b).B s x =
      1 - w.run s • initial b x + w.run s ^ 2 • (initial b x).adjugate := by
  simp [Pose.adj, h.straight_F, CrossMatrix.adjugate_one_add, h.initial_trace,
    Matrix.adjugate_smul, sub_eq_add_neg]

lemma straight_A (s x) :
    (ref w b).A s x - initial b x =
      w.run s ^ 2 • (initial b x * (initial b x).adjugate) -
      w.run s • (initial b x * initial b x) := by
  change initial b x * (ref w b).B s x - _ = _
  rw [h.straight_B, mul_add, mul_sub, mul_one, mul_smul_comm, mul_smul_comm]
  abel

end Nominal

end

/-! ## Curl and diffusion terms -/

section

open scoped CostScope MatRules VectorCost

variable {w : Window} {z b : Stage} {μ : 𝓡}

/-- Curl taken in position variables. -/
def Pose.turn (p : Pose) (f : Field3) : Field3 :=
  fun s x => axial (jac f s x * p.B s x)

namespace Trial
variable [NearlyInternal.ColKernelTheory] (h : Trial w z b μ)
include h

lemma ride_rot {f} (hf : Smooth w.short.I f) {s} (hs : s ∈ slit) :
    followAt w z (rot f) s = (lab w z).turn (followAt w z f) s :=
  funext fun x => congrArg axial (h.ride_jac hf hs x)

lemma dW {s} (hs : s ∈ slit) (x) :
    dt (lab w z).W s x = w.j • ((lab w z).A s x *ᵥ (lab w z).W s x -
      μ • followAt w z (rot (rot z.ω)) s x) := by
  have ht := w.long_mem hs
  change dt (followAt w z z.ω) s x = _
  rw [h.dt_ride (h.ω.mono w.short_sub) hs, h.gradient_eq hs,
    at_labels, h.ω_sol.rot_rot h.ω ht, Pi.neg_apply, smul_neg, sub_neg_eq_add]
  exact congrArg _ (sub_eq_iff_eq_add.mp (h.heat ht _))

end Trial

end

/-! ## Real slit estimates in base labels -/

section

open scoped CostScope MatRules VectorCost DiffRules VectorDiff

variable {w : Window} {z b : Stage} {μ : 𝓡}

lemma Small.diff {X : Type} [NormedAddCommGroup X] {I : Set 𝓡} {A} {f g : Sheet3 X}
    (h : Small I (f - g) A) {s} (hs : s ∈ I) (x) : ‖f s x - g s x‖ ≤ A := h hs x

/-- Real-slit error budget for the state (F,W) and its derivative, including
velocity gradient G. To initialize the price bootstrap. -/
structure Near (p q : Pose) (D : ℝ) : Prop where
  F : Small slit (p.F - q.F) D
  G : Small slit (p.G - q.G) D
  W : Small slit (p.W - q.W) D
  dW : Small slit (dt p.W - dt q.W) D

lemma Trial.heat_size (h : Trial w z b μ) : ‖μ‖ ≤ ‖w.heat‖ := by
  rcases h.either with e | ⟨e, -⟩
  · rw [e]
  · rw [e, norm_zero]; exact norm_nonneg _

/-- Pay diffusion on differences, before evaluating in labels. -/
lemma Trial.diffuse (h : Trial w z b μ)
    {f g : Field3} (hf : Smooth w.short.I f) (hg : Smooth w.short.I g)
    (bf : Band w.short.I w.L f) (bg : Band w.short.I w.P g)
    (sg : Small w.short.I g (w.P ^ 2)) (sd : Small w.short.I (f - g) w.E) :
    Small w.short.I (μ • rot (rot f)) w.E := by
  intro t ht x
  have d := sd.rot_rot (hf.sub hg) (bf.sub (bg.mono w.P_pos (by trop []))) w.L_pos ht x
  rw [rot_rot_sub hf hg ht, Pi.sub_apply] at d
  simp only [Pi.smul_apply]
  trop [h.heat_size, sg.rot_rot hg bg w.P_pos ht x, d]

variable [NearlyInternal.ColKernelTheory]

lemma Trial.Y_error (h : Trial w z b μ) :
    Small slit ((lab w z).Y - (lab w b).Y) (w.R ^ 9 * w.E) :=
  fun _ hs => h.flow_error w.long_zero (w.long_mem hs)

lemma Trial.X_error (h : Trial w z b μ) :
    Small slit ((lab w z).X - (lab w b).X) (w.R ^ 9 * w.E) := by
  rw [Pose.X, Pose.X, sub_sub_sub_cancel_right]
  exact h.Y_error

/-- In the nominal case A, the velocity gradient in a moving frame,
hardly changes: compare both times to a single shear. -/
lemma Nominal.steady (h : Nominal w b) {s} (hs : s ∈ slit) (x) :
    ‖(lab w b).A s x - initial b x‖ ≤ w.shearFee := by
  rw [h.trial.gradient_eq hs]
  have hi := w.long_ord.uIcc_subset w.long_zero (w.long_mem hs)
  obtain ⟨M, -, e⟩ := h.geometry hi ((h.trial.flowing.path w.long_zero x).mono hi)
  have e0 := e _ left_mem_uIcc
  rw [cflow_self] at e0
  rw [← sub_sub_sub_cancel_right (jac b.u _ _) _ M]
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max ..).trans
    (max_le (e _ right_mem_uIcc) ((norm_neg _).trans_le e0))

namespace Trial
variable (h : Trial w z b μ)
include h

lemma A_size : Small slit (lab w z).A 1 := by
  intro s hs x
  rw [h.gradient_eq hs]
  exact h.ju_size (w.long_mem hs) _

lemma A_error : Small slit ((lab w z).A - (lab w b).A) (w.P ^ 2 * w.E) := by
  intro s hs x
  simp only [Pi.sub_apply, h.gradient_eq hs, h.nom.trial.gradient_eq hs]
  exact (h.ju_compare (w.long_mem hs) _ _).trans (by trop [h.Y_error.diff hs x])

lemma W_size : Small slit (lab w z).W 1 :=
  small_at (h.ω_size.shrink w.short_sub) z

lemma ride_error {f g : Field3} (hg : Smooth w.short.I g)
    (bg : Band w.short.I w.P g) {D C} (sg : Small w.short.I g D)
    (sd : Small w.short.I (f - g) C) :
    Small slit (followAt w z f - followAt w b g) (max C (w.P ^ 2 * w.E * D)) := by
  intro s hs x
  have ht := w.short_mem hs
  simp only [Pi.sub_apply, at_labels]
  rw [← sub_add_sub_cancel _ (g _ ((lab w z).Y s x))]
  refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le_max (sd ht _) ?_)
  exact (sg.chord hg bg w.P_pos ht _ _).trans (by trop [h.Y_error.diff hs x, sg ht x])

lemma W_error : Small slit ((lab w z).W - (lab w b).W) (w.P ^ 2 * w.E) :=
  (h.ride_error (h.nom.ω.mono w.short_sub) (h.nom.ω_band.shrink w.short_sub)
    (h.nom.trial.ω_size.shrink w.short_sub) (h.ω_error.shrink w.short_sub)).mono (by trop [])

lemma F_size : Small slit (lab w z).F 1 := h.rates.F_size

lemma B_size : Small slit (lab w z).B 1 :=
  (Bi.cof.small h.F_size h.F_size).mono (by trop [])

/-- Compare frames by integrating relative to the true frame.
Second pose is specified by the error in a linear equation. -/
private theorem frames {q : Pose} (k : Moves w q) {D}
    (e : ∀ s ∈ slit, ∀ x, ‖(lab w z).A s x * q.F s x - q.G s x‖ ≤ D) :
    Small slit ((lab w z).F - q.F) D ∧ Small slit ((lab w z).G - q.G) D := by
  -- Estimate F by variation of constants: differentiate B * q.F.
  have frame : Small slit ((lab w z).F - q.F) D := by
    intro s hs x
    have m := slit_mvt ((Bi.mat.smooth h.moves.B k.F).timeReg x) (A := D)
    simp only [h.moves.B_start, k.F_start, mul_one] at m
    have est : ‖(lab w z).B s x * q.F s x - 1‖ ≤ D := by
      refine m (fun t ht => ?_) hs
      rw [((h.moves.B.cdt ht x).matMul (k.F.cdt ht x)).eqn, h.dB ht, k.dF ht,
        neg_mul, smul_mul_assoc, mul_smul_comm, add_comm, ← sub_eq_add_neg, norm_sub_rev,
        ← smul_sub, mul_assoc, ← mul_sub]
      trop [e t ht x, h.B_size ht x]
    simp only [Pi.sub_apply]
    rw [norm_sub_rev, ← one_mul (q.F s x), ← h.FB hs x, mul_assoc,
      ← mul_sub_one]
    trop [est, h.F_size hs x]
  refine ⟨frame, ?_⟩
  intro s hs x
  simp only [Pi.sub_apply]
  rw [← h.AF hs, ← sub_add_sub_cancel _ ((lab w z).A s x * q.F s x), ← mul_sub]
  trop [e s hs x, frame.diff hs x, h.A_size hs x]

/-- Real-slit closeness to the nominal: compare frames; pay
diffusion using the two rates (L and P). -/
lemma near : Near (lab w z) (lab w b) (w.P ^ 2 * w.E) := by
  have k := h.nom.trial
  obtain ⟨f, g⟩ := h.frames k.moves (D := w.P ^ 2 * w.E) fun s hs x => by
    rw [← k.AF hs, ← sub_mul]
    trop [h.A_error.diff hs x, k.F_size hs x]
  refine ⟨f, g, h.W_error, ?_⟩
  intro s hs x
  have heat := h.diffuse (h.ω.mono w.short_sub) (k.ω.mono w.short_sub)
    h.rates.ω h.nom.rates.ω
    ((k.ω_size.shrink w.short_sub).mono (by trop [])) (h.ω_error.shrink w.short_sub)
    (w.short_mem hs) ((lab w z).Y s x)
  simp only [Pi.sub_apply]
  rw [h.dW hs, k.dW hs, zero_smul, at_labels]
  simp only [Pi.smul_apply] at heat
  rw [← smul_sub, sub_zero, sub_right_comm]
  trop [heat, h.A_error.diff hs x, h.W_error.diff hs x, h.A_size hs x, h.W_size hs x]

end Trial

/-- Real-slit closeness to the straight comparison: here both
frame equation error and stretching term are small thanks to shear geometry. -/
lemma Nominal.near_straight (h : Nominal w b) : Near (lab w b) (ref w b) w.shearFee := by
  have k := h.trial
  obtain ⟨f, g⟩ := k.frames h.straight_moves (D := w.shearFee) fun s hs x => by
    rw [← sub_add_sub_cancel _ (initial b x * (ref w b).F s x), ← sub_mul]
    refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_ ?_)
    · trop [h.steady hs x, h.straight_F_size hs x]
    · rw [straight_G, h.straight_F, mul_add, mul_one, add_sub_cancel_left, mul_smul_comm]
      trop [h.initial_sq x, w.run_size hs]
  have v {s} (hs : s ∈ slit) (x) : ‖(lab w b).W s x - axial (initial b x)‖ ≤ w.shearFee := by
    rw [← sub_eq_iff_eq_add'.mpr (k.axial_A hs x), sub_right_comm]
    trop [h.steady hs x, k.jH_size (w.long_mem hs) ((lab w b).Y s x)]
  refine ⟨f, g, (fun _ hs => v hs), ?_⟩
  intro s hs x
  simp only [Pi.sub_apply]
  rw [straight_dW, sub_zero, k.dW hs, zero_smul, sub_zero]
  have d :
      ‖(lab w b).A s x *ᵥ (lab w b).W s x - initial b x *ᵥ axial (initial b x)‖ ≤ w.shearFee := by
    trop [v hs x, h.steady hs x, h.initial_size x]
  trop [d, h.initial_ax x]

end

/-! ## Invertibility of straight motion -/

section

open scoped CostScope MatRules VectorCost DiffRules VectorDiff

variable {w : Window} {z b : Stage} {μ : 𝓡}
variable [NearlyInternal.ColKernelTheory]

lemma Trial.backward_jac (h : Trial w z b μ) {s} (hs : s ∈ slit) (x) :
    jac (backwards w z) s x = (lab w z).B s (backwards w z s x) := by
  have e := jacobianWithin_comp (h.position.sliceAt hs _).diff (h.backward.sliceAt hs x).diff
  rw [show _ ∘ _ = id from funext (h.reverse hs), jacobianWithin_id] at e
  change 1 = (lab w z).F s _ * jac (backwards w z) s x at e
  symm
  rw [← mul_one ((lab w z).B s _), e, ← mul_assoc, h.BF hs, one_mul]

lemma Trial.backward_lip (h : Trial w z b μ) {s} (hs : s ∈ slit) (x y) :
    ‖backwards w z s x - backwards w z s y‖ ≤ ‖x - y‖ := by
  refine (chord_jac (h.backward.slice hs) ?_).trans_eq (mul_one _)
  intro _ _
  rw [← jac, h.backward_jac hs]
  exact h.B_size hs _

namespace Nominal

variable (h : Nominal w b)
include h

/-- Straight motion is bijective by comparison to the nominal
flow: the latter has a 1-Lipschitz inverse; the Lipschitz norm of the
difference is small, so straight motion too is anti-Lipschitz. Use
the global inversion criterion. -/
lemma straight_bij {s} (hs : s ∈ slit) : Bijective ((ref w b).Y s) := by
  refine (invertible_of_coercive (h.straight_moves.Y.slice hs) zero_le_one (fun x y => ?_)).1
  have t := h.trial
  have e : ‖((lab w b).Y s x - (lab w b).Y s y) - ((ref w b).Y s x - (ref w b).Y s y)‖ ≤
      ‖x - y‖ * w.shearFee := by
    rw [sub_sub_sub_comm]
    refine chord_jac ((t.position.sub h.straight_moves.Y).slice hs) (fun _ _ => ?_)
    rw [← jac, jac_sub t.position h.straight_moves.Y hs]
    exact h.near_straight.F hs _
  have i := t.backward_lip hs ((lab w b).Y s x) ((lab w b).Y s y)
  rw [t.forward hs, t.forward hs] at i
  trop [e, i]

lemma straight_det {s} (hs : s ∈ slit) (x) :
    ‖1 - ((ref w b).F s x).det‖ ≤ w.shearFee := by
  rw [← h.trial.det hs x]
  trop [h.near_straight.F.diff hs x, h.trial.F_size hs x]

lemma straight_nonsing {s} (hs : s ∈ slit) (x) :
    ((ref w b).F s x).det ≠ 0 := by
  rw [← norm_pos_iff]
  trop [h.straight_det hs x]

lemma straight_inverse : Smooth slit (fun s => invFun ((ref w b).Y s)) :=
  .of_regularOn isOpen_slit
    (h.straight_moves.Y.joint.invFun_fiber openRep_slit (fun _ hs => h.straight_bij hs)
      (fun _ hs x => bijective_fderiv_of_det (h.straight_nonsing hs x)))

end Nominal

end

end PressureFeedback.RankOneShear

end

end OAI.MathematicalPhysics.NavierStokes
