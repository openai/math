module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketWindow
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Cusp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Entries -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PathEst -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PoseAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Root -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.VelocityAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.PolarCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSymbolPull -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Root columns in the fixed branch and spatial cancellation

This is one identity towards the EResolver.3 cancellation (here used
at early comparison, not at the slot). We want to compare a cusp
input tied to a moving chart with the physical data in the nominal
chart. Work at the principal ray for this.

Variation here differentiates an **exact** static identification. At
a fixed time let `D` be the spatial map from moving to nominal. Start
at the focus of the moving chart with fixed (negative unit longitudinal)
frequency. Evaluate the leading branch projection in the *nominal*
chart at corresponding position and frequency (cotangent map).
Since pullback by the chart matches null covectors this gives:

    In y rows:   B * A * C = scalar • rotation
    In c rows:   B * A * C = 0
      B = leading branch readout (`topB`)
      A = mount (tensor component conversion)
      C = panel (Eulerian root columns)

See `PanelCalc.Nominal.read`. This uses exact agreement of the Eulerian
screen axes *apart* from the relative angle, which gives twice that
angle on physical components. And a scalar from the half-density
normalization: inverse square root of the Jacobian determinant of `D`.

At a match (when the moving frame agrees with the nominal frame)
we differentiate in the moving-frame and metric data:

* The Eulerian root-column variation accounts for both changes to
  slots and metric value (see `dPanel`).
* The left-side evaluation point varies by the infinitesimal
  cotangent action; the right-side scalar by minus half the trace of
  the infinitesimal Jacobian.
* Since we evaluate the branch projection in nominal coordinates,
  its variation splits cleanly in metric variation and evaluation
  variation.

See `variation_panel`. We don't need equations of motion or alignment
conditions. We only handle the constraint and physical blocks, not
the gauge block.

In particular, in applications it matters that a
potentially large phase action is applied to the full data (EResolver.3):
one cannot just commute the operators ignoring the cost of doing so.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

noncomputable section

open Source Packet ER
open scoped Matrix.Norms.Elementwise
open scoped Accelerate FastAdditive

public section

variable [Epoch]

@[expose] section

/-- Root columns of the cusp, in Eulerian components. -/
def panel (g : Ten ℝ) (s : Slots cfg) : Matrix IdS (Fin 2) ℝ :=
  Matrix.of fun i j => Source.column g s (Source.root cfg) j i

/-- Their variation; h varies the metric at the fixed Eulerian event. -/
def dPanel (t : ℝ) (g : TenF) (s : Slots cfg) (h : Ten ℝ) (ds : Slots cfg) :
    Matrix IdS (Fin 2) ℝ :=
  let c := s.1.1.event t
  let dc := X.cons 0 (s.1.1.dt ds.1.1 Cyl.focus)
  fderiv ℝ (Function.uncurry panel) (g c, s) (h + fderiv ℝ g c dc, ds)

/-- Matrix of component pullback into the nominal chart. -/
def mount [Cur] (x : X 4) : Matrix IdS IdS ℝ :=
  columns fun u => pullTen Ep.chart (fun _ => u) x

end

theorem smooth_panel {g : Ten ℝ} {s : Slots cfg}
    (hg : Temporal (unpack g)) (hs : s.Valid) :
    CAt ⊤ (Function.uncurry panel) (g, s) := /-impl-/ by
  have hc := smooth_column hg hs
  change CAt ⊤ (fun p i j => Source.column p.1 p.2 (Source.root cfg) j i) (g, s)
  exact contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
    contDiffAt_pi.mp (contDiffAt_pi.mp (contDiffAt_pi.mp hc _) j) i

variable [Cur]

theorem mount_mulVec (x : X 4) (g : TenF) :
    (mount x).mulVec (g (Ep.chart x)) = pullTen Ep.chart g x := /-impl-/ by
  rw [pullTen_eq]
  unfold mount
  simp only [pullTen_eq]
  exact Glass.columns_mulVec (pullSym _).isLinear _

end

-- begin internal

namespace PanelCalc
open scoped Entries

open Filter Topology Cyl
open scoped Matrix

/-! ## Covariance and rotations -/

lemma mv_eq (g : Ten ℝ) (x : X 4) :
    Raw.mv g x = Mat.mv (unpack g) x := rfl

lemma coCancel {n : ℕ} {A : Mat n} (ha : A.det ≠ 0) (x : X n) :
    A.inv.tp.mv (A.tp.mv x) = x := by
  rw [← Mat.mm_mv, ← Mat.tp_mm, Mat.mm_inv ha, Mat.tp_one, Mat.one_mv]

variable {A : Mat 4}

def rot (δ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos (2*δ), -Real.sin (2*δ); Real.sin (2*δ), Real.cos (2*δ)]

def turn (e : Basis2 ℝ) (δ : ℝ) : Basis2 ℝ :=
  ![Real.cos δ • e 0 - Real.sin δ • e 1, Real.sin δ • e 0 + Real.cos δ • e 1]

lemma axes (g : Mat 4) (p : X 3) (θ w : ℝ) :
    Glass.rotated g p θ = turn (Glass.rotated g p w) (w-θ) := by
  simp only [turn, Real.cos_sub, Real.sin_sub]
  entries (defs := [Glass.rotated]) [Real.sin_sq_add_cos_sq w]

lemma read_turn (e : Basis2 ℝ) (δ : ℝ) (h : Ten ℝ) :
    Raw.readTT (turn e δ) h = rot δ *ᵥ Raw.readTT e h := by
  simp only [rot, Real.cos_two_mul', Real.sin_two_mul]
  have half_real : (half : ℝ) = 1/2 := by norm_num [half]
  entries (defs := [Raw.readTT, turn, Raw.bil, unpack, Matrix.mulVec]) (rw := [half_real])

lemma read (ha : A.det ≠ 0) (h : Ten ℝ) (e : Basis2 ℝ) :
    Raw.readTT (fun i => A.inv.mv (e i)) (pullSym A h) = Raw.readTT e h := by
  simp only [Raw.readTT, Glass.bil_eq, unpack_pullSym, Mat.pull_bil, Mat.mv_inv_mv ha]

/-! ## Static comparison

At the test frequency the spacetime characteristic covector is the
pullback of that in the moving frame. Track `det jac` of the spatial
map between the charts for the flux normalization.
-/

variable [Epoch]

open PS

structure Compare (G : Glass) (z : Z4) (s : Slots cfg) (g : Ten ℝ) : Prop where
  pos : 0 < (G.j z.1).det
  time : G.j z.1 0 = dtCov
  metric : G.g z.1 = pullSym (G.j z.1) g
  freq : X.tail ((G.j z.1).tp.mv (s.1.cov g)) = z.2
  valid : s.Valid
  temp : Temporal (unpack g)

namespace Compare

variable {G : Glass} {z : Z4} {s : Slots cfg} {g : Ten ℝ} (h : Compare G z s g)
include h

lemma ne : (G.j z.1).det ≠ 0 := h.pos.ne'

lemma tensor' : tensor G.g z.1 = Mat.pull (unpack g) (G.j z.1) := by
  rw [tensor, h.metric, unpack_pullSym]

lemma metric_ok : Temporal (tensor G.g z.1) := by
  rw [h.tensor']
  exact h.temp.pull_time h.ne h.time

lemma time_inv (v : X 4) : (G.j z.1).inv.mv v 0 = v 0 := by
  change _ ⬝ᵥ _ = _
  rw [(Mat.inv_time_row h.ne).mpr h.time, dtCov_dot]

lemma cov : G.cov z = (G.j z.1).tp.mv (s.1.cov g) := by
  rw [Glass.cov, ← h.freq]
  apply Ray.cov_tail h.metric_ok
  · rw [h.tensor', Mat.inv_pull_bil _ h.ne, neg_zero, ← invTen_unpack, ← Glass.bil_eq]
    exact Frame.cov_null h.valid h.temp
  · rw [h.tensor', Mat.inv_pull_mv _ h.ne, h.time_inv, ← invTen_unpack]
    exact (Frame.speed_pos h.valid h.temp).le

lemma speed : G.speed z = Raw.mv (invTen g) (s.1.cov g) 0 := by
  rw [Glass.speed, h.cov, Glass.inv, mv_eq, invTen_unpack, h.metric, unpack_pullSym,
    Mat.inv_pull_mv _ h.ne, h.time_inv, ← invTen_unpack, mv_eq]

lemma eu : G.eu z = s.1.1.ray.2 := by
  rw [Glass.eu, h.cov, coCancel h.ne]
  rfl

lemma good (hp : 0 < Glass.n z) : G.Good z := by
  refine ⟨h.metric_ok, h.ne, h.time, hp, ?_⟩
  rw [h.eu]
  exact Pose.Valid.ray_neg h.valid

lemma flux {d : ℝ}
    (hd : 0 < d) (he : (jac s.1.1.fwd focus).det = (G.j z.1).det * d) :
    G.flux z = (Real.sqrt d)⁻¹ * s.1.density g := by
  unfold Glass.flux Frame.density
  dsimp only
  rw [h.tensor', Mat.det_pull, abs_mul, abs_of_nonneg (sq_nonneg (G.j z.1).det),
    Real.sqrt_mul (abs_nonneg _), Real.sqrt_sq h.pos.le,
    he, abs_of_pos (mul_pos h.pos hd), ← mul_assoc _ _ d, h.speed]
  rw [mul_right_comm _ (G.j z.1).det, Real.sqrt_mul' _ hd.le, mul_comm _ (Real.sqrt d),
    inv_mul_cancel_left₀ (Real.sqrt_pos.mpr hd).ne']

lemma constraint (j : Fin 2) :
    (G.topB z *ᵥ pullSym (G.j z.1) (Source.column g s (Source.root cfg) j)) ∘ BIndex.c = 0 := by
  let v := Source.column g s (Source.root cfg) j
  rw [Glass.topB, Matrix.smul_mulVec, Glass.split_mulVec]
  change G.flux z • ((Glass.n z)⁻¹ •
    Raw.symC (G.inv z.1) (G.cov z) (pullSym (G.j z.1) v)) = 0
  rw [h.cov, Glass.inv, h.metric, symC_pull h.ne, symC_root h.valid h.temp,
    Mat.mv_zero, smul_zero, smul_zero]

lemma physical (j : Fin 2) {d : ℝ}
    (hd : 0 < d) (he : (jac s.1.1.fwd focus).det = (G.j z.1).det * d) :
    (G.topB z *ᵥ pullSym (G.j z.1) (Source.column g s (Source.root cfg) j)) ∘ BIndex.y =
      ((Real.sqrt d)⁻¹ • rot (s.1.2 - G.θ z.1)).col j := by
  let v := Source.column g s (Source.root cfg) j
  have hr : Raw.readTT (G.axes z) (pullSym (G.j z.1) v) =
      rot (s.1.2 - G.θ z.1) *ᵥ Raw.readTT (s.1.screen g) v := by
    unfold Glass.axes
    dsimp only
    rw [h.eu, h.tensor', Mat.pull_inv_cancel _ h.ne, axes _ _ _ s.1.2, read h.ne, read_turn]
    rfl
  have hp : s.1.density g • Raw.readTT (s.1.screen g) v = Pi.single j 1 :=
    project_root h.valid h.temp j
  rw [Glass.topB, Matrix.smul_mulVec, Glass.split_mulVec]
  change G.flux z • Raw.readTT (G.axes z) (pullSym (G.j z.1) v) = _
  rw [hr, h.flux hd he, mul_smul, ← Matrix.mulVec_smul, hp, Matrix.mulVec_single_one]
  rfl

end Compare

/-! ## The map `D` from moving to nominal coordinates -/

def D (z w : Pose cfg) : X 3 → X 3 :=
  z.back ∘ w.fwd

def point (t : ℝ) (z w : Pose cfg) : Z4 :=
  (X.cons t (D z w focus), (jac (D z w) focus).inv.tp.mv (-X.cons 1 0))

variable {z w : Pose cfg}

lemma self (hz : z.Valid) : D z z = id := funext hz.back_fwd

lemma point_self (t : ℝ) (hz : z.Valid) :
    point t z z = (X.cons t focus, -X.cons 1 0) := by simp [point, self hz]

lemma jac_D (hz : z.Valid) (hw : w.Valid) :
    jac w.fwd focus = (jac z.fwd (D z w focus)).mm (jac (D z w) focus) := by
  unfold D
  rw [jac_comp ((hz.back_reg _).diff le_top) ((hw.fwd_reg _).diff le_top),
    hz.back_jac, Function.comp_apply, ← Mat.mm_assoc, Mat.mm_inv (hz.fwd_det _).ne',
    Mat.one_mm]

lemma det_D (hz : z.Valid) (hw : w.Valid) : 0 < (jac (D z w) focus).det := by
  unfold D
  rw [jac_comp ((hz.back_reg _).diff le_top) ((hw.fwd_reg _).diff le_top), Mat.det_mm]
  exact mul_pos (hz.back_det _) (hw.fwd_det _)

omit [Epoch] in
lemma dot_tail (y : X 4) (w : X 3) : y.tail ⬝ᵥ w = y ⬝ᵥ X.cons 0 w := by
  entries

lemma spatial {f : ℝ → Pose cfg} {x : X 4}
    (hf : CAt 1 f (x 0)) (hv : (f (x 0)).Valid) (η : X 4) :
    X.tail ((jac (Source.chart f) x).tp.mv η) =
      (jac (f (x 0)).fwd (X.tail x)).tp.mv (X.tail η) := by
  apply dotProduct_eq
  intro y
  rw [dot_tail, dotProduct_comm, Mat.dot_tp_mv, chart_mv hf hv, X.cons_zero, X.tail_cons,
    zero_smul, zero_add, ← dot_tail, ← Mat.dot_tp_mv, dotProduct_comm]

section
variable [Cur]

structure Nominal (t : ℝ) : Prop where
  reg : CAt 1 (fun τ => (uframe τ).1) t
  valid : (uframe t).1.Valid

namespace Nominal

variable {t : ℝ} (h : Nominal t)
include h

lemma chart_pt : Ep.chart (point t (uframe t).1 w).1 = w.event t := by
  change X.cons t ((uframe t).1.fwd ((uframe t).1.back (w.fwd focus))) = _
  rw [h.valid.fwd_back]
  rfl

lemma det_eq (hw : w.Valid) :
    (jac w.fwd focus).det =
      (jac Ep.chart (point t (uframe t).1 w).1).det * (jac (D (uframe t).1 w) focus).det := by
  rw [jac_D h.valid hw, Mat.det_mm]
  congr 1
  exact (chart_det_eq (x := (point t (uframe t).1 w).1) h.reg h.valid).symm

variable {s : Slots cfg} {g : TenF}

lemma compare (r : Frozen) (hs : s.Valid) (hg : Temporal (tensor g (s.1.1.event t))) :
    Compare (viewGlass g r) (point t (uframe t).1 s.1.1) s (g (s.1.1.event t)) := by
  let w := s.1.1
  refine ⟨chart_det h.reg h.valid,
    jac_time_row (chart_reg h.reg h.valid).diff1 (.of_forall (chart_time _)), ?_, ?_, hs, hg⟩
  · change pullTen Ep.chart g _ = _
    rw [pullTen_eq, h.chart_pt]
    rfl
  · let k := s.1.cov (g (w.event t))
    refine (spatial h.reg h.valid k).trans ?_
    have hf : (jac w.fwd focus).tp.mv (X.tail k) = -X.cons 1 0 :=
      (Frame.cov_spatial hs hg).trans (by entries)
    let d := D (uframe t).1 w
    change (jac (uframe t).1.fwd (d focus)).tp.mv _ = (jac d focus).inv.tp.mv _
    rw [← hf, jac_D h.valid hs, Mat.tp_mm, Mat.mm_mv, coCancel (det_D h.valid hs).ne']

lemma read (r : Frozen) (hs : s.Valid) (hg : Temporal (tensor g (s.1.1.event t))) :
    let p := point t (uframe t).1 s.1.1
    let A := mount p.1
    let C := panel (g (s.1.1.event t)) s
    let B := (viewGlass g r).topB p
    let U := B * (A * C)
    U.submatrix BIndex.c id = 0 ∧
    U.submatrix BIndex.y id =
      (Real.sqrt (jac (D (uframe t).1 s.1.1) focus).det)⁻¹ • rot (s.1.2 - (uframe t).2) := by
  intro p A C B U
  have hc := h.compare r hs hg
  have col (j : Fin 2) : U.col j =
      B *ᵥ pullSym ((viewGlass g r).j p.1)
        (Source.column (g (s.1.1.event t)) s (Source.root cfg) j) := by
    have em := mount_mulVec p.1 (fun _ => C.col j)
    rw [pullTen_eq] at em
    change A *ᵥ C.col j = _ at em
    change B *ᵥ A *ᵥ C.col j = _
    rw [em]
    rfl
  constructor
  · ext i j
    change U.col j (BIndex.c i) = 0
    rw [col]
    exact congrFun (hc.constraint j) i
  · ext i j
    change U.col j (BIndex.y i) = _
    rw [col]
    exact congrFun (hc.physical j (det_D h.valid hs) (h.det_eq hs)) i

end Nominal

end

/-! ## Differentiation at a nominal match -/

omit [Epoch] in
lemma mixed (f : ℝ → X 3 → X 3) (Y : X 3 → X 3)
    (hc : ∀ x, CAt 2 (Function.uncurry f) (0, x))
    (hd : ∀ x, Moves (fun r => f r x) 0 1 x (Y x)) (x : X 3) :
    Moves (fun r => jac (f r) x) 0 1 (Mat.one 3) (jac Y x) := by
  let F := Function.uncurry f
  have hY : (fun y => pd (.inl ()) F (0, y)) = Y :=
    funext fun y => (pd_inl _ ((hc y).diff (by decide))).trans (hd y).velocity
  have hx : f 0 = id := funext fun y => (hd y).value
  have hm (j) : Moves (fun r => pd j (f r) x) 0 1 (pd j id x) (pd j Y x) := by
    have hr (k) : DifferentiableAt ℝ (pd k F) (0, x) :=
      ((hc x).pd k (by decide)).diff le_rfl
    have hs := Moves.of_diff (v := (1 : ℝ))
      ((hr (.inr j)).comp 0 (differentiableAt_id.prodMk (differentiableAt_const x)))
    refine (hs.change ?_ ?_).congr ?_
    · dsimp only [Function.comp_apply, id_eq]
      rw [← hx]
      exact pd_inr j ((hc x).diff (by decide))
    · refine (pd_inl () (hr (.inr j))).symm.trans ?_
      rw [pd_comm _ _ (hc x), pd_inr _ (hr _), hY]
    · filter_upwards [(continuousAt_id.prodMk (continuousAt_const (y := x))).eventually
        ((hc x).ev (by decide))] with r h
      exact (pd_inr _ (h.diff (by decide))).symm
  rw [← jac_id x]
  refine Moves.pi fun i => Moves.pi fun j => ?_
  simp only [jac_apply]
  exact (hm j).apply i

section

variable {p : ℝ → Pose cfg} {dz : Pose cfg} (hz : z.Valid) (hm : Moves p 0 1 z dz)
include hz hm

lemma fwd (x : X 3) :
    Moves (fun a => (p a).fwd x) 0 1 (z.fwd x) (z.dt dz x) := by
  have hd : DifferentiableAt ℝ (fun u => u.fwd x) z :=
    ((hz.smooth_fwd x).diff le_top).comp (f := fun u => (u, x)) z
      (differentiableAt_id.prodMk (differentiableAt_const x))
  exact hm.trans (.of_diff hd)

lemma move_D (x : X 3) :
    Moves (fun a => D z (p a) x) 0 1 x (z.field dz x) := by
  refine ((fwd hz hm x).trans (.of_diff ((hz.back_reg _).diff le_top))).change (hz.back_fwd _) ?_
  rw [← jac_mv, hz.back_jac, hz.back_fwd]
  rfl

variable (hp : CAt 2 p 0)
include hp

lemma move_jac :
    Moves (fun a => jac (D z (p a)) focus) 0 1 (Mat.one 3) (jac (z.field dz) focus) := by
  refine mixed _ _ ?_ (move_D hz hm) _
  intro x
  have hd : CAt 2 (fun y : ℝ × X 3 => (p y.1).fwd y.2) (0, x) := by
    have hc : CAt 2 (Function.uncurry Pose.fwd) (p 0, x) := by
      rw [hm.value]
      exact (hz.smooth_fwd x).lower le_top
    exact hc.comp (0, x) ((hp.comp (0, x) contDiffAt_fst).prodMk contDiffAt_snd)
  exact ((hz.back_reg _).lower le_top).comp (0, x) hd

open PathEst in
lemma move_point (t : ℝ) :
    let ξ : X 3 := -X.cons 1 0
    let Y := z.field dz
    Moves (fun a => point t z (p a)) 0 1 (X.cons t focus, ξ)
      (X.cons 0 (Y focus), -((jac Y focus).tp.mv ξ)) := by
  intro ξ Y
  refine ((Moves.const _ _ t).cons (move_D hz hm focus)).pair ?_
  refine (moves_mv (moves_tp (moves_inv (move_jac hz hm hp) (by simp)))
    (Moves.const _ _ ξ)).change ?_ ?_
  · simp
  · simp [Mat.dInv, Y]

lemma move_det :
    Moves (fun a => (Real.sqrt (jac (D z (p a)) focus).det)⁻¹) 0 1
      1 (-(jac (z.field dz) focus).tr / 2) := by
  have hd := PathEst.moves_det (move_jac hz hm hp) (by simp)
  simp only [Mat.inv_one, Mat.one_mm, Mat.det_one, one_mul] at hd
  refine ((hd.deriv (Real.hasDerivAt_sqrt (by simp))).inv (by simp)).change (by simp) ?_
  rw [Real.sqrt_one, smul_eq_mul]
  ring

end

omit [Epoch] in
lemma move_rot {f : ℝ → ℝ} {w : ℝ} (hm : Moves f 0 1 0 w) :
    Moves (fun a => rot (f a)) 0 1 1 (Glass.pol 0 w) := by
  have hd := (Moves.const _ _ (2 : ℝ)).mul hm
  simp only [mul_zero, add_zero] at hd
  have hs := hd.deriv (Real.hasDerivAt_sin _)
  have hc := hd.deriv (Real.hasDerivAt_cos _)
  simp only [Real.sin_zero, Real.cos_zero, neg_zero, smul_eq_mul, mul_zero, mul_one] at hs hc
  rw [PolarCalc.pol_form, Matrix.one_fin_two]
  refine Moves.pi fun i => Moves.pi fun j => ?_
  fin_cases i <;> fin_cases j
  · exact hc
  · exact hs.neg.change neg_zero (neg_mul ..).symm
  · exact hs
  · exact hc

omit [Epoch] in
lemma move_mul {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
    {f : ℝ → Matrix ι κ ℝ} {a da : Matrix ι κ ℝ}
    {g : ℝ → Matrix κ ν ℝ} {b db : Matrix κ ν ℝ}
    (hf : Moves f 0 1 a da) (hg : Moves g 0 1 b db) :
    Moves (fun y => f y * g y) 0 1 (a*b) (da*b + a*db) := by
  rw [add_comm]
  refine Moves.pi fun i => Moves.pi fun j => ?_
  have hcol : Moves (fun y k => g y k j) 0 1 (fun k => b k j) (fun k => db k j) :=
    Moves.pi fun k => (hg.apply k).apply j
  exact (hf.apply i).dot hcol

variable [Cur]

lemma mount_reg {x : X 4} (hc : CAt 2 Ep.chart x) :
    CAt 1 mount x := by
  apply Glass.columns_reg
  intro u
  exact RootCalc.pk (CAt.pull contDiffAt_const (jac_reg hc))

lemma view_reg {z : Z4} (hc : CAt 2 Ep.chart z.1) (hu : CAt 2 uframe (z.1 0))
    {g : TenF} (hg : CAt 1 g (Ep.chart z.1)) (r : Frozen) :
    CAt 1 (viewGlass g r).view z := by
  have hj : CAt 1 (jac Ep.chart) z.1 := jac_reg hc
  have hm : CAt 1 (pullTen Ep.chart g) z.1 :=
    RootCalc.pk (CAt.pull (RootCalc.un (hg.comp _ (hc.lower (by decide)))) hj)
  have ht : CAt 1 (fun x : X 4 => uframe (x 0)) z.1 :=
    (hu.lower (by decide : (1 : ℕ∞) ≤ 2)).comp (f := fun x : X 4 => x 0) _
      (contDiffAt_pi.mp contDiffAt_id 0)
  have ho : CAt 1 (viewGlass g r).optic z.1 := hm.prodMk (hj.prodMk ht.snd)
  exact (ho.comp z contDiffAt_fst).prodMk contDiffAt_snd

def tilt (g : TenF) (h : Ten ℝ) (a : ℝ) : TenF := fun x => g x + a • h

omit [Epoch] [Cur] in
lemma move_tilt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f h : ℝ → E} {x dx y dy : E} (hf : Moves f 0 1 x dx) (hh : Moves h 0 1 y dy) :
    Moves (fun a => f a + a • h a) 0 1 x (y + dx) := by
  rw [add_comm]
  simpa using hf.add ((Moves.id _ _).smul hh)

lemma move_B {g : TenF} {r : Frozen} {p : ℝ → Z4} {z v : Z4}
    (hc : CAt 2 Ep.chart z.1) (hu : CAt 2 uframe (z.1 0))
    (hg : CAt 1 g (Ep.chart z.1))
    (hd : (viewGlass g r).Good z) (hm : Moves p 0 1 z v) (h : Ten ℝ) :
    let G := viewGlass g r
    Moves (fun a => (viewGlass (tilt g h a) r).topB (p a)) 0 1 (G.topB z)
      (fderiv ℝ (Glass.pointFn Glass.topB) (G.view z) (((mount z.1).mulVec h, 0), 0)
        + fderiv ℝ G.topB z v) := by
  intro G
  -- On `view` the two variations are manifest: pull h; vary evaluation point.
  let f (x : X 4) : Glass.View := ((pullTen Ep.chart (fun _ => h) x, 0), 0)
  have hf : CAt 1 f z.1 :=
    ((RootCalc.pk (CAt.pull contDiffAt_const (jac_reg hc))).prodMk
      contDiffAt_const).prodMk contDiffAt_const
  have hv := (view_reg hc hu hg r).diff le_rfl
  have hview : Moves (fun a => (viewGlass (tilt g h a) r).view (p a)) 0 1 (G.view z)
      (f z.1 + fderiv ℝ G.view z v) := by
    refine (move_tilt (hm.trans (.of_diff hv))
      (hm.fst.trans (.of_diff (hf.diff le_rfl)))).congr (Eventually.of_forall fun a => ?_)
    simp [Glass.view, Glass.optic, f, viewGlass, pullTen_eq, tilt, Prod.smul_mk]
  -- Chain rule (explicit `pointFn` factorization to avoid large defeq).
  have hb := (Glass.topB_ofPoint.reg (Glass.good_view.mpr hd)).diff le_top
  have he (F : Glass) : F.topB = Glass.pointFn Glass.topB ∘ F.view :=
    funext fun _ => Glass.topB_ofPoint.raw
  have ha : (mount z.1).mulVec h = pullTen Ep.chart (fun _ => h) z.1 :=
    mount_mulVec _ (fun _ => h)
  simp only [he]
  refine (hview.trans (.of_diff hb)).change rfl ?_
  rw [map_add, ha]
  exact congrArg (_ + ·)
    ((Moves.of_diff (v := v) hv).trans (.of_diff hb)).velocity.symm

omit [Epoch] [Cur] in
lemma compare_move {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {a da b db : E} (hf : Moves f 0 1 a da) (hg : Moves g 0 1 b db)
    (he : f =ᶠ[𝓝 0] g) : a = b ∧ da = db :=
  ⟨hf.value.symm.trans (hg.congr he).value, hf.eq hg he⟩

end PanelCalc

-- end internal

public section

variable [Epoch] [Cur]

open PanelCalc Filter Topology -- internal

/-! ## Conclusion -/

/-- How the leading branch readout acts on the root columns at a nominal
match; and variation with metric, slots and evaluation point.

`U` = product at the match; `M` = Leibniz variation of the product.
`Y` = infinitesimal spatial chart change; `dB` includes the corresponding
infinitesimal cotangent action on the evaluation point.

See file header for details. -/
theorem variation_panel
    {t : ℝ} {g : TenF} {s : Slots cfg}
    (hu : CAt 2 uframe t)
    (hs : s.Valid)
    (he : s.1 = uframe t)
    (hg : Temporal (tensor g (s.1.1.event t)))
    (hc : CAt 1 g (s.1.1.event t))
    (h : Ten ℝ) (ds : Slots cfg) (r : Frozen) :
    let x := X.cons t Cyl.focus
    let ξ : X 3 := -X.cons 1 0
    let z := (x, ξ)
    let Y := s.1.1.field ds.1.1
    let dx := X.cons 0 (Y Cyl.focus)
    let J := jac Y Cyl.focus
    let G := viewGlass g r
    let A := mount x
    let dA := fderiv ℝ mount x dx
    let C := panel (g (s.1.1.event t)) s
    let dC := dPanel t g s h ds
    let B := G.topB z
    let dB := fderiv ℝ (Glass.pointFn Glass.topB) (G.view z) ((A.mulVec h, 0), 0) +
      fderiv ℝ G.topB z (dx, -(J.tp.mv ξ))
    let U := B * (A * C)
    let M := dB * (A * C) + B * (dA * C + A * dC)
    U.submatrix BIndex.c id = 0 ∧ U.submatrix BIndex.y id = 1 ∧
    M.submatrix BIndex.c id = 0 ∧
      M.submatrix BIndex.y id = Glass.pol (-J.tr/2) ds.1.2 := /-impl-/ by
  rcases s with ⟨f, voices⟩
  dsimp only at he
  subst f
  let s := (uframe t, voices)
  intro x ξ z Y dx J G A dA C dC B dB U M

  -- Path of variation: slots `path`, pose `w`, eval point `q`, metric `tilt`.
  -- `p` = nominal pose, `val` = metric at the perturbed Eulerian event.
  let path (a : ℝ) := s + a • ds
  let p := s.1.1
  let w (a) := (path a).1.1
  let q a := point t p (w a)
  let c := p.event t
  let val (a) := tilt g h a ((w a).event t)

  have hn : Nominal t := ⟨(hu.lower (by decide : (1 : ℕ∞) ≤ 2)).fst, hs⟩
  have hx : point t p p = z := point_self t hs
  have hj : CAt 2 Ep.chart x := by
    have hf : CAt 2 (fun a => (uframe a).1) (x 0) := hu.fst
    exact chart_reg hf hs
  have hgx : CAt 1 g (Ep.chart x) := hc
  have hgood : G.Good z := by
    have ha := hn.compare r hs hg
    change Compare G (point t p p) _ _ at ha
    rw [hx] at ha
    exact ha.good (by simp [Glass.n, z, ξ])

  -- The variation of the product.
  have hs' : Moves path 0 1 s ds := by
    simpa using move_tilt (.const _ _ s) (.const _ _ ds)
  have hw : Moves w 0 1 p ds.1.1 := hs'.fst.fst
  have hw2 : CAt 2 w 0 := by
    have hp : CAt 2 path 0 := contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
    exact hp.fst.fst
  have hm : Moves val 0 1 (g c)
      (h + fderiv ℝ g c (X.cons 0 (p.dt ds.1.1 Cyl.focus))) := by
    have hpt : Moves (fun a => (w a).event t) 0 1 c _ :=
      (Moves.const _ _ _).cons (fwd hn.valid hw Cyl.focus)
    exact move_tilt (hpt.trans (.of_diff (hc.diff le_rfl))) (.const _ _ h)
  have hC : Moves (fun a => panel (val a) (path a)) 0 1 C dC :=
    (hm.pair hs').trans (.of_diff ((smooth_panel hg hs).diff le_top))
  have hq : Moves q 0 1 z (dx, -(J.tp.mv ξ)) := move_point hn.valid hw hw2 t
  have hA : Moves (fun a => mount (q a).1) 0 1 A dA :=
    hq.fst.trans (.of_diff ((mount_reg hj).diff le_rfl))
  have hB : Moves (fun a => (viewGlass (tilt g h a) r).topB (q a)) 0 1 B dB :=
    move_B (z := z) hj hu hgx hgood hq h

  let u a := (viewGlass (tilt g h a) r).topB (q a) *
    (mount (q a).1 * panel (val a) (path a))
  have hu' : Moves u 0 1 U M :=
    move_mul hB (move_mul hA hC)

  -- The variation of the rescaled rotation.
  let angle (a) := (path a).1.2 - (uframe t).2
  let read (a) := (Real.sqrt (jac (D p (w a)) Cyl.focus).det)⁻¹ • PanelCalc.rot (angle a)
  have hang : Moves angle 0 1 0 ds.1.2 :=
    (hs'.fst.snd.sub (.const _ _ (uframe t).2)).change (sub_self _) (sub_zero _)
  have hr : Moves read 0 1 1 (Glass.pol (-J.tr/2) ds.1.2) := by
    refine ((move_det hn.valid hw hw2).smul (move_rot hang)).change (one_smul ..) ?_
    rw [one_smul, ← PolarCalc.pol_scalar, ← PolarCalc.pol_add, zero_add, add_zero]

  -- Now invoke the *exact* static result locally, to relate the variations.
  have eq : ∀ᶠ a in 𝓝 0,
      (u a).submatrix BIndex.c id = 0 ∧ (u a).submatrix BIndex.y id = read a := by
    have hv : Tendsto (fun a => unpack (val a)) (𝓝 0) (𝓝 (unpack (g c))) := by
      rw [← hm.value]
      have hd : ContinuousAt (fun u : Ten ℝ => unpack u) (val 0) :=
        (RootCalc.un (k := ⊤) contDiffAt_id).continuousAt
      exact hd.tendsto.comp hm.diff.continuousAt
    have hwv : Tendsto w (𝓝 0) (𝓝 p) := hw.value ▸ hw.diff.continuousAt.tendsto
    filter_upwards [hv.eventually hg.eventually, hwv.eventually hn.valid.eventually] with a hg' hw'
    exact hn.read (s := path a) (g := tilt g h a) r hw' (hg' (unpack_swap _))

  have con := compare_move (hu'.map (PolarCalc.slice BIndex.c id))
    (.const 0 1 0) (eq.mono fun _ h => h.1)
  have phy := compare_move (hu'.map (PolarCalc.slice BIndex.y id)) hr
    (eq.mono fun _ h => h.2)
  exact ⟨con.1, phy.1, con.2, phy.2⟩

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
