module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRoundHeight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDECholesky
public import Mathlib.LinearAlgebra.CrossProduct

/-!
# Controller nodes

For the relay controller of Hi/Hk and laser packet construction of Hl.

A `Node` specifies an event, momentum and sky frame. `spot` makes a
three-parameter family of ports, on a short normal segment through the
event with a small direction cap in orthonormal sky coordinates.
`place` gives a local spacetime chart adapted to this configuration,
using proper time along the segment and centered spatial-affine coordinates
on each slice.

Here `g` is the chamber-normalized metric. A momentum is a spatial
covector; it lifts via `Bichar.wav` to a past-raising covector.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section

section
namespace Stab.Port

/-- Controller node parameters (raw data):
event, momentum, auxiliary vector for framing. See `Node.Valid`.
Not related to the graph nodes `Code.Node`. -/
abbrev Node := V 4 × V 3 × V 3

namespace Node

open scoped Matrix

def event (a : Node) : V 4 := a.1

def time (a : Node) : ℝ := a.event 0

def p (a : Node) : V 3 := a.2.1

def ray (a : Node) : V 4 × V 3 := (a.event, a.p)

def shift (T : ℝ) (a : Node) : Node :=
  (a.event + tx T 0, a.2)

/-- Columns are spatial vectors, orthonormal in the slice metric. -/
def base (G : Mat 4 4) : Mat 3 3 :=
  (cholesky (sliceMetric G))⁻¹

variable (g : Bichar.Met)

/-- Central ray's direction in the base frame. -/
def pole (a : Node) : V 3 :=
  dir (-((base (g a.event))ᵀ *ᵥ a.p))

def reference (a : Node) : V 3 :=
  a.2.2 - (a.pole g ⬝ᵥ a.2.2) • a.pole g

structure Valid (a : Node) : Prop where
  p_ne : a.p ≠ 0
  reference_ne : a.reference g ≠ 0

def rot (a : Node) : Mat 3 3 :=
  let d := a.pole g
  let e := dir (a.reference g)
  (Matrix.of ![e, d ⨯₃ e, d])ᵀ

def drift : Evolution (V 4) :=
  odeC (fun z => sliceNormal (g z.2))

def center (a : Node) (t : ℝ) : V 4 :=
  (drift g).flow 0 a.event t

def stamp (a : Node) (t : ℝ) : ℝ := a.center g t 0

/-- Near the stamp center, choose the first inverse time. -/
def proper (a : Node) (s : ℝ) : ℝ :=
  Classical.epsilon fun t =>
    a.stamp g t = s ∧ ∀ u, a.stamp g u = s → |t| ≤ |u|

def mat (a : Node) (t : ℝ) : Mat 3 3 :=
  base (g (a.center g t)) * a.rot g

def place (a : Node) (z : V 4) : V 4 :=
  a.center g (z 0) + tx 0 (a.mat g (z 0) *ᵥ sp z)

/-- Undo `place` near the event. -/
def locate (a : Node) (y : V 4) : V 4 :=
  let t := a.proper g (y 0)
  tx t ((a.mat g t)⁻¹ *ᵥ sp (y - a.center g t))

/-- Momentum at the axis point, normalized so for a unit direction `d`,
the lifted covector gives 1 on the axis velocity. -/
def momentum (a : Node) (t : ℝ) (d : V 3) : V 3 :=
  -(((a.mat g t)⁻¹)ᵀ *ᵥ d)

def spot (a : Node) (w : ℝ × V 2) : V 4 × V 3 :=
  (a.center g w.1, a.momentum g w.1 (skyDir w.2))

@[simp] lemma center_zero (a : Node) : a.center g 0 = a.event :=
  Evolution.flow_self ..

@[simp] lemma stamp_zero (a : Node) : a.stamp g 0 = a.time := by rw [stamp, center_zero, time]

lemma time_place (a : Node) (z : V 4) : a.place g z 0 = a.stamp g (z 0) := by
  rw [place, Pi.add_apply, tx_zero, add_zero, stamp]

lemma time_locate (a : Node) (y : V 4) : a.locate g y 0 = a.proper g (y 0) := rfl

lemma place_tx (a : Node) (t : ℝ) (x : V 3) :
    a.place g (tx t x) = a.center g t + tx 0 (a.mat g t *ᵥ x) := by
  rw [place, tx_zero, sp_tx]

@[simp] lemma place_center (a : Node) (t : ℝ) : a.place g (tx t 0) = a.center g t := by
  have h : tx 0 (0 : V 3) = 0 := map_zero (txCLE 3)
  rw [place_tx, Matrix.mulVec_zero, h, add_zero]

@[simp] lemma place_zero (a : Node) : a.place g 0 = a.event := by
  have h : tx 0 (0 : V 3) = 0 := map_zero (txCLE 3)
  rw [← h, place_center, center_zero]

open Filter
open scoped ContDiff Topology Matrix.Norms.Elementwise

set_option genSizeOf false
set_option genInjectivity false

/-- Node in a smooth sliced metric germ. -/
structure Good (a : Node) : Prop extends Valid g a where
  smooth : ∀ᶠ z in 𝓝 a.event, ContDiffAt ℝ ∞ g z ∧ Sliced (g z)

def frame (a : Node) (t : ℝ) : Mat 4 4 :=
  jacmat (a.place g) (tx t 0)

/-- Chart properties at a time near zero. -/
structure Axis (a : Node) (t : ℝ) : Prop where
  sliced : Sliced (g (a.center g t))
  cd_center : ContDiffAt ℝ ∞ (fun b : Node × ℝ => b.1.center g b.2) (a, t)
  cd_mat : ContDiffAt ℝ ∞ (fun b : Node × ℝ => b.1.mat g b.2) (a, t)
  cd_place (x : V 3) : ContDiffAt ℝ ∞ (fun b : Node × V 4 => b.1.place g b.2) (a, tx t x)
  cd_momentum (d : V 3) :
    ContDiffAt ℝ ∞ (fun b : Node × ℝ × V 3 => b.1.momentum g b.2.1 b.2.2) (a, t, d)
  cd_spot {w : V 2} (h : rad w < 1) :
    ContDiffAt ℝ ∞ (fun b : Node × ℝ × V 2 => b.1.spot g b.2) (a, t, w)
  cd_frame : ContDiffAt ℝ ∞ (fun b : Node × ℝ => b.1.frame g b.2) (a, t)
  center_velocity : HasDerivAt (a.center g) (sliceNormal (g (a.center g t))) t
  stamp_pos : 0 < deriv (a.stamp g) t
  mat_pull : pull (sliceMetric (g (a.center g t))) (a.mat g t) = 1
  mat_det : (a.mat g t).det ≠ 0
  frame_tx (s : ℝ) (x : V 3) :
    a.frame g t *ᵥ tx s x = s • sliceNormal (g (a.center g t)) + tx 0 (a.mat g t *ᵥ x)
  frame_pull : pull (g (a.center g t)) (a.frame g t) = eta 4
  place_det (x : V 3) : (jacmat (a.place g) (tx t x)).det ≠ 0
  locate_jacmat (x : V 3) :
    jacmat (a.locate g) (a.place g (tx t x)) = (jacmat (a.place g) (tx t x))⁻¹
  frame_wav {d : V 3} (hd : rad d = 1) :
    (a.frame g t)ᵀ *ᵥ Bichar.wav (g (a.center g t)) (a.momentum g t d) = tx 1 (-d)
  raise_wav {d : V 3} (hd : rad d = 1) :
    (g (a.center g t))⁻¹ *ᵥ Bichar.wav (g (a.center g t)) (a.momentum g t d) =
      -(a.frame g t *ᵥ tx 1 d)
  proper_stamp : a.proper g (a.stamp g t) = t
  locate_place (x : V 3) : a.locate g (a.place g (tx t x)) = tx t x

/-- Inverse chart properties at a time near the event time. -/
structure Slice (a : Node) (s : ℝ) : Prop where
  cd_proper : ContDiffAt ℝ ∞ (fun b : Node × ℝ => b.1.proper g b.2) (a, s)
  cd_locate (x : V 3) : ContDiffAt ℝ ∞ (fun b : Node × V 4 => b.1.locate g b.2) (a, tx s x)
  stamp_proper : a.stamp g (a.proper g s) = s
  place_locate (x : V 3) : a.place g (a.locate g (tx s x)) = tx s x

structure Echo (a : Node) (T : ℝ) : Prop where
  valid : (a.shift T).Valid g ↔ a.Valid g
  good : (a.shift T).Good g ↔ a.Good g
  center_eq (t : ℝ) : (a.shift T).center g t = a.center g t + tx T 0
  stamp_eq (t : ℝ) : (a.shift T).stamp g t = a.stamp g t + T
  proper_eq (s : ℝ) : (a.shift T).proper g (s + T) = a.proper g s
  mat_eq (t : ℝ) : (a.shift T).mat g t = a.mat g t
  place_eq (z : V 4) : (a.shift T).place g z = a.place g z + tx T 0
  locate_eq (y : V 4) : (a.shift T).locate g (y + tx T 0) = a.locate g y
  frame_eq (t : ℝ) : (a.shift T).frame g t = a.frame g t
  momentum_eq (t : ℝ) (d : V 3) : (a.shift T).momentum g t d = a.momentum g t d
  spot_eq (w : ℝ × V 2) :
    (a.shift T).spot g w = ((a.spot g w).1 + tx T 0, (a.spot g w).2)

class Theory : Prop where
  near {g : Bichar.Met} {a : Node} : a.Good g → ∀ᶠ b in 𝓝 a, b.Good g
  spot_zero {g : Bichar.Met} {a : Node} (h : a.Good g) :
    ∃ c : ℝ, 0 < c ∧ a.spot g 0 = (a.event, c • a.p)
  axis_joint {g : Bichar.Met} {a : Node} (h : a.Good g) :
    ∀ᶠ b : Node × ℝ in 𝓝 (a, 0), b.1.Axis g b.2
  slice_joint {g : Bichar.Met} {a : Node} (h : a.Good g) :
    ∀ᶠ b : Node × ℝ in 𝓝 (a, a.time), b.1.Slice g b.2
  echo {g : Bichar.Met} {T : ℝ} (hg : Function.Periodic g (tx T 0)) (a : Node) :
    a.Echo g T

namespace Good

export Theory (near spot_zero axis_joint slice_joint)

variable [Theory] {g} {a : Node}

lemma origin (h : a.Good g) : a.Axis g 0 :=
  h.axis_joint.self_of_nhds

lemma axis (h : a.Good g) : ∀ᶠ t in 𝓝 0, a.Axis g t :=
  (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually h.axis_joint

lemma slice (h : a.Good g) : ∀ᶠ t in 𝓝 a.time, a.Slice g t :=
  (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually h.slice_joint

end Good

end Node

end Stab.Port
end

/-! ### Sky coordinates -/

open scoped ContDiff

def skyDrop (x : V 3) : V 2 := fun i => x i.castSucc

lemma cd_skyDrop {n : WithTop ℕ∞} : ContDiff ℝ n skyDrop :=
  contDiff_pi.mpr fun _ => contDiff_apply ..

lemma fderiv_skyDrop (x v : V 3) : fderiv ℝ skyDrop x v = skyDrop v := by
  let A : V 3 →L[ℝ] V 2 := ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.castSucc
  rw [show skyDrop = A from rfl, A.fderiv]

@[simp] lemma skyDrop_skyDir (u : V 2) : skyDrop (skyDir u) = u := by
  funext i
  fin_cases i <;> rfl

variable {x : V 3} {u : V 2}

lemma rad_skyDrop_sq (x : V 3) : rad (skyDrop x) ^ 2 = rad x ^ 2 - (x 2) ^ 2 := by
  rw [rad_sq, rad_sq, dotProduct, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three,
    ← sq (x 2), add_sub_cancel_right]
  rfl

lemma skyDir_skyDrop (hr : rad x = 1) (hx : 0 ≤ x 2) : skyDir (skyDrop x) = x := by
  rw [skyDir, rad_skyDrop_sq, hr, one_pow, sub_sub_cancel, Real.sqrt_sq hx]
  funext i
  fin_cases i <;> rfl

lemma rad_skyDrop_lt (hr : rad x = 1) (hx : 0 < x 2) : rad (skyDrop x) < 1 := by
  apply lt_of_pow_lt_pow_left₀ 2 zero_le_one
  rw [rad_skyDrop_sq, hr]
  exact sub_lt_self _ (pow_pos hx _)

lemma skyDir_pos (hu : rad u < 1) : 0 < skyDir u 2 :=
  Real.sqrt_pos.mpr (sub_pos.mpr (pow_lt_one₀ (rad_nonneg _) hu (by decide)))

lemma rad_skyDir (hu : rad u ≤ 1) : rad (skyDir u) = 1 := by
  apply (sq_eq_sq₀ (rad_nonneg _) zero_le_one).mp
  rw [← sub_add_cancel (rad (skyDir u) ^ 2) ((skyDir u 2) ^ 2), ← rad_skyDrop_sq, skyDrop_skyDir]
  have h := pow_le_one₀ (rad_nonneg _) hu (n := 2)
  change rad u ^ 2 + (√(1 - rad u ^ 2)) ^ 2 = _
  rw [Real.sq_sqrt (sub_nonneg.mpr h), add_sub_cancel, one_pow]

lemma cd_skyDir (hu : rad u < 1) {n : WithTop ℕ∞} : ContDiffAt ℝ n skyDir u := by
  have d (i : Fin 2) := contDiffAt_apply ℝ ℝ (n := n) i u
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact d 0
  · exact d 1
  change ContDiffAt ℝ n (fun v => √(1 - rad v ^ 2)) u
  refine ContDiffAt.sqrt (contDiffAt_const.sub ?_) (Real.sqrt_pos.mp (skyDir_pos hu)).ne'
  simp_rw [rad_sq, dotProduct, Fin.sum_univ_two]
  exact ((d 0).mul (d 0)).add ((d 1).mul (d 1))

lemma fderiv_skyDir (hu : rad u < 1) (v : V 2) :
    fderiv ℝ skyDir u v = ![v 0, v 1, -(u ⬝ᵥ v) / skyDir u 2] := by
  funext i
  have sd := (cd_skyDir (n := 1) hu).differentiableAt one_ne_zero
  rw [show fderiv ℝ skyDir u v i = fderiv ℝ (fun w => skyDir w i) u v by rw [fderiv_apply sd]; rfl]
  have h (i : Fin 2) := hasFDerivAt_apply (𝕜 := ℝ) i u
  fin_cases i
  · exact congrArg (· v) (h 0).fderiv
  · exact congrArg (· v) (h 1).fderiv
  have ne := (Real.sqrt_pos.mp (skyDir_pos hu)).ne'
  change fderiv ℝ (fun w => √(1 - rad w ^ 2)) u v = -(u ⬝ᵥ v) / √(1 - rad u ^ 2)
  simp only [rad_sq, dotProduct, Fin.sum_univ_two] at ne ⊢
  have d := ((h 0).fun_mul (h 0)).fun_add ((h 1).fun_mul (h 1))
  rw [((d.const_sub 1).sqrt ne).fderiv]
  simp only [smul_apply, neg_apply, add_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  ring

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
