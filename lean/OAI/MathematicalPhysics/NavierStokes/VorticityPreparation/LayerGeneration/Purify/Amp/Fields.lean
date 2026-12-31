module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.PacketAmplitudeRecordsAndPrices
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.Readout
public import OAI.Analysis.VectorCalculus.Identities


open OAI.Analysis.AsymptoticField.Tropical OAI.Analysis.IncompressibleFlow.VolumePreserving
open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
open Set Metric
open scoped ContDiff FastVector

namespace VorticityPreparation.LayerGeneration.Purify.Amp

variable {p : TierBudgets}

/-! ## Basic identities in the communication directions -/

/-- Frame axes q, -p, vertical. -/
def axis (o : Bool) (i : Fin 3) := aim (axisTalk o) i

@[simp, scoped trop_rule]
lemma norm_axis (o : Bool) (i : Fin 3) : ‖axis o i‖ = 1 := by simp [axis, aim]

@[simp] lemma axis_zero (o : Bool) : axis o 0 = qaxis o := aim_talk_zero o
@[simp] lemma axis_two (o : Bool) : axis o 2 = unitVec 2 := aim_talk_two o

lemma axis_coord (o : Bool) (i) (z : R3) :
    dot (axis o i) z = (axisTalk o).symm z i :=
  (dot_comm ..).trans (dot_aim ..)

lemma reconstruct (o) (u : R3) :
    dot (axis o 0) u • axis o 0 + dot (axis o 1) u • axis o 1 +
    dot (axis o 2) u • axis o 2 = u := by
  have e := sum_unitVec ((axisTalk o).symm u)
  rw [Fin.sum_univ_three] at e
  simp only [↓axis_coord, axis, aim, ← map_smul, ← map_add]
  rw [e, LinearIsometryEquiv.apply_symm_apply]

lemma horizontal (o) :
    axis o 1 + face o • axis o 0 = -(Real.sqrt 2 • unitVec 0) := by
  rw [add_comm]
  have hr : √2 ≠ 0 := by positivity
  have h := reconstruct o (-(√2 • unitVec 0))
  simp only [dot_neg_right, dot_smul_right, dot_unitVec_right] at h
  simpa [axis, qaxis, paxis, hr] using h

lemma plane_cross (o) : cross (axis o 0) (axis o 1) = unitVec 2 := by
  rw [eq_sub_of_add_eq (horizontal o), cross_sub_right, cross_smul_right,
    cross_self_eq_zero, smul_zero, sub_zero, axis_zero]
  have hr : √2 ≠ 0 := by positivity
  ext i; fin_cases i <;> simp [cross_apply_fin, qaxis, hr]

lemma div_axis (o) (u : R3 → R3) (y) :
    coordDivergence u y = ∑ i, dot (axis o i) (fderiv ℝ u y (axis o i)) := by
  simp only [↓axis_coord, axis]
  generalize axisTalk o = L
  let O := L.toLinearIsometry.toContinuousLinearMap
  let P := L.symm.toLinearIsometry.toContinuousLinearMap
  have h : O * P = 1 :=
    ContinuousLinearMap.ext (fun z => L.apply_symm_apply z)
  change _ = mtrace (P * (fderiv ℝ u y * O))
  rw [mtrace_mul, mul_assoc, h, mul_one, ← jacobian_eq_fderiv, mtrace_jacobian]

/-! ## Snapshot -/

section
open LocalizedVorticity.Lens Trop

/-- Geometry record for one instant of a communication.
Patch radius `V^.34` about the freezing point. -/
structure Snap (s : Setting p) (o : Bool) where
  /-- Geometry will be frozen here. -/
  x : R3
  dom : ball x (p.V ^ (0.34 : ℝ)) ⊆ (cart p s.h).dom
  F : Motion
  t : ℝ
  q : Depth
  view : (cart p s.h).View p s.h F t q
  axes : q.axes = axisTalk o
  bleach_le : bleach p s.h q ≤ geo p * p.b
  height : s.h * q.m ≤ p.V ^ (-0.25 : ℝ)
  aspect : q.e / q.d ≤ p.V ^ (0.271 : ℝ)

namespace Snap

variable {s : Setting p} {o : Bool} (g : Snap s o)

def β := bleach p s.h g.q

/-- Inverse axis lengths normalized to `1` in the most compressed direction q.
These widths give relative scales of the diffusion matrix `Y`
(see `dot_Y`, `Y_col`). -/
def width (i : Fin 3) := g.q.d / g.q.scale i

def n := s.N0 * g.β ^ 2

def R := (cart p s.h).R s.h g.q g.F g.t
def Y := (cart p s.h).Y p g.F g.t

def col (i : Fin 3) (y : R3) := g.R y (unitVec i)

def row (i : Fin 3) (y : R3) := transp (g.R y).inverse (unitVec i)

def patch := ball g.x (p.V ^ (0.34 : ℝ))

lemma center : g.x ∈ g.patch := mem_ball_self (by payfund [])

def lower := Screen.lower s.h g.q

/-- The first two axes have widths 1 and α. -/
def α := g.width 1

/-- At deep times there is a large gap to the third width. -/
def Deep := g.α ≤ p.V ^ (-0.255 : ℝ) ∧
  g.width 2 ≤ g.α * p.V ^ (-0.05 : ℝ)

/-- At shallow times the contribution to the source (and also the
calibration reading) will be negligible. -/
def Shallow := g.β ≤ p.b * p.V ^ (-0.004 : ℝ)

lemma deep_of (h : p.V ^ (0.255 : ℝ) ≤ g.q.e / g.q.d ∧
    g.q.e ≤ p.V ^ (-0.05 : ℝ)) : g.Deep := by
  simp only [Deep, α, width, Depth.scale_one, Depth.scale_two]
  constructor <;> payfund [h, g.view.ordered.pos, g.view.ordered.one_le, g.view.ordered.pos_e]

@[simp] lemma width_zero : g.width 0 = 1 := div_self g.view.ordered.pos.ne'

lemma width_one : g.width 1 = g.α := rfl

lemma width_price (i) : Trigger (g.width i) (0 < g.width i ∧ g.width i ≤ 1) :=
  ⟨div_pos g.view.ordered.pos (g.view.ordered.pos_scale i),
    div_le_one_of_le₀ (g.view.ordered.le_scale i) (g.view.ordered.pos_scale i).le⟩

lemma α_price : Trigger g.α (p.V ^ (-0.271 : ℝ) ≤ g.α ∧ g.α ≤ 1) := by
  refine ⟨?_, (g.width_price 1).2⟩
  change _ ≤ g.q.d / g.q.e
  payfund [g.aspect, g.view.ordered.pos, g.view.ordered.pos_e]

lemma β_price [OK s] : Trigger g.β (0 < g.β ∧ g.β ≤ geo p * p.b) := by
  refine ⟨?_, g.bleach_le⟩
  unfold β bleach
  payfund [g.view.ordered.pos]

end Snap

attribute [scoped trop_rule] Snap.width_price Snap.α_price Snap.β_price Snap.n.eq_1

namespace Snap

variable {s : Setting p} [OK s] {o : Bool} (g : Snap s o)

/-! ## Global smoothness and nonsingularity -/

lemma full (s : Setting p) [OK s] :
    Screen.Regular ⟨univ, (cart p s.h).label⟩ s.h :=
  Screen.regular_cart_aux (by payfund []) isOpen_univ

omit [OK s] in
private lemma at_time {f : ℝ × R3 → Mat 3 3} (h : ContDiffOn ℝ ∞ f (univ ×ˢ univ)) :
    ContDiff ℝ 1 (fun y => f (g.t, y)) :=
  (h.of_le (by decide)).comp_contDiff (contDiff_const.prodMk contDiff_id)
    (fun _ => ⟨trivial, trivial⟩)

lemma smooth_R : ContDiff ℝ 1 g.R :=
  (g.at_time ((full s).joint_D g.F)).clm_comp contDiff_const

lemma det_R (y) : (g.R y).det ≠ 0 :=
  (full s).det_R_ne g.F g.t (mem_univ y) g.view.ordered

lemma det_Y (y) : (g.Y y).det ≠ 0 :=
  Readout.det_Y (full s) (mem_univ y) p g.F g.t

lemma smooth_inv : ContDiff ℝ 1 (fun y => (g.R y).inverse) :=
  contDiff_iff_contDiffAt.mpr fun y => (contDiffAt_inverse (g.det_R y)).comp y g.smooth_R.contDiffAt

lemma smooth_Y : ContDiff ℝ 1 g.Y :=
  g.at_time ((full s).joint_Y g.F p)

/-! ## Frame identities -/

lemma spread (y) : Heat.Spread (p.V * s.h) g.q (g.R y).inverse (g.Y y) :=
  Readout.spread (by payfund []) g.view.ordered

lemma inverse_recover (y z : R3) :
    dot (g.col 0 y) z • g.row 0 y + dot (g.col 1 y) z • g.row 1 y +
      dot (g.col 2 y) z • g.row 2 y = z := by
  have hc (i) : dot (g.col i y) z = transp (g.R y) z i := by
    rw [← dot_unitVec_right, dot_transp, dot_comm]
    rfl
  have hs := sum_unitVec (transp (g.R y) z)
  rw [Fin.sum_univ_three] at hs
  simp only [row, hc, ← map_smul, ← map_add]
  rw [hs, ← mul_apply_eq_comp, ← transp_mul, mat_mul_inverse (g.det_R y), transp_one]
  rfl

lemma dot_Y (i) (y z) :
    dot (axis o i) (g.Y y z) = g.β * g.width i * dot (g.row i y) z := by
  rw [β, width, ← Readout.price g.view.ordered, axis, ← g.axes]
  exact (g.spread y).axes z i

lemma Y_col (i) (y) :
    g.Y y (g.col i y) = (g.β * g.width i) • axis o i := by
  rw [β, width, ← Readout.price g.view.ordered, axis, ← g.axes]
  exact (g.spread y).column (mat_inverse_mul (g.det_R y)) i

lemma dot_Y_inv (i) (y z) :
    g.β * g.width i * dot (axis o i) (transp (g.Y y).inverse z) =
      dot (g.col i y) z := by
  rw [dot_comm, ← dot_smul_right, ← Y_col, dot_transp, ← mul_apply_eq_comp,
    mat_inverse_mul (g.det_Y y), dot_comm]
  rfl

/-! ## Bounds. Slow variation in the lowered coordinates -/

lemma lower_bd : ‖g.lower‖ ≤ p.V ^ (-0.25 : ℝ) :=
  (Screen.norm_lower (by payfund []) g.view.ordered).trans g.height

lemma lower_axis : ‖g.lower (axis o 0)‖ ≤ p.V ^ (-0.6 : ℝ) := by
  rw [lower, axis, ← g.axes, Screen.lower_aim, norm_smul, norm_unitVec,
    Depth.scale_zero]
  payfund [g.view.ordered.pos, g.view.ordered.le_e, g.view.ordered.le_one]

/-- Bounds in stretched coordinates. `R`'s columns and its inverse's rows
both have these bounds. -/
structure Slow (f : R3 → R3) : Prop where
  smooth : ContDiff ℝ 1 f
  shot {y} : y ∈ g.patch → Screen.Shot s.h g.q (geo p)⁻¹ f y (geo p)

lemma col_slow (i) : g.Slow (g.col i) := by
  refine ⟨(Heat.col i).contDiff.comp g.smooth_R, fun {y} hy => ?_⟩
  exact ((g.view.shot (g.dom hy)).map (Heat.col i)).mono le_rfl
    (by payfund [Heat.norm_col i])

lemma row_slow (i) : g.Slow (g.row i) := by
  refine ⟨(Heat.row i).contDiff.comp g.smooth_inv, fun {y} hy => ?_⟩
  exact ((g.view.shot_inv (g.dom hy)).map (Heat.row i)).mono le_rfl
    (by payfund [Heat.norm_row i])

namespace Slow

variable {g} {f : R3 → R3} {y : R3} (hf : g.Slow f)
include hf

omit [OK s] in
lemma bound (hy : y ∈ g.patch) : ‖f y‖ ≤ geo p :=
  (hf.shot hy).norm_le

lemma slope (hy : y ∈ g.patch) (j) :
    ‖fderiv ℝ f y (axis o j)‖ ≤ p.V ^ (-0.24 : ℝ) := by
  apply ((hf.shot hy).slope (by payfund []) g.view.ordered (by payfund []) _).trans
  change _ * ‖g.lower (axis o j)‖ ≤ _
  payfund [g.lower_bd, g.lower.le_opNorm (axis o j)]

lemma lip (hy : y ∈ g.patch) :
    ‖f y - f g.x‖ ≤ geo p / (geo p)⁻¹ * ‖g.lower (y - g.x)‖ :=
  Screen.shot_lip (fun _ => hf.shot) (by payfund []) g.view.ordered
    (by payfund []) (convex_ball ..) hy g.center

end Slow

/-! ## Planar Gram matrix `((A,C),(C,D))` -/

def matrix := (g.R g.x).inverse

/-- Gram matrix at the freezing point. -/
def G := Readout.entry g.matrix

omit [OK s] in
lemma G_symm (i j) : g.G i j = g.G j i := dot_comm ..

lemma bound : Readout.Bound g.matrix (g.R g.x) (geo p) :=
  ⟨mat_inverse_mul (g.det_R _), g.view.norm_R (g.dom g.center),
    g.view.norm_inv_R (g.dom g.center)⟩

lemma G_bound (i j) : |g.G i j| ≤ geo p ^ 2 :=
  g.bound.entry_le i j

def A := g.G 0 0
def C := g.G 0 1
def D := g.G 1 1

def area := Readout.area g.matrix

/-- Determines calibrated response; see `response_eq`. -/
def schur := Readout.factor .comm g.matrix

omit [OK s] in
lemma area_sq : g.area ^ 2 = g.A * g.D - g.C ^ 2 :=
  Readout.area_sq (M := g.matrix)

lemma A_price : Trigger g.A ((geo p ^ 2)⁻¹ ≤ g.A ∧ g.A ≤ geo p ^ 2) := g.bound.diagonal 0

lemma C_price : Trigger g.C (|g.C| ≤ geo p ^ 2) := g.G_bound 0 1

lemma D_price : Trigger g.D ((geo p ^ 2)⁻¹ ≤ g.D ∧ g.D ≤ geo p ^ 2) := g.bound.diagonal 1

lemma area_price : Trigger g.area ((geo p ^ 2)⁻¹ ≤ g.area ∧ g.area ≤ geo p ^ 2) :=
  g.bound.area_cost

end Snap

attribute [scoped trop_rule] Snap.A_price Snap.C_price Snap.D_price Snap.area_price

namespace Snap

variable {s : Setting p} [OK s] {o : Bool} (g : Snap s o)

lemma schur_eq : g.schur = g.area ^ 2 / g.D :=
  Readout.comm_eq (g.bound.square_pos 1).ne'

/-! ## Reading -/

private lemma unread (C) :
    s.N0 * Readout.intensity C p (cart p s.h) (axisTalk o) g.x g.F g.t / s.μ =
      (g.n / s.μ) * Readout.factor C g.matrix := by
  rw [← g.axes, Readout.intensity_eq (h := s.h) (by payfund []) g.view.ordered,
    ← mul_assoc, mul_div_right_comm]; rfl

lemma power_eq : power s g.F o g.x g.t = (g.n / s.μ) * g.A := by
  -- Make the intensity reduction explicit (faster).
  simpa only [Readout.intensity, Readout.factor, Readout.pick, power, Screen.power, A, G]
    using g.unread .heat

lemma response_eq : response s g.F o g.x g.t = (g.n / s.μ) * g.schur :=
  g.unread .comm

lemma response_le : |response s g.F o g.x g.t| ≤ power s g.F o g.x g.t := by
  rw [response_eq, power_eq]
  payfund [show 0 < g.schur from g.bound.comm_pos, show g.schur ≤ g.A from Readout.comm_le]

/-! ## Complex resonant slopes

For both signs `σ = ±i area` set
`λ = (C-σ)/A`, `gain = -σ/λ`. The modes will be tested at these
two slopes and then added back together; the gains average to `schur`.
-/

def σ (b : Bool) : ℂ := if b then Complex.I * g.area else -(Complex.I * g.area)

def slope (b : Bool) := (g.C - g.σ b) / g.A

def gain (b : Bool) := -g.σ b * (g.C + g.σ b) / g.D

omit [OK s] in
lemma σ_add : g.σ false + g.σ true = 0 := neg_add_cancel _

omit [OK s] in
lemma σ_sq (b) : (g.σ b) ^ 2 = -(g.area : ℂ) ^ 2 := by
  cases b <;> simp [σ, mul_pow]

lemma σ_norm (b) : ‖g.σ b‖ = g.area := by
  have h : 0 < g.area := by payfund []
  cases b <;> simp [σ, abs_of_pos h]

lemma slope_first (b) : g.slope b * g.A = g.C - g.σ b :=
  div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (by payfund []))

lemma slope_second (b) : g.slope b * (g.C + g.σ b) = g.D := by
  apply mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr (by payfund [] : g.A ≠ 0))
  rw [mul_right_comm, slope_first]
  have hd : (g.area : ℂ) ^ 2 = (g.A : ℂ) * g.D - (g.C : ℂ) ^ 2 := by
    exact_mod_cast g.area_sq
  linear_combination -g.σ_sq b + hd

lemma slope_im (b) : |(g.slope b).im| = g.area / g.A := by
  rw [eq_div_iff (by payfund []), ← abs_of_pos (by payfund [] : 0 < g.A), ← abs_mul]
  have h := congrArg Complex.im (g.slope_first b)
  cases b <;> simp [σ] at h <;> simp [h, abs_of_pos (by payfund [] : 0 < g.area)]

lemma slope_price (b) : ‖g.slope b‖ ≤ geo p ^ 6 := by
  unfold slope
  payfund [g.σ_norm b]

lemma gain_price (b) : ‖g.gain b‖ ≤ geo p ^ 9 := by
  unfold gain
  payfund [g.σ_norm b]

lemma slope_gain (b) : g.slope b * g.gain b = -g.σ b := by
  rw [gain, ← mul_div_assoc, mul_left_comm, slope_second,
    mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (by payfund []))]

lemma gain_pair : g.gain false + g.gain true = 2 * g.schur := by
  rw [gain, gain, ← add_div, schur_eq]
  push_cast
  rw [← mul_div_assoc]
  congr 1
  linear_combination -g.σ_sq false - g.σ_sq true - (g.C : ℂ) * g.σ_add

end Snap

attribute [scoped trop_rule] Snap.σ_norm Snap.slope_price Snap.gain_price

end

/-! ## Fields in this geometry -/

variable {s : Setting p} {o : Bool}

/-- This snapshot's fields (before any frequency projection).
`W` is the vorticity in cells. The velocity `v` is in physical space;
`u` is in cells (thus also the velocity appearing in interaction).
See `Physics` for units and formulas. -/
structure Fields (g : Snap s o) where
  W : R3 → R3
  u : R3 → R3
  v : R3 → R3
  A : Set R3
  fit : g.patch ⊆ A
  physics : Physics s g.β g.Y A W u v

open Filter
open scoped Topology

lemma dot_slope {u : R3 → R3} {h : R3 → ℝ} {x a : R3} {r : ℝ}
    (hu : ContDiff ℝ 1 u) (hh : ContDiff ℝ 1 h)
    (he : (fun y => dot a (u y)) =ᶠ[𝓝 x] fun y => r * h y)
    (b : R3) :
    dot a (fderiv ℝ u x b) = r * fderiv ℝ h x b := by
  have h₁ := (dotCLM ℝ a).hasFDerivAt.comp x (hu.differentiable one_ne_zero x).hasFDerivAt
  have h₂ := (hh.differentiable one_ne_zero x).hasFDerivAt.const_mul r
  exact DFunLike.congr_fun (h₁.unique (h₂.congr_of_eventuallyEq he)) b

namespace Fields

variable {g : Snap s o} (f : Fields g)

/-- Velocity in physical space in units `a h²/d`. -/
def phys := g.β⁻¹ • f.v

def pairWith (r : R3 → R3) (y : R3) := dot (r y) (f.phys y)

/-- Use components `V` for divergence, and `H` for curl. -/
def V (i : Fin 3) := f.pairWith (g.row i)

def H (i : Fin 3) := f.pairWith (g.col i)

def J (y) := transp (g.Y y).inverse (f.v y)

lemma smooth_phys : ContDiff ℝ 1 f.phys :=
  f.physics.smooth_v.const_smul g.β⁻¹

lemma smooth_pair {r} (hr : g.Slow r) : ContDiff ℝ 1 (f.pairWith r) :=
  contDiff_dot hr.smooth f.smooth_phys

variable [OK s]

lemma smooth_V (i) : ContDiff ℝ 1 (f.V i) :=
  f.smooth_pair (g.row_slow i)

lemma smooth_H (i) : ContDiff ℝ 1 (f.H i) :=
  f.smooth_pair (g.col_slow i)

lemma smooth_J : ContDiff ℝ 1 f.J := by
  have hi : ContDiff ℝ 1 (fun y => (g.Y y).inverse) :=
    contDiff_iff_contDiffAt.mpr fun y => (contDiffAt_inverse (g.det_Y y)).comp y
      g.smooth_Y.contDiffAt
  exact ((transpCLM ℝ).contDiff.comp hi).clm_apply f.physics.smooth_v

lemma dot_u {y} (hy : y ∈ g.patch) (i) :
    dot (axis o i) (f.u y) = (g.n * g.width i) * f.V i y := by
  rw [f.physics.flow y (f.fit hy), dot_smul_right, g.dot_Y, V, pairWith, phys, Pi.smul_apply,
    dot_smul_right, Snap.n]
  have : g.β ≠ 0 := by payfund []
  field_simp

lemma dot_J (y i) :
    dot (axis o i) (f.J y) = (g.width i)⁻¹ * f.H i y := by
  rw [H, pairWith, phys, Pi.smul_apply, dot_smul_right, ← g.dot_Y_inv, J]
  have hb : g.β ≠ 0 := by payfund []
  have hw : g.width i ≠ 0 := by payfund []
  field_simp

/-! ## Equations at a point

In the frame, components of `u` have the formula of `dot_u`:
single scale `n`, then in each component its width times
the corresponding V-component. Components of `J`, the field whose
curl should be close to `W`, are H-components divided by widths.
Here we rewrite the div/curl equations.
-/

def V' (i j) (y : R3) := fderiv ℝ (f.V i) y (axis o j)
def H' (i j) (y : R3) := fderiv ℝ (f.H i) y (axis o j)

variable {y : R3}

lemma div_eq (hy : y ∈ g.patch) :
    f.V' 0 0 y + g.α * f.V' 1 1 y = -(g.width 2 * f.V' 2 2 y) := by
  have h (i) : dot (axis o i) (fderiv ℝ f.u y (axis o i)) =
      (g.n * g.width i) * f.V' i i y :=
    dot_slope f.physics.smooth_u (f.smooth_V i)
      (Eventually.mono (isOpen_ball.mem_nhds hy) (fun _ hz => f.dot_u hz i)) _
  have hd := f.physics.div y (f.fit hy)
  rw [div_axis o, Fin.sum_univ_three, h, h, h, Snap.width_zero, Snap.width_one] at hd
  apply mul_left_cancel₀ (by payfund [] : g.n ≠ 0)
  linear_combination hd

lemma curl_eq (i j) :
    dot (curl f.J y) (cross (axis o i) (axis o j)) =
      (g.width j)⁻¹ * f.H' j i y - (g.width i)⁻¹ * f.H' i j y := by
  have h (i j) : dot (fderiv ℝ f.J y (axis o j)) (axis o i) =
      (g.width i)⁻¹ * f.H' i j y := by
    rw [dot_comm]
    exact dot_slope f.smooth_J (f.smooth_H i) (Eventually.of_forall (fun z => f.dot_J z i)) _
  rw [dot_curl_cross, jacobian_eq_fderiv, h, h]

lemma curl_plane : f.H' 1 0 y = g.α * (f.H' 0 1 y + curl f.J y 2) := by
  rw [← dot_unitVec_right, ← plane_cross o, f.curl_eq, Snap.width_zero,
    Snap.width_one, inv_one, one_mul, add_sub_cancel, mul_inv_cancel_left₀ (by payfund [])]

omit [OK s] in
lemma curl_crude (hy : y ∈ g.patch) : ‖curl f.J y‖ ≤ p.D ^ (-2 : ℝ) := by
  have h : ‖curl f.J y - f.W y‖ ≤ p.V ^ (-0.001 : ℝ) := f.physics.vortex y (f.fit hy)
  exact norm_chain h (f.physics.W_bound y (f.fit hy)) (by payfund [])

omit [OK s] in
lemma curl_error (hy : y ∈ g.patch) :
    |curl f.J y 2 - f.W y 2| ≤ p.V ^ (-0.001 : ℝ) :=
  (PiLp.norm_apply_le (curl f.J y - f.W y) 2).trans (f.physics.vortex y (f.fit hy))

/-! ## Derivative and freezing estimates

We want a two-channel system for components V₀ and H₁.
Need also a relation between ∂₁ V and ∂₁ H.

* `pair_freeze`: derivatives as if columns and rows were frozen
  (in region where lowered distance small).
* `vertical`: ∂₁ H₂ tiny by another curl component.
* `couple`: thus ∂₁ V is given to high accuracy by applying G
  to (∂₁ H₀, ∂₁ H₁, 0), using `inverse_recover`.
-/

lemma phys_bound (hy : y ∈ g.patch) : ‖f.phys y‖ ≤ p.D ^ (-0.5 : ℝ) := by
  rw [phys, Pi.smul_apply]
  payfund [(le_max_left ..).trans (f.physics.v_bound y (f.fit hy))]

lemma phys_slope (hy : y ∈ g.patch) (j) :
    ‖fderiv ℝ f.phys y (axis o j)‖ ≤ p.D ^ (-0.5 : ℝ) := by
  rw [phys, fderiv_const_smul (f.physics.smooth_v.differentiable one_ne_zero y), smul_apply]
  payfund [(le_max_right ..).trans (f.physics.v_bound y (f.fit hy)),
    (fderiv ℝ f.v y).le_opNorm (axis o j)]

variable {r : R3 → R3}

attribute [local trop_rule] norm_dot_le norm_cross_le

lemma pair_bound (hr : g.Slow r) (hy : y ∈ g.patch) :
    |f.pairWith r y| ≤ p.D⁻¹ := by
  unfold pairWith
  payfund [hr.bound hy, f.phys_bound hy]

omit [OK s] in
lemma pair_eq (hr : g.Slow r) (y z) :
    fderiv ℝ (f.pairWith r) y z =
      dot (r y) (fderiv ℝ f.phys y z) + dot (fderiv ℝ r y z) (f.phys y) := by
  unfold pairWith
  simp only [dot_eq_inner]
  exact fderiv_inner_apply ℝ (hr.smooth.differentiable one_ne_zero _)
    (f.smooth_phys.differentiable one_ne_zero _) _

lemma pair_small (hr : g.Slow r) (hy : y ∈ g.patch) (j) :
    |dot (fderiv ℝ r y (axis o j)) (f.phys y)| ≤ p.V ^ (-0.2 : ℝ) := by
  payfund [hr.slope hy j, f.phys_bound hy]

lemma pair_slope (hr : g.Slow r) (hy : y ∈ g.patch) (j) :
    |fderiv ℝ (f.pairWith r) y (axis o j)| ≤ p.D⁻¹ := by
  rw [pair_eq f hr, ← Real.norm_eq_abs]
  payfund [f.pair_small hr hy j, hr.bound hy, f.phys_slope hy j]

lemma pair_freeze (hr : g.Slow r) (hy : y ∈ g.patch)
    (hl : ‖g.lower (y - g.x)‖ ≤ p.V ^ (-0.1 : ℝ)) (j) :
    |fderiv ℝ (f.pairWith r) y (axis o j) -
      dot (r g.x) (fderiv ℝ f.phys y (axis o j))| ≤ p.V ^ (-0.08 : ℝ) := by
  rw [pair_eq f hr, add_sub_right_comm, ← dot_sub_left, ← Real.norm_eq_abs]
  payfund [hl, hr.lip hy, f.pair_small hr hy j, f.phys_slope hy j]

lemma V_bound (hy : y ∈ g.patch) (i) : |f.V i y| ≤ p.D⁻¹ :=
  f.pair_bound (g.row_slow i) hy

lemma H_bound (hy : y ∈ g.patch) (i) : |f.H i y| ≤ p.D⁻¹ :=
  f.pair_bound (g.col_slow i) hy

lemma V'_bound (hy : y ∈ g.patch) (i j) : |f.V' i j y| ≤ p.D⁻¹ :=
  f.pair_slope (g.row_slow i) hy j

lemma H'_bound (hy : y ∈ g.patch) (i j) : |f.H' i j y| ≤ p.D⁻¹ :=
  f.pair_slope (g.col_slow i) hy j

/-- Suppress the vertical component's contribution. -/
lemma vertical (h : g.Deep) (hy : y ∈ g.patch) :
    |f.H' 2 1 y| ≤ p.V ^ (-0.04 : ℝ) := by
  have he : f.H' 2 1 y = g.width 2 *
      (dot (curl f.J y) (cross (axis o 1) (axis o 2)) + g.α⁻¹ * f.H' 1 2 y) := by
    rw [curl_eq, Snap.width_one, sub_add_cancel, mul_inv_cancel_left₀ (by payfund [])]
  rw [he, ← Real.norm_eq_abs]
  payfund [h.2, f.curl_crude hy, f.H'_bound hy 1 2]

/-- Approximately planar Gram relation, with coefficients frozen. -/
lemma couple (h : g.Deep) (hy : y ∈ g.patch)
    (hl : ‖g.lower (y - g.x)‖ ≤ p.V ^ (-0.1 : ℝ)) (i) :
    |f.V' i 1 y - (f.H' 0 1 y * g.G i 0 + f.H' 1 1 y * g.G i 1)| ≤ p.V ^ (-0.03 : ℝ) := by
  let z := fderiv ℝ f.phys y (axis o 1)
  let l (j) := dot (g.col j g.x) z
  let a := dot (g.row i g.x) z
  have hv : |f.V' i 1 y - a| ≤ p.V ^ (-0.08 : ℝ) :=
    f.pair_freeze (g.row_slow i) hy hl 1
  have hh (j) : |f.H' j 1 y - l j| ≤ p.V ^ (-0.08 : ℝ) :=
    f.pair_freeze (g.col_slow j) hy hl 1
  have hu : ‖l 2‖ ≤ p.V ^ (-0.038 : ℝ) := by
    rw [← sub_sub_self (f.H' 2 1 y) (l 2)]
    payfund [hh 2, f.vertical h hy]
  have he : a = l 0 * g.G i 0 + l 1 * g.G i 1 + l 2 * g.G i 2 := by
    have hi := congrArg (dot (g.row i g.x)) (g.inverse_recover g.x z)
    simp only [dot_add_right, dot_smul_right] at hi
    exact hi.symm
  rw [show f.V' i 1 y - (f.H' 0 1 y * g.G i 0 + f.H' 1 1 y * g.G i 1) =
      (f.V' i 1 y - a) - (f.H' 0 1 y - l 0) * g.G i 0 -
      (f.H' 1 1 y - l 1) * g.G i 1 + l 2 * g.G i 2 from by rw [he]; ring,
    ← Real.norm_eq_abs]
  payfund [hv, hh 0, hh 1, hu, g.G_bound i 0, g.G_bound i 1, g.G_bound i 2]

/-! ## First-order diagonalization

Derivative of `mode` along q has, up to small terms and the known source,
just one term: α times `drift` (see `along`). Due to the Gram coupling above
(and choice of coefficients), this drift cancels with the slope times ∂₁
of the *same mode*. Furthermore, ∂₁ can be replaced by -√2 ∂x
up to a small error, so we get an approximate equation with operator `L`.
-/

def mode (b : Bool) (y : R3) := (f.V 0 y : ℂ) + g.σ b * f.H 1 y

lemma smooth_mode (b) : ContDiff ℝ 1 (f.mode b) :=
  (Complex.ofRealCLM.contDiff.comp (f.smooth_V 0)).add
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (f.smooth_H 1)))

lemma mode_bound (hy : y ∈ g.patch) (b) :
    ‖f.mode b y‖ ≤ p.D ^ (-2 : ℝ) := by
  unfold mode
  payfund [f.V_bound hy 0, f.H_bound hy 1]

omit [OK s] in
lemma mode_pair (y) : f.mode false y + f.mode true y = 2 * (f.V 0 y : ℂ) := by
  rw [mode, mode, add_add_add_comm, ← add_mul, g.σ_add, zero_mul, add_zero, two_mul]

lemma mode_slope (b j) :
    fderiv ℝ (f.mode b) y (axis o j) =
      (f.V' 0 j y : ℂ) + g.σ b * f.H' 1 j y := by
  have hv := Complex.ofRealCLM.hasFDerivAt.comp y
    ((f.smooth_V 0).differentiable one_ne_zero y).hasFDerivAt
  have hh := Complex.ofRealCLM.hasFDerivAt.comp y
    ((f.smooth_H 1).differentiable one_ne_zero y).hasFDerivAt
  exact DFunLike.congr_fun (hv.add (hh.const_mul (g.σ b))).fderiv _

def drift (b : Bool) (y : R3) :=
  -(f.V' 1 1 y : ℂ) + g.σ b * f.H' 0 1 y

lemma along (hy : y ∈ g.patch) (b) :
    fderiv ℝ (f.mode b) y (axis o 0) =
      g.α * (f.drift b y + g.σ b * curl f.J y 2) -
      g.width 2 * (f.V' 2 2 y : ℂ) := by
  rw [mode_slope, eq_sub_of_add_eq (f.div_eq hy), f.curl_plane, drift]
  push_cast
  ring

lemma along_tiny (h : g.Deep) (hy : y ∈ g.patch) (b) :
    ‖fderiv ℝ (f.mode b) y (axis o 0)‖ ≤ p.V ^ (-0.2 : ℝ) := by
  rw [along f hy, drift]
  have hc : |curl f.J y 2| ≤ ‖curl f.J y‖ := PiLp.norm_apply_le (curl f.J y) 2
  payfund [h.1, h.2, f.V'_bound hy 1 1, f.V'_bound hy 2 2, f.H'_bound hy 0 1,
    hc, f.curl_crude hy]

lemma cancel (h : g.Deep) (hy : y ∈ g.patch)
    (hl : ‖g.lower (y - g.x)‖ ≤ p.V ^ (-0.1 : ℝ)) (b) :
    ‖f.drift b y + g.slope b * fderiv ℝ (f.mode b) y (axis o 1)‖ ≤ p.V ^ (-0.02 : ℝ) := by
  let err (i) := f.V' i 1 y - (f.H' 0 1 y * g.G i 0 + f.H' 1 1 y * g.G i 1)
  have he (i) : |err i| ≤ p.V ^ (-0.03 : ℝ) := f.couple h hy hl i
  have hz : f.drift b y + g.slope b * fderiv ℝ (f.mode b) y (axis o 1) =
      g.slope b * (err 0 : ℂ) - err 1 := by
    rw [drift, mode_slope]
    unfold err
    rw [g.G_symm 1 0, ← Snap.A, ← Snap.C, ← Snap.D]
    push_cast
    linear_combination (f.H' 0 1 y : ℂ) * g.slope_first b +
      (f.H' 1 1 y : ℂ) * g.slope_second b
  rw [hz]
  payfund [he 0, he 1]

end Fields

/-- Horizontal coefficient. Its imaginary part enforces decay (one sign in
each direction). -/
def Snap.speed (g : Snap s o) (b : Bool) : ℂ :=
  (Real.sqrt 2 : ℝ) * g.α * g.slope b

def Snap.L (g : Snap s o) (b : Bool) (F : R3 → ℂ) (y : R3) :=
  fderiv ℝ F y (axis o 0) - g.speed b * partialDeriv 0 F y

lemma Snap.L_eq (g : Snap s o) (b) (F : R3 → ℂ) (y : R3) :
    g.L b F y = fderiv ℝ F y (axis o 0) +
      g.α * (g.slope b * fderiv ℝ F y (axis o 1)) +
      g.α * (g.slope b * face o * fderiv ℝ F y (axis o 0)) := by
  rw [L, partialDeriv, Snap.speed, eq_sub_of_add_eq (horizontal o), map_sub, map_neg,
    map_smul, map_smul, Complex.real_smul, Complex.real_smul]
  ring

namespace Fields

variable [OK s] {g : Snap s o} (f : Fields g) {y : R3}

def defect (b : Bool) (y : R3) :=
  g.L b (f.mode b) y - g.α * g.σ b * f.W y 2

lemma defect_eq (hy : y ∈ g.patch) (b) :
    f.defect b y =
      g.α * (f.drift b y + g.slope b * fderiv ℝ (f.mode b) y (axis o 1)) +
      g.α * (g.slope b * face o * fderiv ℝ (f.mode b) y (axis o 0)) +
      g.α * g.σ b * ((curl f.J y 2 - f.W y 2 : ℝ) : ℂ) -
      g.width 2 * (f.V' 2 2 y : ℂ) := by
  rw [defect, Snap.L_eq, Complex.ofReal_sub]
  linear_combination f.along hy b

/-- Two scalar modes, each solving a first-order equation up to negligible
errors in the neighborhood with small variation in the slow coordinates. -/
theorem diagonal (h : g.Deep) (hy : y ∈ g.patch)
    (hl : ‖g.lower (y - g.x)‖ ≤ p.V ^ (-0.1 : ℝ)) (b) :
    ‖f.defect b y‖ ≤ g.α * p.V ^ (-0.0008 : ℝ) := by
  rw [f.defect_eq hy]
  payfund [h.2, f.cancel h hy hl b, f.along_tiny h hy b, f.curl_error hy,
    f.V'_bound hy 2 2, face_abs o]

end Fields

/-! ## Read out the velocity component -/

namespace Fields

variable [OK s] {g : Snap s o} (f : Fields g) {y : R3}

def comp (i) (y : R3) :=
  ((g.n / s.μ) * g.width i * f.V i y) • axis o i

lemma comp_eq (hy : y ∈ g.patch) (i) :
    f.comp i y = s.μ⁻¹ • (dot (axis o i) (f.u y) • axis o i) := by
  rw [f.dot_u hy, comp, smul_smul, div_eq_inv_mul, mul_assoc, mul_assoc, mul_assoc]

lemma u_eq (hy : y ∈ g.patch) :
    s.μ⁻¹ • f.u y = f.comp 0 y + f.comp 1 y + f.comp 2 y := by
  rw [comp_eq f hy, comp_eq f hy, comp_eq f hy, ← smul_add, ← smul_add, reconstruct]

lemma comp_bound (hy : y ∈ g.patch) (i) :
    ‖f.comp i y‖ ≤ (g.n / s.μ) * g.width i * p.D⁻¹ := by
  unfold comp
  payfund [f.V_bound hy i]

/-- Deep: recover normalized velocity from component V₀. -/
lemma recover (h : g.Deep) (hy : y ∈ g.patch) :
    ‖s.μ⁻¹ • f.u y - (g.n / s.μ * f.V 0 y) • qaxis o‖ ≤ p.V ^ (-0.2 : ℝ) := by
  have e : f.comp 0 y = (g.n / s.μ * f.V 0 y) • qaxis o := by
    rw [comp, Snap.width_zero, mul_one, axis_zero]
  rw [f.u_eq hy, ← e, add_assoc, add_sub_cancel_left]
  payfund [h.1, h.2, f.comp_bound hy 1, f.comp_bound hy 2, g.width_one]

lemma shallow (h : g.Shallow) (hy : y ∈ g.patch) :
    ‖s.μ⁻¹ • f.u y‖ ≤ p.V ^ (-0.007 : ℝ) := by
  rw [f.u_eq hy]
  unfold Snap.Shallow at h
  payfund [h, f.comp_bound hy 0, f.comp_bound hy 1, f.comp_bound hy 2]

end Fields

end VorticityPreparation.LayerGeneration.Purify.Amp

end

end OAI.MathematicalPhysics.NavierStokes
