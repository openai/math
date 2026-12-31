module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.DisplayGas
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCurvatureAssembly
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManConformalDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricEval

/-!
# Spherical curvature

Completes `DisplayAPI`. Compute at the center of a product chart, in the
physical metric `R⁻² m` where `m` is the product representative. In these
coordinates:

* The Ricci tensor is the source from `DisplayGas`.
* The Riemann tensor uses a canonical Weyl shape (`shape`), with amplitude
  `1 - A - C` after stripping the overall `R⁻²`. Thus if `1 - A = M R` we
  obtain smooth conformal extension of `R * Riemann` using `M`, with no loss
  of derivatives even when `R` vanishes.

These statements are then transferred to ambient coordinates by the frame.
For extension near the base point, we recenter.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open Coord _root_.Filter _root_.Matrix
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

namespace Bending
open scoped VRing

/-! ## Algebra of the two-jet -/

/- Elementary covectors. We write components in this basis. This lets us
calculate with *free* indices — no 256 case splits when checking an
identity — keeping component calculation fast. -/

def S : V 4 := ![1, 0, 0, 0]
def Y : V 4 := ![0, 1, 0, 0]
def X : V 4 := ![0, 0, 1, 0]
def Z : V 4 := ![0, 0, 0, 1]

def sphere : Mat 4 4 := vecMulVec X X + vecMulVec Z Z
def radial : Mat 4 4 := (2 : ℝ) • vecMulVec S S
def side (q : ℝ) : Mat 4 4 := q • radial - (vecMulVec S Y + vecMulVec Y S)
def m (q : ℝ) : Mat 4 4 := side q + sphere
def invM (q : ℝ) : Mat 4 4 := (-2*q) • vecMulVec Y Y + m 0

/-- Weyl shape from the two product factors. -/
def shape (q : ℝ) : T4 4 :=
  (2⁻¹ : ℝ) • (kulkarni (side q) (side q) + kulkarni sphere sphere - kulkarni (side q) sphere)

/-- Riemann, stripped of the overall metric scale. -/
def form (q w : ℝ) (T : Mat 4 4) :=
  w • shape q + (2⁻¹ : ℝ) • kulkarni (m q) T

def src (q D C U : ℝ) : Mat 4 4 :=
  let v := q • S - Y
  (2 * D) • vecMulVec v v + (U/4) • radial + C • (sphere - side q)

theorem trace_form (q w D C U : ℝ) :
    ricContract (invM q) (form q w (src q D C U)) = src q D C U := by
  ext j l
  rw [ricContract_apply]
  simp only [Fin.sum_univ_four]
  symm
  vring

/--
Raw inputs to the component calculation. Here `qs` = `∂s q`, etc.;
we never need to specify the values of `qss, qys, qsy` in `bend`.
We use the equations at `ν = 0` to get the remaining partial derivatives
(see `Sol`). `dg, ddg` below are derivatives after dividing by the metric
scale.
-/
structure Inputs where
  q : ℝ
  qs : ℝ
  k : ℝ
  l : ℝ
  P : ℝ
  D : ℝ
  C : ℝ
  U : ℝ
  qss : ℝ
  qys : ℝ
  qsy : ℝ

namespace Inputs

variable (a : Inputs)

def A := 2 * a.l * a.P
def w := 1 - a.A - a.C

/-- Differential with components given in the `∂s, ∂y` and
`∂s+q ∂y, ∂y` frames respectively. -/
def diff (s y : ℝ) := s • S + y • Y
def along (k y : ℝ) := diff (k - a.q*y) y

def dq := diff a.qs (-a.k)
def ddq (i : Fin 4) := diff (diff a.qss a.qys i)
                              (diff a.qsy (2 - 3*a.A - 3*a.C) i)
def dl := a.along (a.k*a.l - (1-2*a.A-a.C)/2) (a.l^2 - a.D)
def dP := a.along (-a.k*a.P - a.P^2 + a.U/4) ((1-2*a.A-a.C)/2)

/-- Log-derivative of the metric scale, `T = R⁻²`. -/
def e := (-2 : ℝ) • a.along a.P (-a.l)

def de (i : Fin 4) :=
  (-2 : ℝ) • diff (a.dP i - (a.dq i * -a.l + a.q * -a.dl i)) (-a.dl i)

def dg : DG 4 := fun j =>
  a.e j • m a.q + a.dq j • radial

def ddg : DDG 4 := fun i j =>
  a.e i • a.dg j +
    (a.de i j • m a.q + a.e j • a.dq i • radial +
      (a.ddq i j • radial - sphere i j • sphere))

/- Explicit components, to avoid expanding sums with the simplifier. -/

private def low (i j k : Fin 4) :=
  2⁻¹ * (a.dg j k i + a.dg k j i - a.dg i j k)

private theorem low_eq (i j k : Fin 4) : koszul a.dg i j k = a.low i j k :=
  koszul_apply ..

private def raised (i j k : Fin 4) :=
  let v := invM a.q
  v i 0 * a.low 0 j k + v i 1 * a.low 1 j k +
    v i 2 * a.low 2 j k + v i 3 * a.low 3 j k

private theorem raised_eq : christL (invM a.q) a.dg = a.raised := by
  funext i j k
  simp only [christL_apply, Fin.sum_univ_four, low_eq, raised]

theorem bend :
    riem2 a.ddg + riemPair (christL (invM a.q) a.dg) a.dg =
    form a.q a.w (src a.q a.D a.C a.U) := by
  rw [raised_eq]
  funext i j k l
  simp only [Pi.add_apply, riem2_apply, riemPair_apply, low_eq, Fin.sum_univ_four]
  symm
  vring

end Inputs

theorem m_base (q : ℝ) : m q = baseMat q := by vring

theorem m_inv (q : ℝ) : (m q)⁻¹ = invM q := by
  rw [m_base, inv_baseMat]
  vring

theorem src_eq (q D C U : ℝ) : src q D C U = Pulse.sourceMat q D C U := by vring

theorem Inputs.riem (a : Inputs) {T : ℝ} (hT : T ≠ 0) :
    riemExpr ((T • m a.q, T • a.dg), T • a.ddg) =
      T • form a.q a.w (src a.q a.D a.C a.U) := by
  simp only [riemExpr, christExpr, Coord.inv_smul, m_inv]
  rw [map_smul, map_smul, map_smul christL, _root_.smul_apply,
    map_smul (christL _), inv_smul_smul₀ hT, ← smul_add, a.bend]

theorem Inputs.ric (a : Inputs) {T : ℝ} (hT : T ≠ 0) :
    ricciExpr ((T • m a.q, T • a.dg), T • a.ddg) = src a.q a.D a.C a.U := by
  simp only [ricciExpr, a.riem hT, Coord.inv_smul, m_inv]
  rw [map_smul ricContract, _root_.smul_apply, map_smul, inv_smul_smul₀ hT, trace_form]

/-! ## Realizing the inputs as derivatives -/

variable {p : Pulse} {t : ℝ × ℝ} {x : V 4} {i : Fin 4}

open Inputs (diff along)

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure PD (x : V 4) (i : Fin 4) (f : V 4 → E) (v : E) : Prop where
  dif : DifferentiableAt ℝ f x
  eqn : pd i f x = v

namespace PD
variable {f g : V 4 → E} {a b : V 4 → ℝ} {y z : E} {u v : ℝ}

theorem set (h : PD x i f y) (e : y = z) : PD x i f z := e ▸ h

theorem add (h : PD x i f y) (k : PD x i g z) :
    PD x i (fun w => f w + g w) (y + z) :=
  ⟨h.dif.add k.dif, by rw [pd_fun_add h.dif k.dif, h.eqn, k.eqn]⟩

theorem sub (h : PD x i f y) (k : PD x i g z) :
    PD x i (fun w => f w - g w) (y - z) :=
  ⟨h.dif.sub k.dif, by rw [pd_fun_sub h.dif k.dif, h.eqn, k.eqn]⟩

theorem addR (h : PD x i f y) (z : E) : PD x i (fun w => f w + z) y :=
  ⟨h.dif.add_const z, by rw [pd_add_const, h.eqn]⟩

theorem addL (h : PD x i f y) (z : E) : PD x i (fun w => z + f w) y :=
  ⟨h.dif.const_add z, by rw [pd_const_add, h.eqn]⟩

theorem neg (h : PD x i f y) : PD x i (fun w => -f w) (-y) :=
  ⟨h.dif.neg, by rw [pd_fun_neg, h.eqn]⟩

theorem smul (h : PD x i a u) (k : PD x i f y) :
    PD x i (fun w => a w • f w) (u • f x + a x • y) :=
  ⟨h.dif.smul k.dif, by rw [pd_fun_smul h.dif k.dif, h.eqn, k.eqn]⟩

theorem smulR (h : PD x i a u) (y : E) : PD x i (fun w => a w • y) (u • y) :=
  ⟨h.dif.smul (differentiableAt_const _), by rw [pd_smul_const h.dif, h.eqn]⟩

theorem mul (h : PD x i a u) (k : PD x i b v) :
    PD x i (fun w => a w * b w) (u * b x + a x * v) := h.smul k

theorem mulL (h : PD x i a u) (z : ℝ) : PD x i (fun w => z * a w) (z * u) :=
  ⟨h.dif.const_mul z, by rw [pd_const_mul, h.eqn]⟩

theorem mulR (h : PD x i a u) (z : ℝ) : PD x i (fun w => a w * z) (u * z) := h.smulR z

theorem inv (h : PD x i a u) (ha : a x ≠ 0) :
    PD x i (fun w => (a w)⁻¹) (u * -((a x)^2)⁻¹) := by
  refine ⟨h.dif.inv ha, ?_⟩
  rw [pd_fun_comp (g := fun v => v⁻¹) (differentiableAt_inv ha) h.dif, fderiv_inv, h.eqn]
  rfl

theorem two (x i) : PD x i (fun w => w 2) (X i) :=
  ⟨differentiableAt_apply _ _, by rw [pd_proj]; fin_cases i <;> rfl⟩

theorem three (x i) : PD x i (fun w => w 3) (Z i) :=
  ⟨differentiableAt_apply _ _, by rw [pd_proj]; fin_cases i <;> rfl⟩

theorem df (h : PD x i a u) (k : PD x i b v) (j) :
    PD x i (fun w => diff (a w) (b w) j) (diff u v j) :=
  (h.mulR _).add (k.mulR _)

end PD
end

/-! ### Angular derivatives -/

def denom (x : V 4) := 1 + (4 : ℝ)⁻¹ * (x 2 * x 2 + x 3 * x 3)
def ang (x) := (denom x)⁻¹ * (denom x)⁻¹
def dang (i : Fin 4) (x : V 4) :=
  -(x 2 * X i + x 3 * Z i) * (ang x * (denom x)⁻¹)

theorem pd_i (x i) :
    PD x i (fun z => (denom z)⁻¹)
      ((x 2 * X i + x 3 * Z i)/2 * -((denom x)^2)⁻¹) := by
  have a := PD.two x i
  have b := PD.three x i
  have h : PD x i denom ((x 2 * X i + x 3 * Z i)/2) :=
    ((((a.mul a).add (b.mul b)).mulL _).addL _).set (by ring)
  exact h.inv (by unfold denom; simp only [← sq]; positivity)

theorem pd_ang (x i) : PD x i ang (dang i x) :=
  ((pd_i x i).mul (pd_i x i)).set (by unfold dang ang; ring)

theorem ang_eq (x) : ang x = SO.c (tail2 x) ^ 2 := by
  rw [SO.c_eq, dotProduct, Fin.sum_univ_two]
  change _ = (1 + (x 2 * x 2 + x 3 * x 3) / 4)⁻¹ ^ 2
  rw [div_eq_inv_mul, sq]
  rfl

theorem ang_center (t) : ang (center4 t) = 1 := by
  rw [ang_eq, tail2_center4, SO.c_zero, one_pow]

theorem dang_center (t i) : dang i (center4 t) = 0 := by
  rw [dang, show center4 t 2 = 0 from rfl, show center4 t 3 = 0 from rfl]
  simp

theorem pd_dang (t i j) : PD (center4 t) i (dang j) (-sphere i j) := by
  let x := center4 t
  refine ((((PD.two x i).mulR _).add ((PD.three x i).mulR _)).neg.mul
    ((pd_ang x i).mul (pd_i x i))).set ?_
  rw [ang_center, denom, show x 2 = 0 from rfl, show x 3 = 0 from rfl]
  simp only [zero_mul, add_zero, mul_zero, inv_one, mul_one, neg_zero]
  rfl

/-! ### Radial derivatives -/

def ds (f : ℝ × ℝ → ℝ) (t : ℝ × ℝ) := fderiv ℝ f t (1, 0)

theorem head_pd (x i) : PD x i head2 (S i, Y i) := by
  refine ⟨head2L.differentiableAt, ?_⟩
  change pd i head2L x = _
  rw [pd_clm]
  fin_cases i <;> rfl

theorem pd_rad (i) {f : ℝ × ℝ → ℝ} (h : DifferentiableAt ℝ f (head2 x)) :
    PD x i (f ∘ head2) (diff (ds f (head2 x)) (Pulse.dy f (head2 x)) i) := by
  refine ⟨h.comp x (head_pd x i).dif, ?_⟩
  rw [pd_comp h (head_pd x i).dif, (head_pd x i).eqn,
    show (S i, Y i) = (S i) • ((1, 0) : ℝ × ℝ) + Y i • (0, 1) by simp,
    map_add, map_smul, map_smul]
  change S i * _ + Y i * _ = ds f _ * S i + Pulse.dy f _ * Y i
  rw [_root_.mul_comm (S i), _root_.mul_comm (Y i)]
  rfl

theorem ds_from_K (p : Pulse) (f t) : ds f t = p.K f t - p.q t * Pulse.dy f t := by
  rw [ds, show (1, 0) = ((1, p.q t) : ℝ × ℝ) - p.q t • (0, 1) by simp, map_sub, map_smul]
  rfl

def data (p : Pulse) (x : V 4) : Inputs :=
  let t := head2 x
  ⟨p.q t, ds p.q t, p.k t, p.l t, p.P t, p.D t, p.C t, p.U t,
    ds (ds p.q) t, Pulse.dy (ds p.q) t, -ds p.k t⟩

structure Sol (p : Pulse) (t : ℝ × ℝ) : Prop where
  ne : p.R t ≠ 0
  q : ContDiffAt ℝ 2 p.q t
  k : ContDiffAt ℝ 2 p.k t
  r : ContDiffAt ℝ 2 p.R t
  eqns : ∀ᶠ s in 𝓝 t, p.Solves 0 s

namespace Sol

theorem eventually (h : Sol p t) : ∀ᶠ s in 𝓝 t, Sol p s := by
  filter_upwards [h.r.continuousAt.eventually_ne h.ne, h.q.eventually (by decide),
    h.k.eventually (by decide), h.r.eventually (by decide), h.eqns.eventually_nhds]
    with s n q k r e
  exact ⟨n, q, k, r, e⟩

theorem solves (h : Sol p t) : p.Solves 0 t := h.eqns.self_of_nhds

theorem dr (h : Sol p t) : DifferentiableAt ℝ p.R t :=
  h.r.differentiableAt (by decide)

theorem dq (h : Sol p t) : DifferentiableAt ℝ p.q t :=
  h.q.differentiableAt (by decide)

theorem ddr (h : Sol p t) : DifferentiableAt ℝ (fderiv ℝ p.R) t :=
  (h.r.fderiv_right (m := 1) (by decide)).differentiableAt_one

theorem dl (h : Sol p t) : DifferentiableAt ℝ p.l t := by
  have : DifferentiableAt ℝ (Pulse.dy p.R) t := h.ddr.clm_apply (differentiableAt_const _)
  refine (this.neg.mul (h.dr.inv h.ne)).congr_of_eventuallyEq ?_
  filter_upwards [h.eventually] with s h
  change _ = -Pulse.dy p.R s * (p.R s)⁻¹
  rw [← div_eq_mul_inv, h.solves.dy_R, neg_mul, neg_neg, mul_div_cancel_right₀ _ h.ne]

theorem dP (h : Sol p t) : DifferentiableAt ℝ p.P t := by
  have : DifferentiableAt ℝ (p.K p.R) t :=
    h.ddr.clm_apply ((differentiableAt_const _).prodMk h.dq)
  refine (this.mul (h.dr.inv h.ne)).congr_of_eventuallyEq ?_
  filter_upwards [h.eventually] with s h
  change _ = p.K p.R s * (p.R s)⁻¹
  rw [← div_eq_mul_inv, h.solves.K_R, sub_zero, mul_div_cancel_right₀ _ h.ne]

variable (h : Sol p (head2 x))
include h

theorem pd_q (i) : PD x i (p.q ∘ head2) ((data p x).dq i) := by
  refine (pd_rad i h.dq).set ?_
  rw [h.solves.dy_q]
  rfl

theorem pd_dq (i j) : PD x i (fun w => (data p w).dq j) ((data p x).ddq i j) := by
  have d : DifferentiableAt ℝ (ds p.q) (head2 x) :=
    ((h.q.fderiv_right (m := 1) (by decide)).differentiableAt_one).clm_apply (differentiableAt_const _)
  refine ((pd_rad i d).df (pd_rad i (h.k.differentiableAt (by decide))).neg j).set ?_
  rw [h.solves.dy_k]
  have r (a b c : ℝ) : -diff a (-2+3*b+3*c) i = diff (-a) (2-3*b-3*c) i := by
    change -(a * S i + _ * Y i) = -a * S i + _ * Y i
    ring
  rw [r]
  rfl

theorem pd_l (i) : PD x i (p.l ∘ head2) ((data p x).dl i) := by
  refine (pd_rad i h.dl).set ?_
  rw [ds_from_K p, h.solves.dy_l, h.solves.K_l]
  rfl

theorem pd_P (i) : PD x i (p.P ∘ head2) ((data p x).dP i) := by
  refine (pd_rad i h.dP).set ?_
  rw [ds_from_K p, h.solves.dy_P, h.solves.K_P]
  rfl

theorem pd_e (i j) : PD x i (fun w => (data p w).e j) ((data p x).de i j) :=
  (((h.pd_P i).sub ((h.pd_q i).mul (h.pd_l i).neg)).df (h.pd_l i).neg j).mulL _

end Sol

def scale (p : Pulse) (x : V 4) := (p.R (head2 x))⁻¹ * (p.R (head2 x))⁻¹

theorem Sol.pd_scale (h : Sol p (head2 x)) (i) :
    PD x i (scale p) (scale p x * (data p x).e i) := by
  have a := (pd_rad i h.dr).inv h.ne
  refine (a.mul a).set ?_
  rw [ds_from_K p, h.solves.dy_R, h.solves.K_R]
  simp only [scale, data, Inputs.e, along, diff, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Function.comp_apply]
  field_simp [h.ne]
  ring

/-! ### Putting the two-jet together -/

def prodMetric (p : Pulse) (x : V 4) :=
  p.q (head2 x) • radial + side 0 + ang x • sphere

def physical (p : Pulse) (x : V 4) := scale p x • prodMetric p x

def shapeD (p : Pulse) (x : V 4) (j : Fin 4) :=
  (data p x).dq j • radial + dang j x • sphere

def formD (p : Pulse) (x : V 4) (j : Fin 4) :=
  (data p x).e j • prodMetric p x + shapeD p x j

theorem prod_center (p : Pulse) (t) : prodMetric p (center4 t) = m (p.q t) := by
  simp [prodMetric, ang_center, m, side, sub_eq_add_neg]

theorem shapeD_center (p : Pulse) (t i) :
    shapeD p (center4 t) i = (data p (center4 t)).dq i • radial := by
  simp [shapeD, dang_center]

theorem formD_center (p : Pulse) (t i) :
    formD p (center4 t) i = (data p (center4 t)).dg i := by
  rw [formD, prod_center, shapeD_center]
  rfl

namespace Sol

theorem pd_prod (h : Sol p (head2 x)) (j) : PD x j (prodMetric p) (shapeD p x j) :=
  (((h.pd_q j).smulR radial).addR (side 0)).add ((pd_ang x j).smulR sphere)

theorem first (h : Sol p (head2 x)) (j) :
    pd j (physical p) x = scale p x • formD p x j := by
  unfold physical
  rw [((h.pd_scale j).smul (h.pd_prod j)).eqn, formD, smul_add, smul_smul]

theorem pd_shapeD (h : Sol p (head2 (center4 t))) (i j) :
    PD (center4 t) i (fun z => shapeD p z j)
      ((data p (center4 t)).ddq i j • radial - sphere i j • sphere) :=
  (((h.pd_dq i j).smulR _).add ((pd_dang t i j).smulR _)).set (by rw [neg_smul, sub_eq_add_neg])

theorem second (h : Sol p (head2 (center4 t))) (i j) :
    pd i (pd j (physical p)) (center4 t) =
      scale p (center4 t) • (data p (center4 t)).ddg i j := by
  have eq : pd j (physical p) =ᶠ[𝓝 (center4 t)] fun z => scale p z • formD p z j :=
    ((contDiff_head2 (k := 1)).continuous.continuousAt.eventually h.eventually).mono
      fun _ r => r.first j
  have a := ((h.pd_e i j).smul (h.pd_prod i)).add (h.pd_shapeD i j)
  rw [eq.pd_eq]
  unfold formD
  rw [((h.pd_scale i).smul a).eqn]
  rw [prod_center, shapeD_center, shapeD_center, mul_smul, ← smul_add]
  rfl

theorem jet (h : Sol p t) :
    jet2 (physical p) (center4 t) =
    let z := center4 t
    let a := data p z
    ((scale p z • m a.q, scale p z • a.dg), scale p z • a.ddg) := by
  have s : Sol p (head2 (center4 t)) := h
  refine Prod.ext (Prod.ext ?_ (funext fun i => ?_)) (funext fun i => funext fun j => s.second i j)
  · rw [jet2, physical, prod_center]
    rfl
  · change pd i _ _ = _
    rw [s.first, formD_center]
    rfl

variable (h : Sol p t)
include h

theorem nz : scale p (center4 t) ≠ 0 := mul_ne_zero (inv_ne_zero h.ne) (inv_ne_zero h.ne)

theorem riem (hg : IsMetricAt 2 (physical p) (center4 t)) :
    riemann (physical p) (center4 t) =
    scale p (center4 t) • form (p.q t) (1 - p.A t - p.C t) (p.source t) := by
  rw [hg.riemann_eq_expr, h.jet, Pulse.source_eq]
  exact ((data p (center4 t)).riem h.nz).trans (by rw [src_eq]; rfl)

theorem ric (hg : IsMetricAt 2 (physical p) (center4 t)) :
    ricci (physical p) (center4 t) = p.source t := by
  rw [hg.ricci_eq_expr, h.jet, Pulse.source_eq]
  exact ((data p (center4 t)).ric h.nz).trans (src_eq ..)

end Sol

/-! ## Returning from product coordinates -/

variable {P : Panel} {G : V 4 → Mat 4 4} {g : SO}

structure InFrame (p : Pulse) (P : Panel) (G : V 4 → Mat 4 4) (t : ℝ × ℝ) (g : SO) : Prop where
  regular : P.RegularAt 3 t g
  metric : IsMetricAt 2 G (P.atFrame t g)
  read : P.read G t g = ((p.R t)^2)⁻¹ • baseMat (p.q t)

namespace InFrame

theorem dif (h : InFrame p P G t g) :
    DifferentiableAt ℝ (Function.uncurry P.point) (t, SO.ang g) :=
  h.regular.smooth.differentiableAt (by decide)

theorem cong (h : InFrame p P G t g) {r : SO} (e : SO.ang g = SO.ang r) :
    InFrame p P G t r where
  regular := h.regular.congr (by decide) e
  metric := (Panel.atFrame_congr e ▸ h.metric)
  read := by rw [← Panel.read_rel e h.dif, h.read, smul_pull, pull_baseMat _ (SO.ortho_rel e)]

private theorem prod_form (q w : ℝ) :
    blocks (2*q) (-1) (-1) 0 (w • 1) = q • radial + side 0 + w • sphere := by vring

theorem map {z} (h : InFrame p P G (head2 z) (g * SO.r (tail2 z))) :
    pullback (P.map g) G z = physical p z := by
  rw [Panel.pullback_model h.dif h.read, prod_form, physical, prodMetric, ang_eq,
    scale, ← inv_pow, sq]

end InFrame

def Charts (p : Pulse) (P : Panel) (G : V 4 → Mat 4 4) (g : SO) (x : V 4) : Prop :=
  ∀ᶠ z in 𝓝 x, InFrame p P G (head2 z) (g * SO.r (tail2 z))

namespace Charts

/-- Recenter a panel description at a nearby stereographic point,
using frame invariance at all angular points. -/
theorem recenter (h : Charts p P G g x) :
    Charts p P G (g * SO.r (tail2 x)) (center4 (head2 x)) := by
  let r := g * SO.r (tail2 x)
  let c := center4 (head2 x)
  let u (v : V 4) := SO.param r (tail2 v)
  have uc : Continuous u :=
    (SO.contDiff_param (k := 1) r).continuous.comp ((contDiff_tail2 (k := 1)).continuous)
  have e : u c = SO.param g (tail2 x) := by
    unfold u c
    rw [tail2_center4, SO.param_zero]
    rfl
  have d : 1 + SO.ang g ⬝ᵥ u c ≠ 0 := e.symm ▸ (SO.one_add_dot_ang_param_pos g _).ne'
  let v (z : V 4) := pack4 (head2 z).1 (head2 z).2 (SO.proj g (u z))
  have dp := (SO.contDiffAt_proj (k := 1) g d).continuousAt.comp (uc.continuousAt (x := c))
  have ev : v c = x := by
    unfold v
    rw [e, SO.proj_param]
    unfold c
    rw [head2_center4, pack4_head2]
  have t : Tendsto v (𝓝 c) (𝓝 x) := by
    have ct : ContinuousAt v c :=
      (packCLE.continuous.continuousAt).comp
        ((contDiff_head2 (k := 1)).continuous.continuousAt.prodMk_nhds dp)
    exact ev ▸ ct.tendsto
  have k := (continuous_const.add (continuous_const.dotProduct uc)).continuousAt.eventually_ne d
  filter_upwards [t.eventually h, k] with z hz dz
  change InFrame _ _ _ (head2 z) (r * SO.r (tail2 z))
  refine hz.cong ?_
  unfold v
  rw [tail2_pack4]
  exact SO.param_proj g (x := u z) (SO.rad_ang _) dz

theorem eq (h : Charts p P G g x) : pullback (P.map g) G =ᶠ[𝓝 x] physical p :=
  Eventually.mono h fun _ hz => hz.map

variable (h : Charts p P G g (center4 t))
include h

theorem there : InFrame p P G t g := by simpa using mem_of_mem_nhds h

theorem ok : IsMetricAt 2 G (P.map g (center4 t)) := by
  rw [P.map_center4]
  exact h.there.metric

theorem physical_metric : IsMetricAt 2 (physical p) (center4 t) :=
  (h.ok.pullback h.there.regular.map h.there.regular.det).congr h.eq.symm

variable [CurvatureAPI]

theorem riemann_at (s : Sol p t) :
    pull4 (riemann G (P.atFrame t g)) (P.frame t g) =
    scale p (center4 t) • form (p.q t) (1 - p.A t - p.C t) (p.source t) := by
  have a := h.ok.riemann_pullback h.there.regular.map h.there.regular.det
  rw [riemann_congr h.eq, s.riem h.physical_metric, P.map_center4] at a
  exact a.symm

theorem ricci_at (s : Sol p t) :
    pull (ricci G (P.atFrame t g)) (P.frame t g) = p.source t := by
  have a := h.ok.ricci_pullback h.there.regular.map h.there.regular.det
  rw [ricci_congr h.eq, s.ric h.physical_metric, P.pullback_center4] at a
  exact a.symm

end Charts

end Bending

/-! ## Display of curvature -/

open Render.Gas Sphere.Path Bending

namespace Display.Screen
variable {p : Pulse} {t : ℝ × ℝ} {n : ℕ} {P : Panel} {G : V 4 → Mat 4 4}
    {Ω : V 4 → ℝ} {B : V 4 → V 3 → ℝ} {g : SO} {σ : ℝ} {F : V 4 → ℝ}
variable (d : Screen n P p G Ω B t g σ F)
include d

theorem metricAt : IsMetricAt 2 G (P.atFrame t g) where
  contDiffAt := d.metric.of_le d.two
  eventually_isSymm := by
    rw [← P.map_center4, ← d.diffeo.nhds, eventually_map]
    exact d.chart.mono fun _ h => h.2.1.sliced.isSymm
  det_ne := d.view.sliced.det_ne

theorem bridgeFrames :
    ∀ᶠ z in 𝓝 (center4 t), p.R (head2 z) ≠ 0 →
      InFrame p P (exposed G Ω) (head2 z) (g * SO.r (tail2 z)) := by
  have ha := d.reg.map.continuousAt.tendsto
  rw [P.map_center4] at ha
  have ht := ((contDiff_head2 (k := 1)).prodMk ((SO.contDiff_param g).comp
    contDiff_tail2)).continuous.tendsto (center4 t)
  simp only [Function.comp_apply, tail2_center4, SO.param_zero, head2_center4] at ht
  have s := d.reg.smooth.of_le (show 3 ≤ (n : ℕ∞ω)+1 from add_le_add_left d.two 1)
  filter_upwards [d.chart, ht.eventually (s.eventually (by decide)),
    ha.eventually (d.metricAt.eventually (by decide)),
    ha.eventually ((d.conformal.of_le d.two).eventually (by decide))]
    with z k v r u hz
  have e := k.2.1.expose k.1 hz
  have ne : Ω (P.map g z) ≠ 0 :=
    k.1.trans_ne (mul_ne_zero (sq_pos_iff.mp k.2.1.pos) hz)
  refine ⟨⟨v, e.det⟩, ?_, e.eqn⟩
  exact ⟨((u.inv ne).pow 2).smul r.contDiffAt,
    r.eventually_isSymm.mono fun _ h => h.smul _, e.sliced.det_ne⟩

theorem bridge :
    ∀ᶠ z in 𝓝 (center4 t), p.R (head2 z) ≠ 0 →
      Charts p P (exposed G Ω) g z := by
  have ce := d.radial.cd_R.of_le d.two
  filter_upwards [d.bridgeFrames.eventually_nhds,
    ((contDiff_head2 (k := 1)).continuous.tendsto (center4 t)).eventually
      (ce.eventually (by decide))]
    with z h r hz
  have u := r.continuousAt.eventually_ne hz
  exact (h.and (((contDiff_head2 (k := 1)).continuous.tendsto z).eventually u)).mono
    fun _ g => g.1 g.2

theorem physical [CurvatureAPI] (hr : p.R t ≠ 0) (hs : ∀ᶠ s in 𝓝 t, p.Solves 0 s) :
    Physical P p G Ω B t g := by
  have s : Sol p t :=
    ⟨hr, d.radial.cd_q.of_le d.two, d.radial.cd_k.of_le d.two, d.radial.cd_R.of_le d.two, hs⟩
  have c := d.bridge.self_of_nhds hr
  have r := c.ricci_at s
  rw [← d.tensor_eq hr, pull_eq_iff d.reg.det] at r
  refine ⟨r, ?_, fun _ hz => r.trans_ne (d.tensor_bright hr hz)⟩
  have sc : scalar (exposed G Ω) (P.atFrame t g) = 0 := by
    rw [Coord.scalar, Finset.sum_comm]
    have sym := c.there.metric.isSymm.inv
    rw [r, ← sym.eq]
    exact trace_tensor (d.expose hr).sliced _
  rw [einstein, sc, mul_zero, zero_smul, sub_zero, r]

end Display.Screen

/-! ## Regularization and conformal extension -/

namespace Bending

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {n : ℕ∞ω}
  {A B : E → Mat 4 4} {q w : E → ℝ} {r : E → T4 4}

theorem cd_kulkarni (a : ContDiffAt ℝ n A x) (b : ContDiffAt ℝ n B x) :
    ContDiffAt ℝ n (fun y => kulkarni (A y) (B y)) x := by
  refine contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
    contDiffAt_pi.mpr fun k => contDiffAt_pi.mpr fun l => ?_
  have a' := a.matrix_elem
  have b' := b.matrix_elem
  exact ((((a' i k).mul (b' j l)).add ((b' i k).mul (a' j l))).sub
    ((a' i l).mul (b' j k))).sub ((b' i l).mul (a' j k))

theorem cd_form (a : ContDiffAt ℝ n q x) (b : ContDiffAt ℝ n w x)
    (c : ContDiffAt ℝ n A x) :
    ContDiffAt ℝ n (fun y => form (q y) (w y) (A y)) x := by
  have s : ContDiffAt ℝ n (fun y => side (q y)) x :=
    (a.smul contDiffAt_const).sub contDiffAt_const
  have half : ContDiffAt ℝ n (fun _ => (2⁻¹ : ℝ)) x := contDiffAt_const
  have h : ContDiffAt ℝ n (fun y => shape (q y)) x :=
    half.smul (((cd_kulkarni s s).add contDiffAt_const).sub
      (cd_kulkarni s contDiffAt_const))
  exact (b.smul h).add (half.smul (cd_kulkarni (s.add contDiffAt_const) c))

theorem cd_pull4 (a : ContDiffAt ℝ n r x) (b : ContDiffAt ℝ n A x) :
    ContDiffAt ℝ n (fun y => pull4 (r y) (A y)) x := by
  refine contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
    contDiffAt_pi.mpr fun k => contDiffAt_pi.mpr fun l => ?_
  simp only [pull4, eval4]
  refine ContDiffAt.sum fun i' _ => .sum fun j' _ => .sum fun k' _ => .sum fun l' _ => ?_
  have r' := contDiffAt_pi.mp (contDiffAt_pi.mp (contDiffAt_pi.mp (contDiffAt_pi.mp
    a i') j') k') l'
  have b' := b.matrix_elem
  exact (((r'.mul (b' i' i)).mul (b' j' j)).mul (b' k' k)).mul (b' l' l)

end

theorem smul_pull4 (s : ℝ) (R : T4 4) (A : Mat 4 4) :
    s • pull4 R A = pull4 (s • R) A := by
  funext i j k l
  simp only [Pi.smul_apply, pull4, eval4, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem form_smul (q w s : ℝ) (A : Mat 4 4) :
    s • form q w A = form q (s*w) (s • A) := by
  have h : s • kulkarni (m q) A = kulkarni (m q) (s • A) := by
    funext i j k l
    simp only [Pi.smul_apply, kulkarni, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [form, form, smul_add, smul_smul, smul_comm s (2⁻¹ : ℝ), h]

/-- Formula for `R • Riemann` in the product frame. -/
def regularized (p : Pulse) (M : ℝ × ℝ → ℝ) (t : ℝ × ℝ) :=
  form (p.q t) (M t - p.R t * p.μ 1 t) (p.R t • p.rawSource t)

theorem cd_regularized {n : ℕ} {p : Pulse} {t} {M : ℝ × ℝ → ℝ}
    (h : p.BaseRegular n t) (c : ContDiffAt ℝ n M t) :
    ContDiffAt ℝ n (regularized p M) t :=
  cd_form h.cd_q (c.sub (h.cd_R.mul (h.cd_μ 1))) (h.cd_R.smul h.cd_rawSource)

theorem Charts.regularized_at [CurvatureAPI] {p P G g t} {M : ℝ × ℝ → ℝ}
    (h : Charts p P G g (center4 t)) (s : Sol p t) (m : 1 - M t * p.R t = p.A t) :
    pull4 (regularized p M t) (P.frame t g)⁻¹ = p.R t • riemann G (P.atFrame t g) := by
  have r : pull4 (p.R t • riemann G (P.atFrame t g)) (P.frame t g) = regularized p M t := by
    rw [← smul_pull4, h.riemann_at s, smul_smul, form_smul, regularized, ← m,
      Pulse.source, smul_smul, Pulse.C, scale, head2_center4]
    congr 1
    · field_simp [s.ne]
      ring
    · congr 1
      field_simp [s.ne]
  rw [← r, ← pull4_mul, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.there.regular.det), pull4_one]

end Bending

namespace Display.Screen

variable [CurvatureAPI]
variable {p : Pulse} {t : ℝ × ℝ} {n : ℕ} {P : Panel} {G : V 4 → Mat 4 4}
    {Ω : V 4 → ℝ} {B : V 4 → V 3 → ℝ} {g : SO} {σ : ℝ} {F : V 4 → ℝ}
variable (d : Screen n P p G Ω B t g σ F)
include d

omit [CurvatureAPI] in
private theorem solving (hh : ∀ᶠ u in 𝓝 t, p.R u ≠ 0 → p.Solves 0 u) :
    ∀ᶠ u in 𝓝 t, p.R u ≠ 0 → Sol p u := by
  filter_upwards [hh.eventually_nhds, (d.radial.cd_q.of_le d.two).eventually (by decide),
    (d.radial.cd_k.of_le d.two).eventually (by decide),
    (d.radial.cd_R.of_le d.two).eventually (by decide)] with u h a b c ne
  exact ⟨ne, a, b, c, (h.and (c.continuousAt.eventually_ne ne)).mono fun _ h => h.1 h.2⟩

theorem extension {M : ℝ × ℝ → ℝ} (m : ContDiffAt ℝ n M t)
    (hh : ∀ᶠ u in 𝓝 t, p.R u ≠ 0 → p.Solves 0 u ∧ 1 - M u * p.R u = p.A u) :
    ∃ D, ContDiffAt ℝ n D (P.atFrame t g) ∧
      ∀ᶠ x in 𝓝 (P.atFrame t g), Ω x ≠ 0 → D x = Ω x • riemann (exposed G Ω) x := by
  let E (z) := F z • pull4 (regularized p M (head2 z)) (field P g z)⁻¹
  have cd : ContDiffAt ℝ n E (center4 t) :=
    d.cdFactor.smul (cd_pull4
      (ContDiffAt.comp (center4 t) (cd_regularized d.radial m) contDiff_head2.contDiffAt)
      ((cd_field d.reg).matrix_inv (by rw [field_center]; exact d.reg.det)))
  rw [← P.map_center4]
  obtain ⟨f, cf, inv, _⟩ := d.diffeo.inverse
  refine ⟨E ∘ f, ContDiffAt.comp _ (inv.self_of_nhds.symm ▸ cd) cf, ?_⟩
  rw [← d.diffeo.nhds, eventually_map]
  have s := d.solving (hh.mono fun _ a b => (a b).1)
  have c := (contDiff_head2 (k := 1)).continuous.tendsto (center4 t)
  filter_upwards [d.bridge, d.chart, inv, c.eventually s, c.eventually hh]
    with z graph hz ef sol mass ne
  rw [hz.1] at ne
  have nr := right_ne_zero_of_mul ne
  rw [Function.comp_apply, ef, hz.1, mul_smul]
  exact congrArg (F z • ·)
    ((graph nr).recenter.regularized_at (sol nr) (mass nr).2)

end Display.Screen

theorem makeDisplayAPI [CurvatureAPI] : DisplayAPI where
  facts h := by obtain ⟨_, _, s⟩ := h.screen; exact s.facts
  physical h := by obtain ⟨_, _, s⟩ := h.screen; exact s.physical
  extension h := by obtain ⟨_, _, s⟩ := h.screen; exact s.extension

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Sphere.makeDisplayAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere
