module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gravity
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Average
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Flat reduction at the center

For the argument of V.C6 used at SB Xb, the radial method needs a seed
at the center. In a cone about the negative-time axis the background
is constant and vacuum. We solve the forced linearized Einstein equation
there using the retarded wave inverse; in PRS (I.C) we also use time
reversal to handle the second (positive-time) center. This file gives:

* the harmonic-gauge computation for `gravLin` at such a metric;
* a proof of the Kirchhoff formula and compatibility with divergence and scaling;
* divergence calculations we'll use to extend conserved sources.

Indices refer to the Cartesian spacetime coordinates of `Cyl`, not
to a panel. We use ordinary partial derivatives and physical densities.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Linear.Density

set_option autoImplicit false

public section

noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter _root_.Matrix EAlg WJ Render
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

local notation "T" => V 4
local notation "G" => Ten ℝ

/-- Cartesian wave operator for speed `c`, with sign chosen for Kirchhoff's formula. -/
@[expose] def box {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (u : T → E) (x : T) : E :=
  pd 0 (pd 0 u) x - c ^ 2 • ∑ i : Fin 3, pd i.succ (pd i.succ u) x

/-- Flat divergence on tensors in dual coordinates. -/
@[expose] def dv (s : T → G) (x : T) : T :=
  ∑ i, q i *ᵥ pd i s x

/-- Background on a cone at the center. -/
@[expose] def mink (a c : ℝ) : G :=
  ten (diagonal (Fin.cons (-a ^ 2) fun _ => a ^ 2 / c ^ 2))

/-- Conversion from the variable satisfying componentwise wave equations. -/
@[expose] def unbar (a c : ℝ) : G →L[ℝ] G :=
  a ^ 2 • matCL _ _ (dewitt (mink a c))⁻¹

theorem mat_mink (a c : ℝ) :
    mat (mink a c) = diagonal (Fin.cons (-a ^ 2) fun _ => a ^ 2 / c ^ 2) :=
  mat_ten_of_isSymm (isSymm_diagonal _)

private def weights (a c : ℝ) : T :=
  Fin.cons (-(a ^ 2)⁻¹) fun _ => c ^ 2 / a ^ 2

section

variable {a c : ℝ}

private theorem mink_weights (ha : a ≠ 0) (hc : c ≠ 0) :
    mat (mink a c) * diagonal (weights a c) = 1 := by
  rw [mat_mink, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  cases i using Fin.cases <;> simp only [weights, Fin.cons_zero, Fin.cons_succ] <;>
    field_simp

theorem mink_det (ha : a ≠ 0) (hc : c ≠ 0) : (mat (mink a c)).det ≠ 0 :=
  det_ne_zero_of_right_inverse (mink_weights ha hc)

/-! ## Harmonic gauge calculation -/

/-- At a constant background the lower-order terms disappear by scaling. -/
theorem fderiv_ein_flat {g : G} (hg : (mat g).det ≠ 0) (w : Jet2 G) :
    fderiv ℝ (ein 0) ((g, 0), 0) w = -(∑ i, ∑ j, einA g i j *ᵥ w.2 i j) := by
  let z : Jet2 G := ((g, 0), 0)
  let L := fderiv ℝ (ein 0) z
  have hd : DifferentiableAt ℝ (ein 0) z :=
    (ein_cd (x := z) (lam := fun _ => 0) (n := 1) contDiffAt_const contDiffAt_id hg).differentiableAt
      one_ne_zero
  have low : L (w.1, 0) = 0 := by
    -- Factor t² on this line.
    let j (t : ℝ) : Jet2 G := ((g + t • w.1.1, w.1.2), 0)
    have hj (t : ℝ) : z + t • (w.1, 0) = scaleJet2 t (j t) :=
      Prod.ext (Prod.ext rfl (zero_add _))
        (by change 0 + t • 0 = t ^ 2 • 0; rw [zero_add, smul_zero, smul_zero])
    have cd : ContDiffAt ℝ 1 j 0 :=
      ((contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)).prodMk
        contDiffAt_const).prodMk contDiffAt_const
    have det : (mat (j 0).1.1).det ≠ 0 := by simpa only [j, zero_smul, add_zero]
    have h := (ein_cd (lam := fun _ => 0) contDiffAt_const cd det).differentiableAt one_ne_zero
    have d : HasDerivAt (fun t : ℝ => ein 0 (z + t • (w.1, 0))) (L (w.1, 0)) 0 :=
      hd.hasFDerivAt.hasLineDerivAt _
    simp_rw [hj, ein_scale_zero] at d
    have d2 : HasDerivAt (fun t : ℝ => t ^ 2) 0 0 := by simpa using hasDerivAt_pow 2 (0 : ℝ)
    simpa using d.unique (d2.smul h.hasDerivAt)
  calc
    _ = L (0, w.2) := by
      have e : w = (w.1, 0) + (0, w.2) := Prod.ext (add_zero _).symm (zero_add _).symm
      change L w = _
      conv_lhs => rw [e, map_add, low, zero_add]
    _ = _ := fderiv_ein_hess 0 z hg w.2

private theorem lorenz_sum {g : G} (hg : (mat g).det ≠ 0) (v : Ix → G)
    (hd : ∑ i, q i *ᵥ dewitt g *ᵥ v i = 0) :
    ∑ i, lorenz g (Pi.single i 1) *ᵥ v i = 0 := by
  have eq (i) : q i * dewitt g =
      (2⁻¹ * dvol g) • ((mat g)⁻¹ * lorenz g (Pi.single i 1)) := by
    rw [q, Matrix.smul_mul, transpose_symGauge_dewitt, smul_smul]
  simp_rw [mulVec_mulVec, eq, smul_mulVec, ← mulVec_mulVec] at hd
  rw [← Finset.smul_sum, ← mulVec_sum] at hd
  replace hd := (smul_eq_zero.mp hd).resolve_left
    (mul_ne_zero (inv_ne_zero two_ne_zero) (dvol_pos hg).ne')
  exact (mv_inv hg _).symm.trans (by rw [hd, mulVec_zero])

private theorem einA_sum {g : G} (hg : (mat g).det ≠ 0) (w : Hess G)
    (hd : ∀ j, ∑ i, q i *ᵥ dewitt g *ᵥ w i j = 0) :
    ∑ i, ∑ j, einA g i j *ᵥ w i j =
      ∑ i, ∑ j, (mat g)⁻¹ i j • (dewitt g *ᵥ w i j) := by
  simp only [einA, sub_mulVec, smul_mulVec, Finset.sum_sub_distrib]
  suffices ∀ j, ∑ i, (dewitt g * symGauge (Pi.single j 1) * lorenz g (Pi.single i 1)) *ᵥ
      w i j = 0 by rw [sub_eq_self, Finset.sum_comm]; exact Finset.sum_eq_zero fun j _ => this j
  intro j
  have h := lorenz_sum hg _ (hd j)
  simp_rw [← mulVec_mulVec, ← mulVec_sum, h, mulVec_zero]

variable {x : T} {u : T → G}

theorem pd_dv (hu : ContDiffAt ℝ 2 u x) (j) :
    pd j (dv u) x = ∑ i, q i *ᵥ hess u x i j := by
  have hd (i) := (hu.pd (m := 1) i le_rfl).differentiableAt one_ne_zero
  let l i := matCL _ _ (q i)
  change pd j (fun y => ∑ i, l i (pd i u y)) x = _
  rw [pd_fun_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [pd_clm_comp (l i) (hd i), pd_comm hu]
    rfl
  · exact fun i _ => (l i).differentiableAt.comp x (hd i)

theorem dewitt_unbar (ha : a ≠ 0) (hc : c ≠ 0) (v : G) :
    dewitt (mink a c) *ᵥ unbar a c v = a ^ 2 • v := by
  change _ *ᵥ (a ^ 2 • ((dewitt (mink a c))⁻¹ *ᵥ v)) = _
  rw [mulVec_smul, mv_inv (dewitt_det (mink_det ha hc))]

private theorem flat_flux (ha : a ≠ 0) (hc : c ≠ 0)
    (hu : ContDiffAt ℝ 2 u x) (hd : dv u =ᶠ[𝓝 x] 0) :
    -(∑ i, ∑ j, einA (mink a c) i j *ᵥ unbar a c (hess u x i j)) = box c u x := by
  rw [einA_sum (mink_det ha hc) (w := fun i j => unbar a c (hess u x i j))]
  swap
  · intro j
    simp_rw [dewitt_unbar ha hc, mulVec_smul]
    rw [← Finset.smul_sum, ← pd_dv hu, hd.pd_eq, pd_zero, smul_zero]
  rw [Matrix.inv_eq_right_inv (mink_weights ha hc)]
  simp only [dewitt_unbar ha hc, diagonal_apply, ite_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  rw [Fin.sum_univ_succ]
  simp only [weights, Fin.cons_zero, Fin.cons_succ, smul_smul,
    neg_mul, inv_mul_cancel₀ (pow_ne_zero 2 ha), div_mul_cancel₀ _ (pow_ne_zero 2 ha)]
  rw [neg_one_smul, neg_add, neg_neg, ← Finset.smul_sum]
  rfl

theorem j1_flat {g : T → G} {v : G} (hg : g =ᶠ[𝓝 x] fun _ => v) :
    j1 g x = (v, 0) := by
  rw [j1_congr hg]
  exact Prod.ext rfl (funext fun i => pd_const (x := x) (i := i) v)

/-- Forced linearized Einstein equation via a divergence-free wave solution. -/
theorem gravLin_flat (ha : a ≠ 0) (hc : c ≠ 0) (hx : x ≠ 0)
    {g h : Tensor}
    (hg : g =ᶠ[𝓝 x] fun _ => mink a c) (hh : h =ᶠ[𝓝 x] fun y => unbar a c (u y))
    (hu : ContDiffAt ℝ 2 u x) (hd : dv u =ᶠ[𝓝 x] 0) :
    gravLin g h x = rad x ^ 2 • box c u x := by
  have he : hess g x = 0 := by
    rw [hess_congr hg]
    exact funext fun i => funext fun j => pds_const (l := [i,j]) (x := x) (by simp) _
  have gj : rj2 g x = ((mink a c, 0), 0) := by
    simp only [rj2, scaleJet2, scaleJet1, j2, j1_flat hg, he, smul_zero]
  have hj (i j) : (rj2 h x).2 i j = rad x ^ 2 • unbar a c (hess u x i j) := by
    change rad x ^ 2 • hess h x i j = _
    rw [hess_congr hh]
    exact congrArg (rad x ^ 2 • ·)
      (pds_clm_comp (l := [i,j]) (unbar a c) (show ContDiffAt ℝ _ u x from hu))
  rw [gravLin, Cyl.puncture, indicator_of_mem (show x ∈ ({0} : Set T)ᶜ from hx)]
  rw [gj, fderiv_ein_flat (mink_det ha hc)]
  simp_rw [hj, mulVec_smul, ← Finset.smul_sum, ← smul_neg, flat_flux ha hc hu hd]

/-! ## Extensions via divergence correction

For a tensor `s` define

`s' = s - x ⊗ v - v ⊗ x + w (x ⊗ x)`.

Then (writing `E` for the Euler derivative `x ⋅ ∂`)

`dv s' = dv s - (5 + E)v + [(5 + E)w - div v] x`.

In the applications, working in a single temporal mode reduces inversion
of `(5 + E)` on either source to scalar complex multiplication.
-/

@[expose] def dv1 (v : T → T) (x : T) : ℝ :=
  ∑ i, pd i v x i

@[expose] def outer : T →L[ℝ] T →L[ℝ] G :=
  let L : T →ₗ[ℝ] T →ₗ[ℝ] Mat 4 4 := vecMulVecBilin ℝ ℝ
  let sym := L + L.flip
  LinearMap.toContinuousLinearMap <| LinearMap.toContinuousLinearMap.toLinearMap.comp
    (sym.compr₂ dualTen.toLinearMap)

theorem q_outer (i) (x v : T) :
    q i *ᵥ outer x v = x i • v + v i • x := by
  funext j
  rw [q_mulVec]
  change dualMat (dualTen (vecMulVec x v + vecMulVec v x)) i j = _
  rw [dualMat_dualTen_of_isSymm]
  · rfl
  · rw [Matrix.IsSymm, transpose_add, transpose_vecMulVec, transpose_vecMulVec, add_comm]

@[expose] def outer2 (x : T) : G := (2⁻¹ : ℝ) • outer x x

theorem q_outer2 (i) (x : T) :
    q i *ᵥ outer2 x = x i • x := by
  rw [outer2, mulVec_smul, q_outer, ← two_smul ℝ, inv_smul_smul₀ two_ne_zero]

variable {v : T → T}

theorem dv_outer (hv : DifferentiableAt ℝ v x) :
    dv (fun y => outer y (v y)) x =
      ((5 : ℝ) • v x + fderiv ℝ v x x) + dv1 v x • x := by
  have e (i) : pd i (fun y => outer y (v y)) x =
      outer (Pi.single i 1) (v x) + outer x (pd i v x) := by
    simpa only [pd_id, id_eq] using pd_bilinear (i := i) outer differentiableAt_id hv
  simp only [dv, e, mulVec_add, q_outer, Pi.single_eq_same, one_smul, Finset.sum_add_distrib,
    dv1, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← fderiv_apply_eq_sum_pd, ← Finset.sum_smul]
  simp_rw [← Pi.single_smul, smul_eq_mul, mul_one, Finset.univ_sum_single]
  module

theorem contDiff_outer2 {m : ℕ∞ω} : ContDiff ℝ m outer2 :=
  (outer.contDiff.clm_apply contDiff_id).const_smul _

theorem dv_const_smul (r : ℝ) (u : T → G) (x : T) :
    dv (fun y => r • u y) x = r • dv u x := by
  simp only [dv, pd_fun_const_smul, mulVec_smul, ← Finset.smul_sum]

theorem dv_outer2 (x : T) : dv outer2 x = (5 : ℝ) • x := by
  change dv (fun y => (2⁻¹ : ℝ) • outer y (id y)) x = _
  rw [dv_const_smul, dv_outer differentiableAt_id]
  simp only [id_eq, fderiv_id, ContinuousLinearMap.id_apply, dv1, pd_id, Pi.single_eq_same,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_ofNat]
  module

theorem dv_outer2_smul {w : T → ℝ} (hw : DifferentiableAt ℝ w x) :
    dv (fun y => w y • outer2 y) x = (5 * w x + fderiv ℝ w x x) • x := by
  have hd := (contDiff_outer2 (m := 1)).differentiable one_ne_zero x
  simp only [dv, pd_fun_smul hw hd, mulVec_add, mulVec_smul, q_outer2, smul_smul,
    Finset.sum_add_distrib]
  rw [← Finset.sum_smul, ← Finset.smul_sum, ← dv, dv_outer2]
  simp_rw [_root_.mul_comm _ (x _), ← smul_eq_mul (x _), ← fderiv_apply_eq_sum_pd]
  module

/-- Divergence correction. -/
@[expose] def patch (u : T → G) (v : T → T) (w : T → ℝ) (x : T) : G :=
  u x - outer x (v x) + w x • outer2 x

variable {w : T → ℝ}

theorem dv_patch (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x)
    (hw : DifferentiableAt ℝ w x) :
    dv (patch u v w) x =
      dv u x - ((5 : ℝ) • v x + fderiv ℝ v x x) +
        (5 * w x + fderiv ℝ w x x - dv1 v x) • x := by
  have hv' := outer.differentiableAt.clm_apply hv
  have hw' : DifferentiableAt ℝ (fun y => w y • outer2 y) x :=
    hw.smul ((contDiff_outer2 (m := 1)).differentiable one_ne_zero x)
  unfold patch
  simp only [dv, pd_fun_add (hu.fun_sub hv') hw', pd_fun_sub hu hv', mulVec_add,
    mulVec_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [← dv, ← dv, ← dv, dv_outer hv, dv_outer2_smul hw, sub_smul]
  abel

end

/-! ## Kirchhoff formula

We give a direct proof via angular averaging; no general theory of wave
propagators or function spaces is needed. The source is on the half-space
`t < 0` and supported on the cone `|space| ≤ -ct/2`, where `c` is wave
speed, so only finite lengths of the past light cones matter. The same
code also allows the other orientation.

Write `n` for the last spatial vector of a rotating orthonormal
frame (also regarded as a spacetime vector), `e` the time vector,
`l = c n - e`, `m = c n + e`. The derivative in radius of

`f(x + r l) + r D_m f(x + r l)`

is `-r box(f)` at that point plus angular terms of average zero.
Integration therefore recovers `f` from `box(f)`. Since the formula
commutes with differentiation, we get the desired right inverse.
-/

namespace Retarded

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Wave speed with choice of time orientation (sign +1 for retarded solve). -/
structure RaySpeed where
  val : ℝ
  pos : 0 < val
  sign : ℝ
  unit : sign = 1 ∨ sign = -1

variable {a : ℝ} {c : RaySpeed} {x : T}

private def e (c : RaySpeed) : T := c.sign • Pi.single 0 1

private def spatial : V 3 →L[ℝ] T :=
  LinearMap.toContinuousLinearMap {
    toFun := tx 0
    map_add' x y := by simpa using tx_add 0 0 x y
    map_smul' a x := by simpa using tx_smul 0 x a
  }

private def ray (c : RaySpeed) (n : V 3) : T := c.val • spatial n - e c

private def conormal (c : RaySpeed) (n : V 3) : T := c.val • spatial n + e c

private def point (c : RaySpeed) (x : T) (r : ℝ) (n : V 3) : T := x + r • ray c n

private def flux (c : RaySpeed) (f : T → E) (x : T) (r : ℝ) (n : V 3) : E :=
  f (point c x r n) + r • fderiv ℝ f (point c x r n) (conormal c n)

/-- Rotation error with a single tangent direction. It is the derivative
of the directional derivative along rotation of the frame. -/
private def mismatch (c : RaySpeed) (f : T → E) (x : T) (r : ℝ) (n v : V 3) : E :=
  (r * c.val) • fderiv ℝ (fderiv ℝ f) (point c x r n) (spatial v) (spatial v) -
    fderiv ℝ f (point c x r n) (spatial n)

variable {r : ℝ} {n v : V 3} {f : T → E}

private theorem trace_cols (H : T →L[ℝ] T →L[ℝ] E) (g : Mat 3 3) (hg : g * gᵀ = 1) :
    ∑ i, H (spatial (g.col i)) (spatial (g.col i)) =
      ∑ i : Fin 3, H (Pi.single i.succ 1) (Pi.single i.succ 1) := by
  have eq (i) : g.col i = ∑ j, g j i • Pi.single j 1 := by
    change _ = ∑ j, g.col i j • Pi.single j 1
    simp_rw [← Pi.single_smul, smul_eq_mul, mul_one, Finset.univ_sum_single]
  have es (i) : spatial (Pi.single i 1) = Pi.single i.succ 1 := tx_single_succ ..
  simp_rw [eq, map_sum, map_smul, es]
  simp_rw [_root_.sum_apply, _root_.smul_apply, Finset.smul_sum,
    smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  have he (k) : ∑ i, g j i * g k i = if j = k then 1 else 0 :=
    (congrArg (fun a => a j k) hg).trans (one_apply ..)
  simp only [← Finset.sum_smul, he, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

private theorem flux' (hf : ContDiffAt ℝ 2 f (point c x r n)) :
    HasDerivAt (fun t => flux c f x t n)
      (let y := point c x r n
       fderiv ℝ f y (ray c n) +
        (r • fderiv ℝ (fderiv ℝ f) y (ray c n) (conormal c n) + fderiv ℝ f y (conormal c n)))
      r := by
  have dp : HasDerivAt (fun t => point c x t n) (ray c n) r := by
    simpa only [one_smul] using! (((hasDerivAt_id' r).smul_const (ray c n)).const_add x)
  have d := (hf.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt _ dp
  have d' := ((hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
    |>.comp_hasDerivAt _ dp
  have t := d'.clm_apply (hasDerivAt_const _ (conormal c n))
  simpa only [Function.comp_apply, one_smul, map_zero, add_zero] using!
    d.add ((hasDerivAt_id' r).smul t)

private theorem flux_deriv (g : Mat 3 3) (hg : g * gᵀ = 1)
    (hf : ContDiffAt ℝ 2 f (point c x r (g.col 2))) :
    HasDerivAt (fun t => flux c f x t (g.col 2))
      (-(r • box c.val f (point c x r (g.col 2))) -
        c.val • (mismatch c f x r (g.col 2) (g.col 0) +
          mismatch c f x r (g.col 2) (g.col 1))) r := by
  convert flux' hf using 1
  simp_rw [mismatch, box, pd_pd_eq hf]
  rw [← trace_cols _ g hg, Fin.sum_univ_three]
  simp only [ray, conormal, e, map_add, map_sub, map_smul, _root_.sub_apply, _root_.smul_apply]
  rw [hf.isSymmSndFDerivAt (by simp) (spatial (g.col 2)) (Pi.single 0 1)]
  have hc : c.sign * c.sign = 1 := by rcases c.unit with h | h <;> simp [h]
  rw [smul_sub c.sign, smul_smul c.sign c.sign, hc]
  module

private theorem mismatch_deriv {n v : ℝ → V 3}
    (hn : HasDerivAt n (v 0) 0) (hv : HasDerivAt v (- n 0) 0)
    (hf : ContDiffAt ℝ 2 f (point c x r (n 0))) :
    HasDerivAt (fun t => fderiv ℝ f (point c x r (n t)) (spatial (v t)))
      (mismatch c f x r (n 0) (v 0)) 0 := by
  have dp : HasDerivAt (fun t => point c x r (n t)) (r • (c.val • spatial (v 0))) 0 :=
    (((spatial.hasFDerivAt.comp_hasDerivAt _ hn).const_smul c.val).sub_const (e c)).const_smul r
      |>.const_add x
  have d := ((hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
    |>.comp_hasDerivAt _ dp
  have t := d.clm_apply (spatial.hasFDerivAt.comp_hasDerivAt _ hv)
  simpa only [Function.comp_apply, map_neg, map_smul, _root_.smul_apply, smul_smul,
    mismatch, sub_eq_add_neg] using t

/-! ### Geometry -/

/-- Axial time measured positively on the half-space. -/
@[expose] def RaySpeed.axial (c : RaySpeed) (x : T) : ℝ := -c.sign * x 0

theorem RaySpeed.axial_smul (c : RaySpeed) (a : ℝ) (x : T) :
    c.axial (a • x) = a * c.axial x := mul_left_comm ..

theorem RaySpeed.cd_axial {k : ℕ∞ω} (c : RaySpeed) :
    ContDiff ℝ k c.axial :=
  contDiff_const.mul (contDiff_apply ℝ ℝ _)

theorem RaySpeed.continuous_axial (c : RaySpeed) : Continuous c.axial :=
  (c.cd_axial (k := 0)).continuous

/-- Past half-space (or its time reversal). -/
@[expose] def past (c : RaySpeed) : Set T := {x | 0 < c.axial x}

/-- Exterior of the supporting cone. -/
@[expose] def outerZone (c : RaySpeed) : Set T :=
  {x | c.val / 2 * c.axial x < rad (sp x)}

def stop (c : RaySpeed) (x : T) : ℝ := 2 * rad (sp x) / c.val + 2 * c.axial x

theorem isOpen_past : IsOpen (past c) := isOpen_lt continuous_const c.continuous_axial

theorem isOpen_outerZone : IsOpen (outerZone c) :=
  isOpen_lt (continuous_const.mul c.continuous_axial) (continuous_rad.comp (spCLM 3).continuous)

theorem continuous_stop : Continuous (stop c) :=
  ((continuous_const.mul (continuous_rad.comp (spCLM 3).continuous)).div_const _).add
    (continuous_const.mul c.continuous_axial)

theorem stop_pos (hx : x ∈ past c) : 0 < stop c x := by
  have hx' : 0 < c.axial x := hx
  have := c.pos
  have := rad_nonneg (sp x)
  unfold stop
  positivity

theorem past_ne (hx : x ∈ past c) : x ≠ 0 := by
  rintro rfl; simp [past, RaySpeed.axial] at hx

theorem past_smul (ha : 0 < a) (hx : x ∈ past c) : a • x ∈ past c := by
  change 0 < c.axial _
  rw [c.axial_smul]
  exact mul_pos ha hx

theorem stop_smul (ha : 0 < a) (x : T) : stop c (a • x) = a * stop c x := by
  rw [stop, sp_smul, rad_smul, abs_of_pos ha, c.axial_smul, stop]
  ring

private theorem point_time (c : RaySpeed) (x : T) (r : ℝ) (n : V 3) :
    c.axial (point c x r n) = c.axial x + r := by
  change -c.sign * (x 0 + r * (c.val * tx 0 n 0 - e c 0)) = _
  rw [tx_zero, e, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, RaySpeed.axial]
  rcases c.unit with h | h <;> rw [h] <;> ring

private theorem point_past (hx : x ∈ past c) (hr : 0 ≤ r) : point c x r n ∈ past c := by
  change 0 < c.axial _
  rw [point_time]
  exact add_pos_of_pos_of_nonneg hx hr

private theorem point_out (hx : x ∈ past c) (hr : stop c x ≤ r) (hn : rad n = 1) :
    point c x r n ∈ outerZone c := by
  have sp' : sp (point c x r n) = sp x + (r * c.val) • n := by
    change sp (x + r • (c.val • tx 0 n - e c)) = _
    rw [sp_add, sp_smul, sp_sub, sp_smul, sp_tx, e, sp_smul, sp_single_zero,
      smul_zero, sub_zero, smul_smul]
  have hr' := (stop_pos hx).trans_le hr
  have h := rad_add_le (-(sp x)) (sp (point c x r n))
  have hrc := mul_pos hr' c.pos
  rw [show -sp x + sp (point c x r n) = (r * c.val) • n by rw [sp', neg_add_cancel_left],
    rad_neg, rad_smul, abs_of_pos hrc, hn, mul_one] at h
  change c.val / 2 * c.axial (point c x r n) < rad _
  rw [point_time]
  rw [stop, ← le_sub_iff_add_le, div_le_iff₀ c.pos] at hr
  linarith only [h, hr, mul_pos c.pos (show 0 < c.axial x from hx)]

structure Forcing (c : RaySpeed) (k : ℕ) (f : T → E) : Prop where
  cd : ∀ ⦃x⦄, x ∈ past c → ContDiffAt ℝ k f x
  outside : ∀ ⦃x⦄, x ∈ past c → x ∈ outerZone c → f x = 0

variable {k : ℕ}

namespace Forcing

theorem of_le (hf : Forcing c k f) {j : ℕ} (h : j ≤ k) : Forcing c j f :=
  ⟨fun _ hx => (hf.cd hx).of_le (Nat.cast_le.mpr h), hf.outside⟩

theorem germ_zero (hf : Forcing c k f) (hx : x ∈ past c) (ho : x ∈ outerZone c) :
    f =ᶠ[𝓝 x] 0 := by
  filter_upwards [isOpen_past.mem_nhds hx, isOpen_outerZone.mem_nhds ho] with y hy hyo
  exact hf.outside hy hyo

theorem partials (hf : Forcing c (k+1) f) (i) : Forcing c k (pd i f) where
  cd _ hx := (hf.cd hx).pd _ (by rw [Nat.cast_add, Nat.cast_one])
  outside _ hx ho := by rw [(hf.germ_zero hx ho).pd_eq, pd_zero]

end Forcing

open MeasureTheory Measure
open scoped FrameHaar

/-! ### Passing differentiation through the two integrals -/

section Parameter
variable {P Z ι : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [TopologicalSpace ι] [T2Space ι]
  [MeasurableSpace ι] [OpensMeasurableSpace ι]
  {μ : Measure ι} [IsFiniteMeasureOnCompacts μ] {K : Set ι} {z : ι → Z}

private theorem cd_pass {p : P} {H : P × Z → E}
    (hK : IsCompact K) (hz : Continuous z)
    (h : ∀ i ∈ K, ContDiffAt ℝ k H (p, z i)) :
    ContDiffAt ℝ k (fun q => ∫ i in K, H (q, z i) ∂μ) p := by
  obtain ⟨s, hs, hp, hf⟩ := Fam.of_joint hK hz h
  convert hf.contDiffAt_av (μ := μ) hK (continuousOn_const (c := 1)) hs hp using 1
  ext q
  simp only [avField, avg, one_smul]

private theorem deriv_pass [CompleteSpace E] {t : ℝ} {H : ℝ × Z → E} {d : ι → E}
    (hK : IsCompact K) (hz : Continuous z)
    (h : ∀ i ∈ K, ContDiffAt ℝ 1 H (t, z i))
    (hd : ∀ i ∈ K, HasDerivAt (fun q => H (q, z i)) (d i) t) :
    IntegrableOn d K μ ∧
      HasDerivAt (fun q => ∫ i in K, H (q, z i) ∂μ) (∫ i in K, d i ∂μ) t := by
  let f i q := H (q, z i)
  obtain ⟨s, hs, ht, hf⟩ := Fam.of_joint (m := 1) hK hz h
  have h1 : Fam 1 K s f := hf
  let L : (ℝ →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E 1
  have hc := (h1.D (n := 0) (by simp)).cont ht
  have e : EqOn d (fun i => L (fderiv ℝ (f i) t)) K := by
    intro i hi
    exact (hd i hi).deriv.symm
  refine ⟨((L.continuous.comp_continuousOn hc).congr e).integrableOn_compact hK, ?_⟩
  rw [setIntegral_congr_fun hK.measurableSet e, L.integral_comp_comm (hc.integrableOn_compact hK)]
  convert (h1.hasFDerivAt_av (μ := μ) hK (continuousOn_const (c := 1)) hs ht).hasDerivAt using 1
  · ext q
    simp only [avField, avg, one_smul, f]
  · simp only [avField, avg, one_smul]
    rfl

private theorem pd_pass [CompleteSpace E] {H : T × Z → E}
    (hK : IsCompact K) (hz : Continuous z)
    (h : ∀ i ∈ K, ContDiffAt ℝ 1 H (x, z i)) (j) :
    pd j (fun y => ∫ i in K, H (y, z i) ∂μ) x =
      ∫ i in K, pd j (fun y => H (y, z i)) x ∂μ := by
  let f i y := H (y, z i)
  obtain ⟨s, hs, hx, hf⟩ := Fam.of_joint (m := 1) hK hz h
  have h1 : Fam 1 K s f := hf
  have ha := h1.hasFDerivAt_av (μ := μ) hK (continuousOn_const (c := 1)) hs hx
  have hc := (h1.D (n := 0) (by simp)).cont hx
  have e : (fun y => ∫ i in K, H (y, z i) ∂μ) = avField μ K (fun _ => 1) f := by
    ext y
    simp only [avField, avg, one_smul, f]
  rw [e, pd, ha.fderiv]
  simp only [avField, avg, one_smul]
  exact ((ContinuousLinearMap.apply ℝ E (Pi.single j 1 : T)).integral_comp_comm
    (hc.integrableOn_compact hK)).symm

end Parameter

/-- Haar probability, right-invariant. -/
private def sphere : Measure SO := (haarMeasure ⊤).inv

private local instance sphere_inv : sphere.IsMulRightInvariant := by
  unfold sphere
  infer_instance

private local instance sphere_probability : IsProbabilityMeasure sphere where
  measure_univ := by
    rw [sphere, Measure.inv_apply]
    exact haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts SO))

private def shell (c : RaySpeed) (f : T → E) (x : T) (r : ℝ) : E :=
  r • ∫ g in univ, f (point c x r (SO.ang g)) ∂sphere

/-- Solution operator for forcing on `past`, supported away from `outerZone`. -/
def solve (c : RaySpeed) (f : T → E) (x : T) : E :=
  ∫ r in Icc 0 (stop c x), shell c f x r

private theorem cd_point (c : RaySpeed) {m : ℕ∞ω} :
    ContDiff ℝ m (fun p : (T × ℝ) × V 3 => point c p.1.1 p.1.2 p.2) :=
  contDiff_fst.fst.add (contDiff_fst.snd.smul (((contDiff_const (c := c.val)).smul
    (spatial.contDiff.comp contDiff_snd)).sub (contDiff_const (c := e c))))

/-- Regularity of the integrand on any past ray. -/
private theorem shell_cd (hf : ∀ y ∈ past c, ContDiffAt ℝ k f y)
    (hx : x ∈ past c) (hr : 0 ≤ r) :
    ContDiffAt ℝ k (Function.uncurry (shell c f)) (x, r) :=
  contDiffAt_snd.smul (cd_pass
    (H := fun z : (T × ℝ) × V 3 => f (point c z.1.1 z.1.2 z.2))
    isCompact_univ SO.continuous_ang fun _ _ =>
      ContDiffAt.comp (f := fun z : (T × ℝ) × V 3 => point c z.1.1 z.1.2 z.2)
        _ (hf _ (point_past hx hr)) (cd_point c).contDiffAt)

private theorem shell_cont (hf : ∀ y ∈ past c, ContDiffAt ℝ k f y)
    (hx : x ∈ past c) :
    ContinuousOn (shell c f x) (Ici 0) :=
  fun _ hr => ((shell_cd hf hx hr).continuousAt.comp
    (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt

private theorem solve_eq (hf : Forcing c k f) (hx : x ∈ past c)
    {R : ℝ} (hR : stop c x ≤ R) :
    solve c f x = ∫ r in Icc 0 R, shell c f x r := by
  symm
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc
    (Icc_subset_Icc_right hR) fun r hr => ?_
  have h : stop c x ≤ r := le_of_not_ge fun hr' => hr.2 ⟨hr.1.1, hr'⟩
  have hf0 (g : SO) : f (point c x r (SO.ang g)) = 0 :=
    hf.outside (point_past hx hr.1.1) (point_out hx h (SO.rad_ang g))
  simp only [shell, hf0, integral_zero, smul_zero]

private theorem solve_germ (hf : Forcing c k f) (hx : x ∈ past c)
    {R : ℝ} (hR : stop c x < R) :
    solve c f =ᶠ[𝓝 x] fun y => ∫ r in Icc 0 R, shell c f y r := by
  filter_upwards [isOpen_past.mem_nhds hx,
      continuous_stop.continuousAt.eventually (ge_mem_nhds hR)] with y hy hyR
  exact solve_eq hf hy hyR

theorem solve_cd (hf : Forcing c k f) (hx : x ∈ past c) :
    ContDiffAt ℝ k (solve c f) x :=
  (cd_pass (H := Function.uncurry (shell c f)) isCompact_Icc continuous_id
    (fun _ hr => shell_cd hf.cd hx hr.1)).congr_of_eventuallyEq
    (solve_germ hf hx (lt_add_one _))

theorem solve_pd [CompleteSpace E] (hf : Forcing c 1 f) (hx : x ∈ past c) (j) :
    pd j (solve c f) x = solve c (pd j f) x := by
  have hR := lt_add_one (stop c x)
  rw [(solve_germ hf hx hR).pd_eq, solve_eq (hf.partials j) hx hR.le]
  refine (pd_pass (H := Function.uncurry (shell c f)) isCompact_Icc continuous_id
    (fun _ hr => shell_cd hf.cd hx hr.1) j).trans ?_
  refine setIntegral_congr_fun measurableSet_Icc fun r hr => ?_
  change pd j (fun y => shell c f y r) x = _
  unfold shell
  rw [pd_fun_const_smul]
  have h : ∀ g ∈ univ, ContDiffAt ℝ 1 (fun z : T × V 3 => f (point c z.1 r z.2)) (x, SO.ang g) :=
    fun g _ => ContDiffAt.comp (f := fun z : T × V 3 => point c z.1 r z.2)
      (x, SO.ang g) (hf.cd (point_past hx hr.1))
      ((cd_point c).comp_contDiffAt (f := fun z : T × V 3 => ((z.1,r), z.2)) _
        ((contDiffAt_fst.prodMk contDiffAt_const).prodMk contDiffAt_snd))
  congr 1
  refine (pd_pass isCompact_univ SO.continuous_ang h j).trans ?_
  simp only [pd, point, fderiv_comp_add_right]

private theorem point_cts (hf : ∀ y ∈ past c, ContDiffAt ℝ k f y)
    (hx : x ∈ past c) (hr : 0 ≤ r) :
    Continuous (fun g : SO => f (point c x r (SO.ang g))) := by
  have hp := ((cd_point c (m := 0)).continuous.comp
    ((continuous_const (y := (x,r))).prodMk SO.continuous_ang))
  exact continuous_iff_continuousAt.mpr fun g =>
    ((hf (point c x r (SO.ang g)) (point_past hx hr)).continuousAt.comp
      (f := fun g => point c x r (SO.ang g)) hp.continuousAt :)

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem solve_map [CompleteSpace E] [CompleteSpace F]
    (L : E →L[ℝ] F) {h : T → F} (hf : ∀ y ∈ past c, ContDiffAt ℝ k f y)
    (he : ∀ y ∈ past c, L (f y) = h y) (hx : x ∈ past c) :
    L (solve c f x) = solve c h x := by
  have hs := (shell_cont (c := c) hf hx).mono
    (show Icc 0 (stop c x) ⊆ _ from Icc_subset_Ici_self)
  rw [solve, solve, ← L.integral_comp_comm (hs.integrableOn_compact isCompact_Icc)]
  refine setIntegral_congr_fun measurableSet_Icc fun r hr => ?_
  have hp := point_cts (c := c) hf hx hr.1
  rw [shell, shell, map_smul,
    ← L.integral_comp_comm (hp.continuousOn.integrableOn_compact isCompact_univ)]
  simp only [he _ (point_past hx hr.1)]

private theorem solve_mix [CompleteSpace E] [CompleteSpace F]
    (f : Fin 4 → T → E) (L : (Fin 4 → E) →L[ℝ] F) {h : T → F}
    (hf : ∀ i, Forcing c 0 (f i))
    (he : ∀ y ∈ past c, L (fun i => f i y) = h y) (hx : x ∈ past c) :
    L (fun i => solve c (f i) x) = solve c h x := by
  have hcd (y) (hy : y ∈ past c) : ContDiffAt ℝ ((0:ℕ):ℕ∞ω) (fun y i => f i y) y :=
    contDiffAt_pi.mpr fun i => (hf i).cd hy
  rw [← solve_map L hcd he hx]
  congr 1
  ext i
  exact (solve_map (ContinuousLinearMap.proj i) hcd (fun _ _ => rfl) hx).symm

theorem solve_dv_zero {u : T → G} (hu : Forcing c 1 u)
    (hd : ∀ x ∈ past c, dv u x = 0) (hx : x ∈ past c) :
    dv (solve c u) x = 0 := by
  let L : (Ix → G) →L[ℝ] T :=
    ∑ i, (matCL _ _ (q i)).comp (ContinuousLinearMap.proj i)
  have hL (v) : L v = ∑ i, q i *ᵥ v i := by
    simp only [L, _root_.sum_apply]
    rfl
  have he (y) (hy : y ∈ past c) : L (fun i => pd i u y) = 0 := by
    rw [hL]; exact hd _ hy
  have hh := solve_mix (c := c) _ L hu.partials he hx
  rw [hL] at hh
  rw [dv]
  simp_rw [solve_pd hu hx, hh]
  simp [solve, shell]

private def boxL (c : RaySpeed) : (Ix → E) →L[ℝ] E :=
  ContinuousLinearMap.proj 0 - c.val ^ 2 •
    ∑ i : Fin 3, ContinuousLinearMap.proj i.succ

private theorem boxL_eq (f : T → E) (x : T) :
    boxL c (fun i => pd i (pd i f) x) = box c.val f x := by
  simp only [boxL, _root_.sub_apply, _root_.smul_apply, _root_.sum_apply]
  rfl

private theorem box_cd (hf : Forcing c 2 f) (x) (hx : x ∈ past c) :
    ContDiffAt ℝ ((0:ℕ):ℕ∞ω) (box c.val f) x := by
  rw [← show (fun x => boxL c (fun i => pd i (pd i f) x)) = box c.val f
    from funext (boxL_eq f)]
  exact (boxL c).contDiff.comp_contDiffAt
    (f := fun x i => pd i (pd i f) x) x (contDiffAt_pi.mpr
      fun i => ((hf.partials i).partials i).cd hx)

variable [CompleteSpace E]

private theorem box_solve (hf : Forcing c 2 f) (hx : x ∈ past c) :
    box c.val (solve c f) x = solve c (box c.val f) x := by
  have he (i) : pd i (pd i (solve c f)) x = solve c (pd i (pd i f)) x := by
    have hh : pd i (solve c f) =ᶠ[𝓝 x] solve c (pd i f) := by
      filter_upwards [isOpen_past.mem_nhds hx] with y hy
      exact solve_pd (hf.of_le (by decide)) hy i
    rw [hh.pd_eq, solve_pd (hf.partials i) hx]
  simp_rw [← boxL_eq (solve c f), he]
  exact solve_mix _ _ (fun i => (hf.partials i).partials i) (fun y _ => boxL_eq f y) hx

omit [CompleteSpace E] in
theorem solve_scale (ha : 0 < a) (hx : x ∈ past c) :
    solve c f (a • x) = solve c (fun y => a ^ 2 • f (a • y)) x := by
  have hp (r) (n) : a • point c x r n = point c (a • x) (a * r) n := by
    rw [point, smul_add, smul_smul, point]
  have hs (r) :
      shell c (fun y => a ^ 2 • f (a • y)) x r =
        a • shell c f (a • x) (a * r) := by
    simp_rw [shell, hp, integral_smul]
    module
  rw [solve, solve, stop_smul ha]
  simp_rw [hs]
  nth_rw 1 [← mul_zero a]
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le
      (mul_le_mul_of_nonneg_left (stop_pos hx).le ha.le),
    ← intervalIntegral.smul_integral_comp_mul_left,
    intervalIntegral.integral_of_le (stop_pos hx).le, integral_smul, integral_Icc_eq_integral_Ioc]

/-! ### Angular cancellation -/

private def swivel (i : Fin 2) (t : ℝ) : SO := SO.r (t • Pi.single i 1)

private theorem swivel_zero (i : Fin 2) : swivel i 0 = 1 := by simp [swivel]

private theorem swivel_ang (i : Fin 2) (g : SO) :
    HasDerivAt (fun t => SO.ang (g * swivel i t)) (g.1.col i.castSucc) 0 := by
  have d := (SO.contDiff_param (k := 1) g).differentiable one_ne_zero
    ((0 : ℝ) • Pi.single i 1)
  have d' := d.hasFDerivAt.comp_hasDerivAt _
    ((hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single i 1))
  rw [SO.fderiv_param, zero_smul, SO.c_zero, one_smul, one_smul, SO.r_zero, mul_one,
    mulVec_single_one] at d'
  exact d'

private theorem swivel_col (i : Fin 2) (g : SO) :
    HasDerivAt (fun t => (g * swivel i t).1.col i.castSucc) (-SO.ang g) 0 := by
  let v : V 2 := Pi.single i 1
  let w (t : ℝ) := SO.c (t • v) • SO.mirVec ((2⁻¹ : ℝ) • (t • v))
  have fml (t : ℝ) :
      (g * swivel i t).1.col i.castSucc = g.1 *ᵥ (Fin.snoc v 0 - t • w t) := by
    rw [← SO.up_col, ← mulVec_single_one, SO.up_mul, ← mulVec_mulVec,
      swivel, SO.up_r, SO.mir_mulVec]
    simp only [w, SO.mirVec, sph.dot_snoc, mul_zero, add_zero, dotProduct_single_one,
      Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    rw [smul_smul t, SO.c, show ∀ s : ℝ, t * (s / 2) = s * (2⁻¹ * t) from fun _ => by ring]
  have du : DifferentiableAt ℝ (fun t : ℝ => t • v) 0 :=
    ((hasDerivAt_id' (0 : ℝ)).smul_const v).differentiableAt
  have dw : DifferentiableAt ℝ w 0 :=
    (((SO.contDiff_c (k := 1)).differentiable one_ne_zero _).comp _ du).smul
      (((SO.contDiff_mirVec (k := 1)).differentiable one_ne_zero _).comp _ (du.const_smul (2⁻¹ : ℝ)))
  have w0 : w 0 = Pi.single 2 1 := by
    simp only [w, zero_smul, SO.c_zero, one_smul, smul_zero]
    ext i; fin_cases i <;> rfl
  have d := ((hasDerivAt_id' (0 : ℝ)).smul dw.hasDerivAt).const_sub (Fin.snoc v 0)
  simp only [zero_smul, w0, one_smul, zero_add] at d
  have d' := (matCL _ _ g.1).hasFDerivAt.comp_hasDerivAt _ d
  simp_rw [fml]
  rw [SO.ang, ← mulVec_single_one, ← mulVec_neg]
  exact d'

private theorem mismatch_zero (hx : x ∈ past c) (hf : Forcing c 2 f) (hr : 0 ≤ r) (i : Fin 2) :
    let d := fun g : SO => mismatch c f x r (SO.ang g) (g.1.col i.castSucc)
    IntegrableOn d univ sphere ∧ (∫ g in univ, d g ∂sphere) = 0 := by
  intro d
  let F (g : Mat 3 3) :=
    fderiv ℝ f (point c x r (g.col 2)) (spatial (g.col i.castSucc))
  let G' (p : ℝ × Mat 3 3) := p.2 * (swivel i p.1).1
  have cd (g : SO) : ContDiffAt ℝ 1 (F ∘ G') (0, g.1) := by
    have hg : ContDiffAt ℝ 1 G' (0, g.1) :=
      contDiffAt_snd.matrix_mul
        (SO.contDiff_r.comp_contDiffAt (f := fun p : ℝ × Mat 3 3 => p.1 • Pi.single i 1)
          (0, g.1) (contDiffAt_fst.smul (contDiffAt_const (c := (Pi.single i 1 : V 2)))))
    have col (j) : ContDiffAt ℝ 1 (fun p => (G' p).col j) (0, g.1) :=
      contDiffAt_pi.mpr fun k => contDiffAt_matrix.mp hg k j
    have hp : ContDiffAt ℝ 1 (fun p => point c x r ((G' p).col 2)) (0, g.1) :=
      (cd_point c).comp_contDiffAt (f := fun p => ((x,r), (G' p).col 2))
        (0, g.1) ((contDiffAt_const (c := (x,r))).prodMk (col 2))
    have hf' : ContDiffAt ℝ 1 (fun p => fderiv ℝ f (point c x r ((G' p).col 2))) (0, g.1) :=
      ContDiffAt.comp (f := fun p => point c x r ((G' p).col 2))
        (0, g.1) ((hf.cd (point_past hx hr)).fderiv_right le_rfl) hp
    exact hf'.clm_apply (spatial.contDiff.comp_contDiffAt _ (col i.castSucc))
  have hd (g : SO) : HasDerivAt (fun t => (F ∘ G') (t,g.1)) (d g) 0 := by
    let n' t := SO.ang (g * swivel i t)
    let v' t := (g * swivel i t).1.col i.castSucc
    have n0 : n' 0 = SO.ang g := by simp [n', swivel_zero]
    have v0 : v' 0 = g.1.col i.castSucc := by simp [v', swivel_zero]
    have hn : HasDerivAt n' (v' 0) 0 := v0.symm ▸ swivel_ang i g
    have hv : HasDerivAt v' (-n' 0) 0 := n0.symm ▸ swivel_col i g
    have h := mismatch_deriv (c := c) hn hv (hf.cd (point_past hx hr))
    rw [n0, v0] at h
    exact h
  obtain ⟨hi, ha⟩ := deriv_pass (μ := sphere) isCompact_univ continuous_subtype_val
    (fun g _ => cd g) (fun g _ => hd g)
  refine ⟨hi, ?_⟩
  have he (t) :
      (∫ g : SO in univ, (F ∘ G') (t,g.1) ∂sphere) = ∫ g : SO, F g.1 ∂sphere := by
    rw [setIntegral_univ]
    exact integral_mul_right_eq_self (μ := sphere) (fun g => F g.1) (swivel i t)
  simp_rw [he] at ha
  exact ha.unique (hasDerivAt_const ..)

private def meanFlux (c : RaySpeed) (f : T → E) (x : T) (r : ℝ) : E :=
  ∫ g in univ, flux c f x r (SO.ang g) ∂sphere

private theorem meanFlux_deriv (hx : x ∈ past c) (hf : Forcing c 2 f) (hr : 0 ≤ r) :
    HasDerivAt (meanFlux c f x) (-shell c (box c.val f) x r) r := by
  have hcd (g : SO) :
      ContDiffAt ℝ 1 (fun z : ℝ × V 3 => flux c f x z.1 z.2) (r, SO.ang g) := by
    have p : ContDiffAt ℝ 1 (fun z : ℝ × V 3 => point c x z.1 z.2) (r, SO.ang g) :=
      (cd_point c).comp_contDiffAt (f := fun z => ((x,z.1), z.2)) (r, SO.ang g)
        (((contDiffAt_const (c := x)).prodMk contDiffAt_fst).prodMk contDiffAt_snd)
    have h := hf.cd (point_past (c := c) (n := SO.ang g) hx hr)
    have h1 := (h.of_le (m := 1) (by decide)).comp
      (f := fun z : ℝ × V 3 => point c x z.1 z.2) (r, SO.ang g) p
    have h2 := (h.fderiv_right (m := 1) le_rfl).comp
      (f := fun z : ℝ × V 3 => point c x z.1 z.2) (r, SO.ang g) p
    have h3 : ContDiffAt ℝ 1 (fun z : ℝ × V 3 => conormal c z.2) (r, SO.ang g) :=
      ((contDiffAt_const (c := c.val)).smul (spatial.contDiff.comp_contDiffAt _
        contDiffAt_snd)).add (contDiffAt_const (c := e c))
    exact h1.add (contDiffAt_fst.smul (h2.clm_apply h3))
  let d (i : Fin 2) (g : SO) := mismatch c f x r (SO.ang g) (g.1.col i.castSucc)
  let b (g : SO) := box c.val f (point c x r (SO.ang g))
  have hd (g : SO) : HasDerivAt (fun t => flux c f x t (SO.ang g))
      (-(r • b g) - c.val • (d 0 g + d 1 g)) r :=
    flux_deriv g.1 (SO.mul_transpose g) (hf.cd (point_past hx hr))
  have hm (i) : IntegrableOn (d i) univ sphere ∧ (∫ g in univ, d i g ∂sphere) = 0 :=
    mismatch_zero hx hf hr i
  have hb : IntegrableOn b univ sphere :=
    (point_cts (box_cd hf) hx hr).continuousOn.integrableOn_compact isCompact_univ
  have ha := (deriv_pass (μ := sphere) isCompact_univ SO.continuous_ang
    (fun g _ => hcd g) (fun g _ => hd g)).2
  rw [integral_sub, integral_neg, integral_smul, integral_smul,
    integral_add (hm _).1 (hm _).1, (hm _).2, (hm _).2, add_zero,
    smul_zero, sub_zero] at ha
  · exact ha
  · exact (hb.integrable.smul r).neg
  · exact ((hm 0).1.integrable.add (hm 1).1).smul c.val

theorem solve_eqn (hf : Forcing c 2 f) (hx : x ∈ past c) :
    box c.val (solve c f) x = f x := by
  rw [box_solve hf hx]
  have h0 : meanFlux c f x 0 = f x := by
    simp [meanFlux, flux, point]
  have hs := (stop_pos hx).le
  have he : meanFlux c f x (stop c x) = 0 := by
    have h (g) : flux c f x (stop c x) (SO.ang g) = 0 := by
      have hz := hf.germ_zero (point_past hx hs) (point_out hx le_rfl (SO.rad_ang g))
      rw [flux, hz.eq_of_nhds, hz.fderiv_eq]
      simp
    simp only [meanFlux, h, integral_zero]
  have hd (r) (hr : r ∈ uIcc 0 (stop c x)) : HasDerivAt (meanFlux c f x)
      (-shell c (box c.val f) x r) r := by
    rw [uIcc_of_le hs] at hr
    exact meanFlux_deriv hx hf hr.1
  have hi : ContinuousOn (shell c (box c.val f) x) (uIcc 0 (stop c x)) := by
    rw [uIcc_of_le hs]
    exact (shell_cont (box_cd hf) hx).mono Icc_subset_Ici_self
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi.neg.intervalIntegrable
  rw [intervalIntegral.integral_neg, he, h0, zero_sub, neg_inj,
    intervalIntegral.integral_of_le hs, ← integral_Icc_eq_integral_Ioc] at h
  exact h

/-! ## Homogeneous cutoff to a narrower cone

One on `|space| < .35 c t`, zero outside `|space| < .36 c t` (using axial time).
-/

@[expose] def cone (c : RaySpeed) (r : ℝ) : Set T :=
  {x | rad (sp x) < r * (c.val * c.axial x)}

theorem cone_past {r : ℝ} (hr : 0 ≤ r) (hx : x ∈ cone c r) : x ∈ past c :=
  pos_of_mul_pos_right (pos_of_mul_pos_right ((rad_nonneg _).trans_lt hx) hr) c.pos.le

open Classical in
def hood (c : RaySpeed) (x : T) : ℝ :=
  if x ∈ past c then
    Real.smoothTransition ((0.36^2 - rad (sp x)^2 / (c.val * c.axial x)^2) /
      (0.36^2 - 0.35^2))
  else 0

theorem hood_one (hx : x ∈ cone c 0.35) : hood c x = 1 := by
  have hp := cone_past (by norm_num) hx
  have hq : 0 < c.val * c.axial x := mul_pos c.pos hp
  rw [hood, ite_eq_left hp]
  apply Real.smoothTransition.one_of_one_le
  rw [le_div_iff₀ (by norm_num), one_mul, sub_le_sub_iff_left, div_le_iff₀ (by positivity),
    ← mul_pow]
  exact pow_le_pow_left₀ (rad_nonneg _) hx.le 2

theorem hood_zero (hx : x ∉ cone c 0.36) : hood c x = 0 := by
  by_cases hp : x ∈ past c
  · have hq : 0 < c.val * c.axial x := mul_pos c.pos hp
    rw [hood, ite_eq_left hp]
    apply Real.smoothTransition.zero_of_nonpos
    rw [div_le_iff₀ (by norm_num), zero_mul, sub_nonpos, le_div_iff₀ (by positivity),
      ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (le_of_not_gt hx) 2
  · rw [hood, ite_eq_right hp]

theorem hood_outer (hx : x ∈ outerZone c) : hood c x = 0 := by
  apply hood_zero
  intro he
  have hp := cone_past (by norm_num) he
  change rad (sp x) < _ at he
  change _ < rad (sp x) at hx
  linarith only [he, hx, mul_pos c.pos (show 0 < c.axial x from hp)]

theorem outer_of_not_past (hx : x ≠ 0) (hp : x ∉ past c) : x ∈ outerZone c := by
  have hc : 0 < c.val / 2 := half_pos c.pos
  change _ < rad (sp x)
  rcases (show c.axial x ≤ 0 from le_of_not_gt hp).lt_or_eq with he | he
  · exact (mul_neg_of_pos_of_neg hc he).trans_le (rad_nonneg _)
  rw [he, mul_zero, rad_pos_iff]
  have hz : x 0 = 0 := by
    rcases c.unit with h | h <;> simpa [RaySpeed.axial, h] using he
  intro hn
  apply hx
  rw [← tx_sp x, hn, hz]
  simp

theorem cd_hood {m : ℕ} (hx : x ≠ 0) : ContDiffAt ℝ m (hood c) x := by
  by_cases hp : x ∈ past c
  · have hq : 0 < c.val * c.axial x := mul_pos c.pos hp
    refine (Real.smoothTransition.contDiff.contDiffAt.comp x
      (((contDiffAt_const (c := (0.36 : ℝ)^2)).sub
        ((contDiff_sq_rad.comp (spCLM 3).contDiff).contDiffAt.div
          (((contDiffAt_const (c := c.val)).mul c.cd_axial.contDiffAt).pow 2) (by positivity)))
        |>.div_const (0.36^2 - 0.35^2))).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_past.mem_nhds hp] with y hy
    rw [hood, ite_eq_left hy]; rfl
  · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
    exact (isOpen_outerZone.eventually_mem (outer_of_not_past hx hp)).mono fun _ hy => hood_outer hy

theorem hood_smul (ha : 0 < a) : hood c (a • x) = hood c x := by
  have e : a • x ∈ past c ↔ x ∈ past c := by
    simp only [past, mem_ofPred_eq, c.axial_smul, mul_pos_iff_of_pos_left ha]
  rw [hood, hood, sp_smul, rad_smul, abs_of_pos ha, c.axial_smul,
    mul_left_comm c.val a, mul_pow a, mul_pow a,
    mul_div_mul_left _ _ (pow_ne_zero 2 ha.ne')]
  classical
  exact if_congr e rfl rfl

end Retarded

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Linear.Density
