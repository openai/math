module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Portal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Angular momentum coordinates

At a product frame A with q and sign σ, nonzero null covectors of one orientation
can be normalized to have y component −1. Then they are `arcCov q w`, indexed
by their angular covector `w` (two real components). There is one exception,
the radial `poleCov` with y component zero (positive multiples understood).
When transforming to ambient momentum coordinates we include a sign
`-σ` to match the past-raising convention: this yields `momentum`, `pole`.

On an overlap with a chart of opposite orientation, q > 0, and (at matching
angular frames) the change of frame `swapFrame q`. The angular momentum
coordinates then change by `swapW`, a signed inversion.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere

set_option autoImplicit false
noncomputable section
open Sphere.Extensions
open scoped VacuumCollapse.Extensions.Matrix RealArith

open Set Filter Matrix
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ## Momentum -/

def arcCov (q : ℝ) (w : V 2) : V 4 :=
  pack4 (q - (w ⬝ᵥ w) / 2) (-1) w

def arcVel (q : ℝ) (w : V 2) : V 4 :=
  pack4 1 (q + (w ⬝ᵥ w) / 2) w

def poleCov : V 4 := pack4 (-1) 0 0

def poleVel : V 4 := pack4 0 1 0

def outCov (A : Mat 4 4) (σ : ℝ) (k : V 4) : V 4 :=
  (-σ) • (A⁻¹ᵀ *ᵥ k)

def momentum (A : Mat 4 4) (q σ : ℝ) (w : V 2) : V 3 :=
  sp (outCov A σ (arcCov q w))

def pole (A : Mat 4 4) (σ : ℝ) : V 3 := sp (outCov A σ poleCov)

variable {n : ℕ∞ω} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section smooth
open SmoothBranching.Extensions
variable {q σ : E → ℝ} {w : E → V 2} {A : E → Mat 4 4} {x : E}

theorem cd_arcCov (hq : ContDiffAt ℝ n q x) (hw : ContDiffAt ℝ n w x) :
    ContDiffAt ℝ n (fun u => arcCov (q u) (w u)) x :=
  (hq.sub ((hw.dotProduct hw).div_const _)).pack4 contDiffAt_const hw

theorem cd_arcVel (hq : ContDiffAt ℝ n q x) (hw : ContDiffAt ℝ n w x) :
    ContDiffAt ℝ n (fun u => arcVel (q u) (w u)) x :=
  contDiffAt_const.pack4 (hq.add ((hw.dotProduct hw).div_const _)) hw

theorem cd_outCov {k : E → V 4}
    (hA : ContDiffAt ℝ n A x) (hd : (A x).det ≠ 0)
    (hσ : ContDiffAt ℝ n σ x) (hk : ContDiffAt ℝ n k x) :
    ContDiffAt ℝ n (fun u => outCov (A u) (σ u) (k u)) x :=
  hσ.neg.smul ((hA.matrix_inv hd).matrix_transpose.matrix_mulVec hk)

theorem cd_momentum (hA : ContDiffAt ℝ n A x) (hd : (A x).det ≠ 0)
    (hq : ContDiffAt ℝ n q x) (hσ : ContDiffAt ℝ n σ x) (hw : ContDiffAt ℝ n w x) :
    ContDiffAt ℝ n (fun u => momentum (A u) (q u) (σ u) (w u)) x :=
  (cd_outCov hA hd hσ (cd_arcCov hq hw)).sp

theorem cd_pole (hA : ContDiffAt ℝ n A x) (hd : (A x).det ≠ 0)
    (hσ : ContDiffAt ℝ n σ x) :
    ContDiffAt ℝ n (fun u => pole (A u) (σ u)) x :=
  (cd_outCov hA hd hσ contDiffAt_const).sp

end smooth

section
variable (q : ℝ) (w : V 2)

theorem raise_arcCov : (baseMat q)⁻¹ *ᵥ arcCov q w = arcVel q w := by
  rw [arcCov, arcVel, inv_baseMat_mulVec]
  ring_nf

theorem raise_poleCov : (baseMat q)⁻¹ *ᵥ poleCov = poleVel := by
  simp [poleCov, inv_baseMat_mulVec, poleVel]

theorem dot_arcVel : arcCov q w ⬝ᵥ arcVel q w = 0 := by
  rw [arcCov, arcVel, dot_pack4]
  rarith

theorem dot_poleVel : poleCov ⬝ᵥ poleVel = 0 := by simp [poleCov, poleVel, dot_pack4]

theorem null_arcCov : bil (baseMat q)⁻¹ (arcCov q w) (arcCov q w) = 0 := by
  rw [bil, raise_arcCov, dot_arcVel]

theorem null_poleCov : bil (baseMat q)⁻¹ poleCov poleCov = 0 := by
  rw [bil, raise_poleCov, dot_poleVel]

theorem arcVel_ne : arcVel q w ≠ 0 := fun h => one_ne_zero (congrFun h 0)

theorem poleVel_ne : poleVel ≠ 0 := fun h => one_ne_zero (congrFun h 1)

theorem arcCov_ne : arcCov q w ≠ 0 := fun h =>
  arcVel_ne q w (by rw [← raise_arcCov, h, mulVec_zero])

theorem poleCov_ne : poleCov ≠ 0 := fun h => neg_ne_zero.mpr one_ne_zero (congrFun h 0)

end

section changes
variable (A : Mat 4 4) (σ : ℝ) (k : V 4)

theorem transpose_outCov {A : Mat 4 4} (hA : A.det ≠ 0) :
    Aᵀ *ᵥ outCov A σ k = (-σ) • k := by
  rw [outCov, mulVec_smul, mulVec_mulVec, ← transpose_mul, mat_inv_mul hA,
    transpose_one, one_mulVec]

theorem outCov_neg : outCov A σ (-k) = -(outCov A σ k) := by
  rw [outCov, mulVec_neg, smul_neg, outCov]

theorem outCov_neg_sign : outCov A (-σ) k = -(outCov A σ k) := by
  rw [outCov, neg_smul, outCov]

theorem outCov_smul (a : ℝ) : outCov A σ (a • k) = a • outCov A σ k := by
  rw [outCov, mulVec_smul, smul_comm, outCov]

theorem outCov_scale (a : ℝ) : outCov (a • A) σ k = a⁻¹ • outCov A σ k := by
  rw [outCov, mat_inv_real_smul, transpose_smul, smul_mulVec, smul_comm, outCov]

theorem outCov_mul_left (B : Mat 4 4) :
    outCov (B * A) σ k = B⁻¹ᵀ *ᵥ outCov A σ k := by
  rw [outCov, Matrix.mul_inv_rev, transpose_mul, ← mulVec_mulVec, outCov, mulVec_smul]

theorem outCov_mul_right (B : Mat 4 4) :
    outCov (A * B) σ k = outCov A σ (B⁻¹ᵀ *ᵥ k) := by
  rw [outCov, Matrix.mul_inv_rev, transpose_mul, ← mulVec_mulVec, outCov]

variable (q : ℝ) (w : V 2)

theorem momentum_scale (a : ℝ) :
    momentum (a • A) q σ w = a⁻¹ • momentum A q σ w := by
  rw [momentum, outCov_scale, sp_smul, momentum]

theorem pole_scale (a : ℝ) :
    pole (a • A) σ = a⁻¹ • pole A σ := by
  rw [pole, outCov_scale, sp_smul, pole]

theorem momentum_spin (g : SO) :
    momentum (SO.spin g * A) q σ w = g.1 *ᵥ momentum A q σ w := by
  rw [momentum, outCov_mul_left, SO.inv_spin, SO.transpose_spin, inv_inv, SO.spin_mulVec,
    sp_tx, momentum]

theorem pole_spin (g : SO) :
    pole (SO.spin g * A) σ = g.1 *ᵥ pole A σ := by
  rw [pole, outCov_mul_left, SO.inv_spin, SO.transpose_spin, inv_inv, SO.spin_mulVec,
    sp_tx, pole]

variable {M : Mat 2 2} (hM : Mᵀ * M = 1)
include hM

theorem inv_angBlock : (angBlock M)⁻¹ = angBlock Mᵀ :=
  Matrix.inv_eq_left_inv (by rw [← angBlock_mul, hM, angBlock_one])

theorem ortho_dot :
    (M *ᵥ w) ⬝ᵥ (M *ᵥ w) = w ⬝ᵥ w := by
  rw [← dot_transpose_mulVec, mulVec_mulVec, hM, one_mulVec]

theorem ortho_rad : rad (M *ᵥ w) = rad w := by rw [rad, ortho_dot w hM, rad]

theorem arcCov_ortho :
    angBlock M *ᵥ arcCov q w = arcCov q (M *ᵥ w) := by
  rw [arcCov, angBlock_mulVec, arcCov, ortho_dot w hM]

theorem arcVel_ortho :
    angBlock M *ᵥ arcVel q w = arcVel q (M *ᵥ w) := by
  rw [arcVel, angBlock_mulVec, arcVel, ortho_dot w hM]

theorem momentum_ortho :
    momentum (A * angBlock M) q σ w = momentum A q σ (M *ᵥ w) := by
  rw [momentum, outCov_mul_right, inv_angBlock hM, transpose_angBlock, transpose_transpose,
    arcCov_ortho _ _ hM, momentum]

theorem pole_ortho : pole (A * angBlock M) σ = pole A σ := by
  rw [pole, outCov_mul_right, inv_angBlock hM, transpose_angBlock, transpose_transpose, pole,
    poleCov, angBlock_mulVec, mulVec_zero]

omit hM
variable {P : Panel} {t : ℝ × ℝ} {g h : SO}

theorem momentum_rel (hr : P.RegularAt 1 t g) (e : SO.ang g = SO.ang h) :
    momentum (P.frame t h) q σ w = momentum (P.frame t g) q σ (SO.rel g h *ᵥ w) := by
  rw [← Panel.frame_rel e hr.smooth.differentiableAt_one,
    momentum_ortho _ _ _ _ (SO.ortho_rel e)]

theorem pole_rel (hr : P.RegularAt 1 t g) (e : SO.ang g = SO.ang h) :
    pole (P.frame t h) σ = pole (P.frame t g) σ := by
  rw [← Panel.frame_rel e hr.smooth.differentiableAt_one, pole_ortho _ _ (SO.ortho_rel e)]

end changes

/-! ## Opposite charts -/

/-- Differential of `(s,y) ↦ (s-w(y),Y-y)` with `w' = 1/q`, identity angularly. -/
def swapFrame (q : ℝ) : Mat 4 4 := blocks 1 (-q⁻¹) 0 (-1) 1

/-- Scaling in angular inversion (nonradial overlap). -/
def swapScale (q : ℝ) (w : V 2) : ℝ := 2*q / (w ⬝ᵥ w)

def swapW (q : ℝ) (w : V 2) : V 2 := (-swapScale q w) • w

section
variable (q : ℝ)

theorem swapFrame_mulVec (s y : ℝ) (w : V 2) :
    swapFrame q *ᵥ pack4 s y w = pack4 (s - q⁻¹*y) (-y) w := by
  simp [swapFrame, blocks_mulVec, sub_eq_add_neg]

theorem transpose_swapFrame_mulVec (s y : ℝ) (w : V 2) :
    (swapFrame q)ᵀ *ᵥ pack4 s y w = pack4 s (- (q⁻¹*s) - y) w := by
  simp [swapFrame, transpose_blocks, blocks_mulVec, sub_eq_add_neg]

theorem det_swapFrame : (swapFrame q).det = -1 := by simp [swapFrame, det_blocks]

theorem swapFrame_mul : swapFrame q * swapFrame q = 1 := by
  simp [swapFrame, blocks_mul, blocks_one_eq]

theorem inv_swapFrame : (swapFrame q)⁻¹ = swapFrame q :=
  Matrix.inv_eq_left_inv (swapFrame_mul _)

theorem contDiffAt_swapFrame (hq : q ≠ 0) : ContDiffAt ℝ n swapFrame q :=
  cdComp (f := fun q => (1,-q⁻¹,(0:ℝ),(-1:ℝ),(1 : Mat 2 2))) (g := blocksL)
    (contDiffAt_const.prodMk <| ((contDiffAt_id.inv hq).neg).prodMk contDiffAt_const)
    blocksL.contDiff.contDiffAt

variable {q}

theorem pull_swapFrame (hq : q ≠ 0) : pull (baseMat q) (swapFrame q) = baseMat q := by
  rw [pull, baseMat, swapFrame, transpose_blocks, blocks_mul, blocks_mul]
  simp only [transpose_one, mul_one, mul_zero, one_mul, zero_mul, add_zero]
  congr 1 <;> field_simp <;> ring

theorem FrameEq.swap {G A : Mat 4 4} {r : ℝ} (h : FrameEq G A q r) (hq : q ≠ 0) :
    FrameEq G (A * swapFrame q) q r :=
  ⟨h.pos, by rw [pull_mul, h.eqn, smul_pull, pull_swapFrame hq]⟩

theorem View.swap {G A : Mat 4 4} {r σ : ℝ} (h : View G A q r σ) (hq : 0 < q) :
    View G (A * swapFrame q) q r (-σ) := by
  let v := A *ᵥ pack4 1 q 0
  have nv : σ • v ≠ 0 :=
    smul_ne_zero h.sign_ne (mulVec_ne_zero (mulVec_injective_iff_det_ne.mpr h.det)
      (fun he => one_ne_zero (congrFun he 0)))
  have hv : 0 < σ * v 0 := h.sliced.causal_pos h.causal_k nv
  refine ⟨h.toFrameEq.swap hq.ne', h.sliced, by rw [neg_mul_neg, h.sign], ?_⟩
  have e : (A * swapFrame q).col 1 = (-q⁻¹) • v := by
    rw [← mulVec_single_one, ← mulVec_mulVec, single_pack4_one, swapFrame_mulVec]
    unfold v
    rw [← mulVec_smul, smul_pack4, mul_one, mul_one, zero_sub, smul_zero, neg_mul,
      inv_mul_cancel₀ hq.ne']
  change 0 < -σ * ((A * swapFrame q).col 1) 0
  rw [e, Pi.smul_apply, smul_eq_mul]
  rarith [mul_pos (inv_pos.mpr hq) hv]

variable {w : V 2}

private theorem dot_pos (hw : w ≠ 0) : 0 < w ⬝ᵥ w := by
  rw [← rad_sq]
  exact pow_pos (rad_pos_iff.mpr hw) _

theorem swapScale_pos (hq : 0 < q) (hw : w ≠ 0) : 0 < swapScale q w :=
  div_pos (by positivity) (dot_pos hw)

theorem swapW_ne (hq : 0 < q) (hw : w ≠ 0) : swapW q w ≠ 0 :=
  smul_ne_zero (neg_ne_zero.mpr (swapScale_pos hq hw).ne') hw

theorem rad_swapW (hq : 0 < q) (hw : w ≠ 0) :
    rad (swapW q w) = swapScale q w * rad w := by
  rw [swapW, rad_smul, abs_neg, abs_of_pos (swapScale_pos hq hw)]

theorem rad_swapW' (hq : 0 < q) (hw : w ≠ 0) :
    rad (swapW q w) = 2*q / rad w := by
  have hr := rad_pos_iff.mpr hw
  rw [rad_swapW hq hw, swapScale, ← rad_sq]
  field_simp

theorem swapScale_swapW (hq : 0 < q) (hw : w ≠ 0) :
    swapScale q (swapW q w) = (swapScale q w)⁻¹ := by
  have hr := rad_pos_iff.mpr hw
  rw [swapScale, ← rad_sq, rad_swapW' hq hw, swapScale, ← rad_sq]
  field_simp

theorem swapW_swap (hq : 0 < q) (w : V 2) : swapW q (swapW q w) = w := by
  by_cases hw : w = 0
  · simp [hw, swapW]
  rw [swapW, swapScale_swapW hq hw, swapW, smul_smul, neg_mul_neg,
    inv_mul_cancel₀ (swapScale_pos hq hw).ne', one_smul]

theorem swap_arcCov (hq : 0 < q) (hw : w ≠ 0) :
    (swapFrame q)ᵀ *ᵥ arcCov q (swapW q w) = (-swapScale q w) • arcCov q w := by
  have hp := dot_pos hw
  rw [arcCov, transpose_swapFrame_mulVec, arcCov, smul_pack4, swapW, smul_dotProduct,
    dotProduct_smul]
  simp only [smul_eq_mul, swapScale]
  congr 1 <;> field_simp <;> ring

theorem swap_arcVel (hq : 0 < q) (hw : w ≠ 0) :
    swapFrame q *ᵥ arcVel q (swapW q w) = (-swapScale q w) • arcVel q w := by
  have hp := dot_pos hw
  rw [arcVel, swapFrame_mulVec, arcVel, smul_pack4, swapW, smul_dotProduct, dotProduct_smul]
  simp only [smul_eq_mul, swapScale]
  congr 1 <;> field_simp <;> ring

theorem momentum_swap (hq : 0 < q) (hw : w ≠ 0) (A : Mat 4 4) (σ : ℝ) :
    momentum (A * swapFrame q) q (-σ) (swapW q w) = swapScale q w • momentum A q σ w := by
  rw [momentum, outCov_mul_right, inv_swapFrame, swap_arcCov hq hw, outCov_smul,
    outCov_neg_sign, neg_smul_neg, sp_smul, momentum]

theorem swap_poleCov (hq : q ≠ 0) :
    (swapFrame q)ᵀ *ᵥ poleCov = (-q⁻¹) • arcCov q 0 := by
  rw [poleCov, transpose_swapFrame_mulVec, arcCov, smul_pack4, zero_dotProduct]
  simp [neg_mul, hq]

theorem pole_swap (hq : q ≠ 0) (A : Mat 4 4) (σ : ℝ) :
    pole (A * swapFrame q) (-σ) = q⁻¹ • momentum A q σ 0 := by
  rw [pole, outCov_mul_right, inv_swapFrame, swap_poleCov hq, outCov_smul,
    outCov_neg_sign, neg_smul_neg, sp_smul, momentum]

theorem momentum_swap_zero (hq : q ≠ 0) (A : Mat 4 4) (σ : ℝ) :
    momentum (A * swapFrame q) q (-σ) 0 = q • pole A σ := by
  have h := pole_swap hq (A * swapFrame q) (-σ)
  rw [Matrix.mul_assoc, swapFrame_mul, Matrix.mul_one, neg_neg] at h
  rw [h, smul_inv_smul₀ hq]

end

/-! ## Radial reparametrization -/

theorem hdfst {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → E × F} {v x} (h : HasDerivAt f v x) :
    HasDerivAt (fun a => (f a).1) v.1 x := h.fst

theorem hdsnd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → E × F} {v x} (h : HasDerivAt f v x) :
    HasDerivAt (fun a => (f a).2) v.2 x := h.snd

namespace Panel

variable {P Q : Panel} {g : SO} {t u : ℝ × ℝ}

theorem RegularAt.hasDerivAt_map (h : P.RegularAt 1 t g)
    {τ : ℝ} {T : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {ξ : ℝ → V 2} {w : V 2}
    (ht : HasDerivAt T v τ) (hw : HasDerivAt ξ w τ)
    (et : T τ = t) (eξ : ξ τ = 0) :
    HasDerivAt (fun a => P.atFrame (T a) (g * SO.r (ξ a)))
      (P.frame t g *ᵥ pack4 v.1 v.2 w) τ := by
  rw [frame, jacmat_mulVec]
  have e := h.map.differentiableAt_one.hasFDerivAt.comp_hasDerivAt_of_eq τ
    ((hdfst ht).pack4 (hdsnd ht) hw) (by rw [et,eξ]; rfl)
  simpa only [Function.comp_def, map_pack4] using e

private theorem line (x v : E) : HasDerivAt (fun r : ℝ => x + r • v) v 0 := by
  simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x

theorem frame_reparam {φ : ℝ × ℝ → ℝ × ℝ} {D : ℝ × ℝ → ℝ × ℝ}
    (hp : P.RegularAt 1 t g) (hq : Q.RegularAt 1 u g)
    (he : ∀ᶠ t in 𝓝 t, ∀ g, P.atFrame t g = Q.atFrame (φ t) g)
    (hu : φ t = u)
    (hd : ∀ T : ℝ → ℝ × ℝ, ∀ v, T 0 = t → HasDerivAt T v 0 →
      HasDerivAt (fun a => φ (T a)) (D v) 0)
    (s y : ℝ) (w : V 2) :
    P.frame t g *ᵥ pack4 s y w = Q.frame u g *ᵥ pack4 (D (s,y)).1 (D (s,y)).2 w := by
  let T (a : ℝ) := t + a • (s,y)
  have et : T 0 = t := by simp [T]
  have ht : HasDerivAt T (s,y) 0 := line ..
  refine (hp.hasDerivAt_map ht (line 0 w) et (by simp)).unique ?_
  refine (hq.hasDerivAt_map (hd _ _ et ht) (line 0 w)
    (by rw [et,hu]) (by simp)).congr_of_eventuallyEq ?_
  have ht' := ht.continuousAt.tendsto
  rw [et] at ht'
  exact (ht'.eventually he).mono
    fun _ e => e _

theorem frame_swap {q Y : ℝ} {f : ℝ → ℝ}
    (hp : P.RegularAt 1 t g) (hq : Q.RegularAt 1 u g)
    (he : ∀ᶠ t in 𝓝 t, ∀ g, P.atFrame t g = Q.atFrame (t.1 - f t.2, Y - t.2) g)
    (hu : (t.1 - f t.2, Y - t.2) = u)
    (hd : HasDerivAt f (1 / q) t.2) :
    P.frame t g = Q.frame u g * swapFrame q := by
  refine ext_mulVec_pack4 fun s y w => ?_
  rw [← mulVec_mulVec, swapFrame_mulVec]
  refine frame_reparam (D := fun v => (v.1 - q⁻¹*v.2,-v.2))
    (φ := fun t => (t.1 - f t.2, Y - t.2)) hp hq he hu ?_ s y w
  intro T v et ht
  rw [one_div] at hd
  exact ((hdfst ht).sub (hd.comp_of_eq _ (hdsnd ht) (by rw [et]))).prodMk ((hdsnd ht).const_sub Y)

end Panel

/-! ## Spherical root brightness -/

/-- Representation of the physical (possibly signed) square root of brightness
in a frame by a radial function `f`. Only `f` on `(0,∞)` matters; we use
division-by-zero convention in `arc` so it directly includes radial-ray vanishing.
The length of the angular covector is `c * rad w`. -/
structure ArcRoot (A : Mat 4 4) (q σ : ℝ) (B : V 3 → ℝ) (f : ℝ → ℝ) : Prop where
  arc {c : ℝ} : 0 < c → ∀ w, B (c • momentum A q σ w) =
    f (rad w) / (c * rad w)^2 / √Real.pi
  radial {c : ℝ} : 0 < c → B (c • pole A σ) = 0

namespace ArcRoot

variable {A : Mat 4 4} {q σ : ℝ} {B : V 3 → ℝ} {f g : ℝ → ℝ}
variable (h : ArcRoot A q σ B f)
include h

theorem arc_zero {c : ℝ} (hc : 0 < c) : B (c • momentum A q σ 0) = 0 := by
  simp [h.arc hc]

theorem value (w : V 2) :
    B (momentum A q σ w) = f (rad w) / rad w ^ 2 / √Real.pi := by
  simpa using h.arc one_pos w

theorem pole_zero : B (pole A σ) = 0 := by simpa using h.radial one_pos

theorem congr (he : ∀ z, 0 < z → f z = g z) : ArcRoot A q σ B g where
  arc hc w := by
    rw [h.arc hc]
    rcases (rad_nonneg w).eq_or_lt with hz|hz
    · simp [← hz]
    · rw [he _ hz]
  radial := h.radial

theorem ortho {M : Mat 2 2} (hM : Mᵀ * M = 1) :
    ArcRoot (A * angBlock M) q σ B f where
  arc hc w := by rw [momentum_ortho _ _ _ _ hM, h.arc hc, ortho_rad _ hM]
  radial hc := by rw [pole_ortho _ _ hM, h.radial hc]

theorem spin (g : SO) :
    ArcRoot (SO.spin g * A) q σ (fun p => B (g.1ᵀ *ᵥ p)) f where
  arc hc w := by
    rw [momentum_spin, mulVec_smul, mulVec_mulVec, SO.transpose_mul, one_mulVec, h.arc hc]
  radial hc := by
    rw [pole_spin, mulVec_smul, mulVec_mulVec, SO.transpose_mul, one_mulVec, h.radial hc]

/-- Behavior when the frame scales up by a factor `a`, changing the root brightness
by a pointwise factor of `a⁻¹`. -/
theorem scale {a : ℝ} (ha : 0 < a) :
    ArcRoot (a • A) q σ (fun p => a⁻¹ * B p) (fun z => a * f z) where
  arc hc w := by
    rw [momentum_scale, smul_smul, h.arc (mul_pos hc (inv_pos.mpr ha))]
    simp only [mul_pow, div_eq_mul_inv, mul_inv, inv_pow, inv_inv]
    field_simp
  radial hc := by
    rw [pole_scale, smul_smul, h.radial (mul_pos hc (inv_pos.mpr ha)), mul_zero]

theorem swap (hq : 0 < q) (he : ∀ z, 0 < z → g (2*q / z) = f z) :
    ArcRoot (A * swapFrame q) q (-σ) B g where
  arc {c} hc w := by
    by_cases hz : w = 0
    · rw [hz, momentum_swap_zero hq.ne', smul_smul, h.radial (mul_pos hc hq)]
      simp
    obtain ⟨w,hw,rfl⟩ : ∃ w', w' ≠ 0 ∧ w = swapW q w' :=
      ⟨_, swapW_ne hq hz, (swapW_swap hq w).symm⟩
    rw [momentum_swap hq hw, smul_smul, h.arc (mul_pos hc (swapScale_pos hq hw)),
      _root_.mul_assoc, ← rad_swapW hq hw, rad_swapW' hq hw, he _ (rad_pos_iff.mpr hw)]
  radial hc := by
    rw [pole_swap hq.ne', smul_smul, h.arc_zero (mul_pos hc (inv_pos.mpr hq))]

omit h

theorem zero (A : Mat 4 4) (q σ : ℝ) : ArcRoot A q σ 0 0 where
  arc _ _ := by simp
  radial _ := rfl

end ArcRoot

/-! ## A meridian -/

def ax (z : ℝ) : V 2 := Pi.single 0 z

section

@[simp] theorem ax_zero (z : ℝ) : ax z 0 = z := rfl

@[simp] theorem ax_one (z : ℝ) : ax z 1 = 0 := rfl

@[simp] theorem ax_zero_eq : ax 0 = 0 := by simp [ax]

theorem smul_ax (a z : ℝ) : a • ax z = ax (a*z) := by
  ext i
  fin_cases i <;> simp

def axL : ℝ →L[ℝ] V 2 := ContinuousLinearMap.toSpanSingleton ℝ (ax 1)

theorem axL_apply (z : ℝ) : axL z = ax z := by
  change z • ax 1 = _
  rw [smul_ax,mul_one]

theorem contDiff_ax : ContDiff ℝ n ax := by
  rw [← funext axL_apply]
  exact axL.contDiff

theorem dot_ax (w : V 2) (z : ℝ) : w ⬝ᵥ ax z = w 0 * z := by simp [ax]

theorem rad_ax_abs (z : ℝ) : rad (ax z) = |z| := by
  rw [rad, dot_ax, ax_zero, ← sq, Real.sqrt_sq_eq_abs]

theorem rad_ax {z : ℝ} (hz : 0 ≤ z) : rad (ax z) = z := by rw [rad_ax_abs, abs_of_nonneg hz]

theorem swapW_ax (q z : ℝ) : swapW q (ax z) = ax (-(2*q/z)) := by
  rw [swapW, smul_ax, swapScale, dot_ax, ax_zero]
  congr 1
  by_cases hz : z = 0
  · simp [hz]
  field_simp

theorem ArcRoot.value_ax {A : Mat 4 4} {q σ : ℝ} {B : V 3 → ℝ} {f : ℝ → ℝ}
    (h : ArcRoot A q σ B f) {z : ℝ} (hz : 0 ≤ z) :
    B (momentum A q σ (ax z)) = f z / z ^ 2 / √Real.pi := by rw [h.value, rad_ax hz]

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere
