module

public import OAI.MathematicalPhysics.NewtonianGravity.Pair.Plane
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import OAI.MathematicalPhysics.NewtonianGravity.AutoDiff

/-!
# Rotation frames, quadratic jets and homological inverses

## Rotation frames for elliptic matrices

Given A near a target matrix C₀ R₀ C₀⁻¹, choose a frame
C varying smoothly and equal to C₀ at target such that, if A
has determinant one, AC = CR with R the rotation having
the same trace. We solve the intertwining relation by
C proportional to A X − X R⁻¹; choose X for alignment and
rescale to determinant one.

We also study projection of a matrix onto span(1, J), and
choosing C₀ so that a given trace-free generator passes the
rotational test.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F.Twist

open Filter Pair
open Real (cos sin arccos)
open scoped Real ContDiff Topology

noncomputable section

variable (A : End) (v : Pair) (θ : ℝ)

lemma J_e₁ : J e₁ = e₂ := by simp [J_apply, e₂]
lemma J_e₂ : J e₂ = -e₁ := by rw [J_apply]; ext <;> simp

/-- Euclidean squared radius. -/
def radius (v : Pair) : ℝ := area v (J v)

lemma radius_eq : radius v = v.1^2 + v.2^2 := by
  simp [radius, area_apply, J_apply, sq]

/-! ## Central projection -/

def re : End →L[ℝ] ℝ := (2 : ℝ)⁻¹ • tr

def im : End →L[ℝ] ℝ := -(re.comp (ContinuousLinearMap.mul ℝ End J))

def center : End →L[ℝ] End := re.smulRight 1 + im.smulRight J

lemma center_eq : center A = re A • (1 : End) + im A • J := rfl

lemma im_tr : im A = -(2⁻¹ * tr (J * A)) := rfl

lemma re_eq : re A = 2⁻¹ * ((A e₁).1 + (A e₂).2) := rfl

lemma im_eq : im A = 2⁻¹ * ((A e₁).2 - (A e₂).1) := by
  rw [im_tr, tr_eq, mul_apply_pair, mul_apply_pair, J_apply, J_apply]
  dsimp only
  ring

lemma im_area : area (A e₁) e₁ + area (A e₂) e₂ = -2 * im A := by
  rw [im_eq, area_apply, area_apply]
  simp only [fst_e₁, snd_e₁, fst_e₂, snd_e₂]
  ring

lemma im_one : im 1 = 0 := by simp [im_tr]
lemma im_J : im J = 1 := by norm_num [im_tr]
lemma re_one : re 1 = 1 := by norm_num [re]
lemma re_J : re J = 0 := by simp [re]

lemma im_center : im (center A) = im A := by
  rw [center_eq, map_add, map_smul, map_smul, im_one, im_J, smul_zero, zero_add,
    smul_eq_mul, mul_one]

lemma center_fixed {A : End} (h : A * J = J * A) : center A = A := by
  have h₂ : A e₂ = J (A e₁) := by rw [← J_e₁, ← mul_apply_pair, h, mul_apply_pair]
  rw [center_eq, re_eq, im_eq, h₂, J_apply]
  dsimp only
  rw [← two_mul, inv_mul_cancel_left₀ (two_ne_zero' ℝ),
    sub_neg_eq_add, ← two_mul, inv_mul_cancel_left₀ (two_ne_zero' ℝ)]
  apply Pair.map_ext
  · simp only [add_apply, smul_apply, one_apply_eq_self, J_e₁]
    exact (Pair.expand _).symm
  · simp only [add_apply, smul_apply, one_apply_eq_self, J_e₂]
    rw [h₂]
    conv_rhs => arg 2; rw [Pair.expand (A e₁)]
    rw [map_add, map_smul, map_smul, J_e₁, J_e₂]

lemma center_J : center A * J = J * center A := by
  rw [center_eq, add_mul, mul_add, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
    mul_smul_comm, one_mul, mul_one]

lemma center_rot : center A * rot θ = rot θ * center A := by
  rw [rot, mul_add, add_mul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
    mul_smul_comm, one_mul, mul_one, center_J]

lemma center_center : center (center A) = center A := center_fixed (center_J A)

lemma center_conj : center (adj (rot θ) * A * rot θ) = center A := by
  have tr' (B : End) : tr (adj (rot θ) * B * rot θ) = tr B := by
    rw [tr_mul_comm, ← mul_assoc, mul_adj_cancel (det_rot θ), one_mul]
  have j : J * adj (rot θ) = adj (rot θ) * J := by rw [adj_rot, J_rot_comm]
  rw [center_eq, center_eq, im_tr, im_tr, ← mul_assoc, ← mul_assoc, j,
    mul_assoc (adj _) J, tr']
  simp only [re, smul_apply, tr']

private lemma im_shear (a b c d u : ℝ) :
    im (adj (mat 1 u 0 1) * mat a b c d * mat 1 u 0 1) =
      2⁻¹ * (c - ((a-u*c)*u + (b-u*d))) := by
  simp only [adj_mat, mat_mul, im_eq, mat_e₁, mat_e₂]
  ring

/-- Choosing a basis on which the rotational test is nonzero. -/
lemma basis_test (hne : A ≠ 0) (ht : tr A = 0) :
    ∃ C : End, C.det = 1 ∧ im (adj C * A * C) ≠ 0 := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, A = mat a b c d := ⟨_, _, _, _, (mat_recover _).symm⟩
  by_contra! h
  have hs (u) := (im_shear a b c d u).symm.trans (h _ (by simp))
  rw [tr_mat] at ht
  have hc : c = 0 := by linear_combination hs 1 + hs (-1) - 2 * hs 0
  have hb : b = 0 := by linear_combination hc - 2 * hs 0
  have ha : a = 0 := by linear_combination (ht - hs 1 + hs (-1)) / 2
  have hd : d = 0 := by linear_combination ht - ha
  exact hne (by rw [ha, hb, hc, hd]; exact map_zero cols)

/-!

## Rotation frames -/

def angle (A : End) : ℝ := arccos (tr A / 2)

def turn (A : End) : End := rot (angle A)

def raw (C A : End) : End :=
  let X := C * (-J)
  A * X - X * adj (turn A)

def frame (C A : End) : End :=
  (√(raw C A).det)⁻¹ • raw C A

structure BasisOK (C A : End) : Prop where
  trace : |tr A / 2| < 1
  rawPos : 0 < (raw C A).det

lemma turn_det : (turn A).det = 1 := det_rot _

namespace BasisOK

variable {C A : End} (h : BasisOK C A)
include h

lemma cos : Real.cos (angle A) = tr A / 2 :=
  Real.cos_arccos (abs_lt.mp h.trace).1.le (abs_lt.mp h.trace).2.le

lemma turn_tr : tr (turn A) = tr A := by
  rw [turn, tr_rot, h.cos, mul_div_cancel₀ _ (two_ne_zero' ℝ)]

lemma det : (frame C A).det = 1 := by
  rw [frame, det_smul, inv_pow, Real.sq_sqrt h.rawPos.le, inv_mul_cancel₀ h.rawPos.ne']

lemma intertwine (hd : A.det = 1) :
    A * frame C A = frame C A * turn A := by
  let X := C * (-J)
  have he : raw C A = X * turn A - adj A * X := by
    change A*X - _ = _
    rw [adj_eq (turn A), adj_eq A, h.turn_tr, mul_sub, sub_mul, smul_mul_assoc,
      mul_smul_comm, one_mul, mul_one]
    abel
  have hg : A * raw C A = raw C A * turn A := by
    calc
      _ = A * (X * turn A - adj A * X) := by rw [he]
      _ = (A * X - X * adj (turn A)) * turn A := by
        rw [mul_sub, ← mul_assoc, ← mul_assoc A (adj A), mul_adj_cancel hd,
          sub_mul, mul_assoc X, adj_mul_cancel (turn_det A), one_mul, mul_one]
  rw [frame, smul_mul_assoc, mul_smul_comm, hg]

variable {n : ℕ∞ω}

lemma smooth_angle : ContDiffAt ℝ n angle A :=
  (Real.contDiffAt_arccos (abs_lt.mp h.trace).1.ne' (abs_lt.mp h.trace).2.ne).comp A
    (tr.contDiff.contDiffAt.div_const _)

lemma smooth_turn : ContDiffAt ℝ n turn A :=
  contDiff_rot.contDiffAt.comp A h.smooth_angle

private lemma smooth_raw : ContDiffAt ℝ n (raw C) A :=
  (contDiffAt_id.mul contDiffAt_const).sub
    (contDiffAt_const.mul (adj.contDiff.contDiffAt.comp A h.smooth_turn))

private lemma smooth_det : ContDiffAt ℝ n (fun B => (raw C B).det) A :=
  Pair.contDiff_det.contDiffAt.comp A h.smooth_raw

lemma smooth_frame : ContDiffAt ℝ n (frame C) A :=
  ((h.smooth_det.sqrt h.rawPos.ne').inv (Real.sqrt_pos_of_pos h.rawPos).ne').smul h.smooth_raw

lemma eventually : ∀ᶠ B in 𝓝 A, BasisOK C B := by
  have t : ContinuousAt (fun B => |tr B / 2|) A := (tr.continuous.continuousAt.div_const _).abs
  filter_upwards [t.eventually (gt_mem_nhds h.trace),
    (h.smooth_det (n := 0)).continuousAt.eventually (lt_mem_nhds h.rawPos)]
    with B h₁ h₂
  exact ⟨h₁, h₂⟩

end BasisOK

def target (C : End) (θ : ℝ) : End := C * rot θ * adj C

section
variable {C : End} (hc : C.det = 1) (hθ : θ ∈ Set.Ioo 0 π)
include hc

lemma det_target : (target C θ).det = 1 := by
  rw [target, det_mul, det_mul, det_adj, det_rot, hc, mul_one, mul_one]

lemma tr_target : tr (target C θ) / 2 = cos θ := by
  rw [target, tr_mul_comm, ← mul_assoc, adj_mul_cancel hc, one_mul, tr_rot,
    mul_div_cancel_left₀ _ (two_ne_zero' ℝ)]

variable {θ}
include hθ

lemma angle_target : angle (target C θ) = θ := by
  rw [angle, tr_target θ hc, Real.arccos_cos hθ.1.le hθ.2.le]

private lemma raw_target : raw C (target C θ) = (2 * sin θ) • C := by
  have he : rot θ * (-J) - (-J) * rot (-θ) = (2 * sin θ) • (1 : End) := by
    rw [mul_neg, neg_mul, J_rot_comm, rot, rot, Real.cos_neg, Real.sin_neg,
      add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, J_mul_J,
      smul_neg, smul_neg, neg_smul, two_mul, add_smul]
    abel
  dsimp only [raw, turn]
  rw [angle_target hc hθ, target, ← mul_assoc, mul_assoc _ (adj C), adj_mul_cancel hc,
    mul_one, adj_rot, mul_assoc C, mul_assoc C, ← mul_sub, he, mul_smul_comm, mul_one]

lemma basis_target : BasisOK C (target C θ) := by
  constructor
  · rw [tr_target θ hc, abs_lt]
    exact ⟨Real.cos_pi ▸ Real.cos_lt_cos_of_nonneg_of_le_pi hθ.1.le le_rfl hθ.2,
      Real.cos_zero ▸ Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hθ.2.le hθ.1⟩
  · rw [raw_target hc hθ, det_smul, hc, mul_one]
    exact pow_pos (mul_pos zero_lt_two (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)) _

lemma frame_target : frame C (target C θ) = C := by
  have hp := mul_pos zero_lt_two (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
  rw [frame, raw_target hc hθ, det_smul, hc, mul_one, Real.sqrt_sq hp.le,
    inv_smul_smul₀ hp.ne']

end

end

/-!
## Quadratic jets along curves

We keep a curve's value, velocity, and quadratic coefficient
(half the acceleration) at zero. This will make the normal-form calculations
short: solve for the coefficients along curves, rather than differentiating
inverses of charts and frames or manipulating full Hessians.
-/

noncomputable section

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The quadratic coefficient. -/
def bend (f : E → F) (x : E) : E →L[ℝ] E →L[ℝ] F :=
  (2 : ℝ)⁻¹ • fderiv ℝ (fderiv ℝ f) x

/-- A smooth curve with specified jet at zero. -/
structure Curve (f : ℝ → E) (x v w : E) : Prop where
  smooth : ContDiffAt ℝ ∞ f 0
  val : f 0 = x
  vel : deriv f 0 = v
  quad : (2 : ℝ)⁻¹ • deriv (deriv f) 0 = w

namespace Curve

variable {f : ℝ → E} {x v w : E}

lemma exists_jet (hf : ContDiffAt ℝ ∞ f 0) (hx : f 0 = x) :
    ∃ v w, Curve f x v w :=
  ⟨_, _, hf, hx, rfl, rfl⟩

lemma congr {g} (hf : Curve f x v w) (hg : f =ᶠ[𝓝 0] g) :
    Curve g x v w where
  smooth := hf.smooth.congr_of_eventuallyEq hg.symm
  val := hg.eq_of_nhds.symm.trans hf.val
  vel := hg.deriv_eq.symm.trans hf.vel
  quad := by rw [← hg.deriv.deriv_eq, hf.quad]

lemma unique {x' v' w'} (hf : Curve f x v w) (hg : Curve f x' v' w') :
    v = v' ∧ w = w' :=
  ⟨hf.vel.symm.trans hg.vel, hf.quad.symm.trans hg.quad⟩

lemma via {g : ℝ → E} (hf : ContDiffAt ℝ ∞ f 0) (hx : f 0 = x)
    (he : deriv f =ᶠ[𝓝 0] g) (hv : g 0 = v) (hw : (2 : ℝ)⁻¹ • deriv g 0 = w) :
    Curve f x v w :=
  ⟨hf, hx, he.eq_of_nhds.trans hv, he.deriv_eq ▸ hw⟩

lemma velocity (hf : Curve f x v w) : HasDerivAt f v 0 := by
  rw [← hf.vel]; exact (hf.smooth.differentiableAt (by decide)).hasDerivAt

private lemma eventual {g : E → F} {x} (hg : ContDiffAt ℝ ∞ g x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y :=
  ((hg.of_le (show 1 ≤ _ by decide)).eventually (by decide)).mono fun _ h =>
    h.differentiableAt one_ne_zero

lemma map {g : E → F} (hf : Curve f x v w) (hg : ContDiffAt ℝ ∞ g x) :
    Curve (fun t => g (f t)) (g x) (fderiv ℝ g x v) (fderiv ℝ g x w + bend g x v v) := by
  cases hf.val
  refine via (g := fun t => fderiv ℝ g (f t) (deriv f t)) (hg.comp 0 hf.smooth)
    rfl ?_ (by rw [hf.vel]) ?_
  · filter_upwards [eventual hf.smooth, hf.smooth.continuousAt.eventually (eventual hg)]
      with t h₁ h₂
    exact (h₂.hasFDerivAt.comp_hasDerivAt t h₁.hasDerivAt).deriv
  · fd [hf.velocity, hf.smooth, hg]
    rw [one_smul, smul_add, hf.vel, ← hf.quad, map_smul, add_comm]
    rfl

lemma const (x : E) : Curve (fun _ => x) x 0 0 := by
  exact ⟨contDiffAt_const, rfl, by simp, by simp⟩

lemma line (v : E) : Curve (fun t => t • v) 0 v 0 := by
  refine via (g := fun _ => v) (by cd) (zero_smul _ _) ?_ rfl (by simp)
  exact Eventually.of_forall fun t => by fd; simp

lemma add {g : ℝ → E} {y v' w'} (hf : Curve f x v w) (hg : Curve g y v' w') :
    Curve (fun t => f t + g t) (x + y) (v + v') (w + w') := by
  refine via (g := fun t => deriv f t + deriv g t) (hf.smooth.add hg.smooth)
    (by rw [hf.val, hg.val]) ?_ (by rw [hf.vel, hg.vel]) ?_
  · filter_upwards [eventual hf.smooth, eventual hg.smooth] with t h₁ h₂
    fd [h₁, h₂]
  · fd [hf.smooth, hg.smooth]
    rw [smul_add, ← hf.quad, ← hg.quad]
    rfl

lemma clm (L : E →L[ℝ] F) (hf : Curve f x v w) :
    Curve (fun t => L (f t)) (L x) (L v) (L w) := by
  have h : fderiv ℝ L = fun _ => L := funext fun _ => L.fderiv
  simpa [bend, h] using hf.map L.contDiff.contDiffAt

lemma apply {A : ℝ → E →L[ℝ] F} {L M N}
    (ha : Curve A L M N) (hf : Curve f x v w) :
    Curve (fun t => A t (f t)) (L x) (M x + L v) (N x + M v + L w) := by
  refine via (g := fun t => deriv A t (f t) + A t (deriv f t)) (by cd [ha.smooth, hf.smooth])
    (by rw [ha.val, hf.val]) ?_ (by rw [ha.vel, hf.val, ha.val, hf.vel]) ?_
  · filter_upwards [eventual ha.smooth, eventual hf.smooth] with t h₁ h₂
    fd [h₁, h₂]
  · fd [ha.smooth, hf.smooth]
    simp only [← deriv.eq_1, ha.vel, hf.vel, ha.val, hf.val]
    rw [← add_assoc, add_assoc _ (M v) (M v), ← two_smul ℝ, smul_add, smul_add,
      inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0), ← ha.quad, ← hf.quad, map_smul]
    rfl

lemma bilin (B : E →L[ℝ] F →L[ℝ] G) {g : ℝ → F} {y v' w'}
    (hf : Curve f x v w) (hg : Curve g y v' w') :
    Curve (fun t => B (f t) (g t)) (B x y) (B v y + B x v') (B w y + B v v' + B x w') :=
  (hf.clm B).apply hg

lemma mul {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    {f g : ℝ → 𝔸} {x y v w v' w'}
    (hf : Curve f x v w) (hg : Curve g y v' w') :
    Curve (fun t => f t * g t) (x*y) (v*y + x*v') (w*y + v*v' + x*w') :=
  hf.bilin (ContinuousLinearMap.mul ℝ 𝔸) hg

lemma accel (hf : Curve f x v w) :
    HasDerivAt (deriv f) ((2 : ℝ) • w) 0 := by
  rw [← hf.quad, smul_inv_smul₀ (two_ne_zero' ℝ)]
  exact ((hf.smooth.derivWithin (by decide : (1 : ℕ∞ω)+1 ≤ ∞)).differentiableAt one_ne_zero).hasDerivAt

/-- Two curves with the same jet agree through degree two. -/
lemma little {g : ℝ → E} (hf : Curve f x v w) (hg : Curve g x v w) :
    (fun t => f t - g t) =o[𝓝 0] (fun t => t^2) := by
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.mp
    ((eventual hf.smooth).and (eventual hg.smooth))
  have hn : 𝓝[Metric.ball (0 : ℝ) ε] 0 = 𝓝 0 :=
    nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds _ hε)
  have h₁ : (deriv f - deriv g) =o[𝓝[Metric.ball (0 : ℝ) ε] 0] (fun t => (t-0)^1) := by
    rw [hn]
    simpa [hf.vel, hg.vel] using! (hf.accel.sub hg.accel).isLittleO
  have h₂ := (convex_ball ..).isLittleO_pow_succ_real (Metric.mem_ball_self hε) (f := f - g)
    (fun t ht => ((h ht).1.hasDerivAt.sub (h ht).2.hasDerivAt).hasDerivWithinAt) h₁
  simpa [hn, hf.val, hg.val] using h₂

end Curve
end
end OAI.MathematicalPhysics.NewtonianGravity.Two.F.Twist

/-!
## Explicit homological inverses

For an input rotation R and output action d we solve
`u(Rv) - d u(v) = f(v)`, remove a specific resonant
part of f if necessary. Precompose by R as operator r.
Use the factorization
`(r-d)(1-r⁻¹d⁻¹)=(r+r⁻¹)-(d+d⁻¹)`. The right-hand
side is diagonal on suitable real input/output modes.

Input functions will be linear, or quadratic split into
radial and harmonic parts. On these modes the scalars for
`r+r⁻¹` are respectively tr R, 2 and tr(R²).

With planar output, d is R itself so `d+d⁻¹` acts
by tr R throughout. With endomorphism output,
d is conjugation by a rotation S; on central and
anticommuting matrices the scalars for `d+d⁻¹`
are respectively 2 and tr(S²).

Thus if 2, tr R, tr(R²), tr(S²) are distinct,
quadratic planar and linear matrix equations
are solvable without obstruction; the quadratic
matrix obstruction is the radial-central part.

We give pointwise formulas and verify the identities
directly, not needing coefficient spaces. For this,
we track elementary linearity and quadraticity
identities.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F.Twist

open Pair
open Real (cos sin)

noncomputable section

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Elementary linearity. -/
structure Lin (f : X → Y) : Prop where
  map_add : ∀ x y, f (x + y) = f x + f y
  map_smul : ∀ (a : ℝ) x, f (a • x) = a • f x

lemma lin_clm (L : X →L[ℝ] Y) : Lin L :=
  ⟨map_add L, L.map_smul⟩

/-- A quadratic expansion on linear combinations. -/
def Quad (f : Pair → X) : Prop :=
  ∀ v w, ∃ k, ∀ (a b : ℝ), f (a • v + b • w) = a^2 • f v + b^2 • f w + (a*b) • k

namespace Lin

variable {f g : X → Y}

lemma map_sub (hf : Lin f) (x y) : f (x - y) = f x - f y :=
  eq_sub_of_add_eq (by rw [← hf.map_add, sub_add_cancel])

lemma map_zero (hf : Lin f) : f 0 = 0 := by
  simpa only [sub_self] using hf.map_sub 0 0

lemma comp {g : Y → Z} (hg : Lin g) (hf : Lin f) : Lin (fun x => g (f x)) :=
  ⟨fun _ _ => by rw [hf.map_add, hg.map_add],
    fun _ _ => by rw [hf.map_smul, hg.map_smul]⟩

lemma add (hf : Lin f) (hg : Lin g) : Lin (fun x => f x + g x) :=
  ⟨fun _ _ => by rw [hf.map_add, hg.map_add, add_add_add_comm],
    fun _ _ => by rw [hf.map_smul, hg.map_smul, smul_add]⟩

lemma sub (hf : Lin f) (hg : Lin g) : Lin (fun x => f x - g x) :=
  ⟨fun _ _ => by rw [hf.map_add, hg.map_add, add_sub_add_comm],
    fun _ _ => by rw [hf.map_smul, hg.map_smul, smul_sub]⟩

lemma id : Lin (fun x : X => x) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

lemma smul (hf : Lin f) (c : ℝ) : Lin (fun x => c • f x) :=
  ⟨fun _ _ => by rw [hf.map_add, smul_add],
    fun _ _ => by rw [hf.map_smul, smul_comm]⟩

lemma left_mul (A : End) : Lin (fun M => A * M) := ⟨mul_add A, fun _ _ => mul_smul_comm ..⟩

lemma right_mul (A : End) : Lin (fun M => M * A) :=
  ⟨fun _ _ => add_mul .., fun _ _ => smul_mul_assoc ..⟩

end Lin

namespace Quad

variable {f g : Pair → X}

lemma map_smul (hf : Quad f) (a : ℝ) (v) : f (a • v) = a^2 • f v := by
  obtain ⟨k, hk⟩ := hf v v
  simpa using hk a 0

lemma map_zero (hf : Quad f) : f 0 = 0 := by
  simpa using hf.map_smul 0 0

lemma post {g : X → Y} (hf : Quad f) (hg : Lin g) : Quad (fun v => g (f v)) := by
  intro v w
  dsimp only
  obtain ⟨k, hk⟩ := hf v w
  refine ⟨g k, fun a b => ?_⟩
  rw [hk, hg.map_add, hg.map_add, hg.map_smul, hg.map_smul, hg.map_smul]

lemma pre (hf : Quad f) (A : End) : Quad (fun v => f (A v)) := by
  intro v w
  dsimp only
  obtain ⟨k, hk⟩ := hf (A v) (A w)
  exact ⟨k, fun _ _ => by rw [map_add, A.map_smul, A.map_smul, hk]⟩

lemma add (hf : Quad f) (hg : Quad g) : Quad (fun v => f v + g v) := by
  intro v w
  dsimp only
  obtain ⟨k, hk⟩ := hf v w
  obtain ⟨l, hl⟩ := hg v w
  refine ⟨k+l, fun _ _ => ?_⟩
  rw [hk, hl, add_add_add_comm, add_add_add_comm (_ • f v), smul_add, smul_add, smul_add]

lemma sub (hf : Quad f) (hg : Quad g) : Quad (fun v => f v - g v) := by
  intro v w
  dsimp only
  obtain ⟨k, hk⟩ := hf v w
  obtain ⟨l, hl⟩ := hg v w
  refine ⟨k-l, fun _ _ => ?_⟩
  rw [hk, hl, add_sub_add_comm, add_sub_add_comm, smul_sub, smul_sub, smul_sub]

end Quad

lemma quad_bilin {f : Pair → X} {g : Pair → Y} (B : X →L[ℝ] Y →L[ℝ] Z)
    (hf : Lin f) (hg : Lin g) : Quad (fun v => B (f v) (g v)) := by
  intro v w
  dsimp only
  refine ⟨B (f v) (g w) + B (f w) (g v), fun a b => ?_⟩
  rw [hf.map_add, hf.map_smul, hf.map_smul, hg.map_add, hg.map_smul, hg.map_smul]
  simp only [map_add, map_smul, add_apply, smul_apply]
  simp only [sq, smul_add, smul_smul]
  rw [mul_comm b a]
  abel

lemma quad_mul {f g : Pair → End} (hf : Lin f) (hg : Lin g) :
    Quad (fun v => f v * g v) :=
  quad_bilin (ContinuousLinearMap.mul ℝ End) hf hg

lemma quad_radius : Quad radius :=
  quad_bilin area Lin.id (lin_clm J)

/-! ## Input modes -/

def avg (f : Pair → X) : X := (2 : ℝ)⁻¹ • (f e₁ + f e₂)

def radial (f : Pair → X) (v : Pair) : X := radius v • avg f

def harmonic (f : Pair → X) (v : Pair) : X := f v - radial f v

def tau (R : End) : ℝ := tr (R * R)

section

variable {f : Pair → X} (v : Pair) (θ : ℝ)

lemma radial_quad (f : Pair → X) : Quad (radial f) :=
  quad_radius.post (g := fun c => c • avg f)
    ⟨fun _ _ => add_smul .., fun _ _ => mul_smul ..⟩

lemma Quad.harmonic (hf : Quad f) : Quad (harmonic f) :=
  hf.sub (radial_quad f)

lemma radius_rot : radius (rot θ v) = radius v := by
  rw [radius, ← mul_apply_pair, J_rot_comm, mul_apply_pair, area_map, det_rot, one_mul]
  rfl

private lemma basis_harmonic (f : Pair → X) :
    harmonic f e₂ = -harmonic f e₁ := by
  have h₁ : radius e₁ = 1 := by simp [radius_eq]
  have h₂ : radius e₂ = 1 := by simp [radius_eq]
  simp only [harmonic, radial, h₁, h₂, one_smul, avg]
  module

private lemma quarter (hf : Quad f) (he : f e₂ = -f e₁) :
    f (J v) = -f v := by
  obtain ⟨k, hk⟩ := hf e₁ e₂
  rw [Pair.expand v, map_add, map_smul, map_smul, J_e₁, J_e₂, smul_neg, ← neg_smul,
    add_comm, hk, hk, he]
  module

private lemma double (hf : Quad f) (he : f e₂ = -f e₁) :
    f (rot θ v) + f (rot (-θ) v) = tau (rot θ) • f v := by
  obtain ⟨k, hk⟩ := hf v (J v)
  rw [tau, ← rot_add, tr_rot, Real.cos_add]
  change f (cos θ • v + sin θ • J v) + f (cos (-θ) • v + sin (-θ) • J v) = _
  rw [Real.cos_neg, Real.sin_neg, hk, hk, quarter v hf he]
  module

/-- Input spectrum for the sum of rotation with its inverse. -/
def Mode (R : End) (w : ℝ) (f : Pair → X) : Prop :=
  ∀ v, f (R v) + f (adj R v) = w • f v

lemma modeRadial (f : Pair → X) : Mode (rot θ) 2 (radial f) := by
  intro v
  simp only [adj_rot, radial, radius_rot, two_smul]

lemma modeHarmonic (hf : Quad f) : Mode (rot θ) (tau (rot θ)) (harmonic f) := by
  intro v
  rw [adj_rot]
  exact double v θ hf.harmonic (basis_harmonic _)

lemma add_adj (R : End) : R + adj R = tr R • (1 : End) := by
  rw [adj_eq, add_sub_cancel]

lemma modeLin (R : End) (hf : Lin f) : Mode R (tr R) f := by
  intro v
  rw [← hf.map_add, ← add_apply, add_adj, smul_apply, hf.map_smul]
  rfl

end

/-! ## Factorization -/

/-- Inversion on one input mode: apply an output damping factor
solving for w - (d+d⁻¹), then apply 1-r⁻¹d⁻¹. -/
def wave (R : End) (d' damp : X → X) (f : Pair → X) (v : Pair) : X :=
  damp (f v) - d' (damp (f (adj R v)))

section

variable {R : End} {w : ℝ} {d d' damp : X → X} {f : Pair → X}

lemma wave_lin (R : End) (hd' : Lin d') (hk : Lin damp) (hf : Lin f) :
    Lin (wave R d' damp f) :=
  (hk.comp hf).sub (hd'.comp (hk.comp (hf.comp (lin_clm _))))

lemma wave_quad (R : End) (hd' : Lin d') (hk : Lin damp) (hf : Quad f) :
    Quad (wave R d' damp f) :=
  (hf.post hk).sub (((hf.pre _).post hk).post hd')

lemma wave_eq (hf : Mode R w f) (hr : R.det = 1)
    (hd : Lin d) (hi : ∀ x, d (d' x) = x) (hk : Lin damp) (v : Pair) :
    wave R d' damp f (R v) - d (wave R d' damp f v) =
      w • damp (f v) - (d (damp (f v)) + d' (damp (f v))) := by
  rw [wave, wave, hd.map_sub, hi, ← mul_apply_pair, adj_mul_cancel hr,
    one_apply_eq_self, ← hk.map_smul, ← hf, hk.map_add]
  abel

end

structure Apart (R S : End) : Prop where
  r2 : tr R ≠ 2
  p2 : tau R ≠ 2
  q2 : tau S ≠ 2
  pr : tau R ≠ tr R
  rq : tr R ≠ tau S
  pq : tau R ≠ tau S

/-! ## Planar output -/

def planeDamp (R : End) (w : ℝ) (v : Pair) : Pair :=
  (w - tr R)⁻¹ • v

def planeWave (R : End) (w : ℝ) (f : Pair → Pair) : Pair → Pair :=
  wave R (adj R) (planeDamp R w) f

def planeSolve (R : End) (f : Pair → Pair) (v : Pair) : Pair :=
  planeWave R 2 (radial f) v + planeWave R (tau R) (harmonic f) v

section

variable {f : Pair → Pair} {θ : ℝ} {S : End}

lemma planeDamp_lin (R : End) (w) : Lin (planeDamp R w) := Lin.id.smul _

lemma planeSolve_quad (R : End) (hf : Quad f) : Quad (planeSolve R f) :=
  (wave_quad R (lin_clm (adj R)) (planeDamp_lin R 2) (radial_quad f)).add
    (wave_quad R (lin_clm (adj R)) (planeDamp_lin R (tau R)) hf.harmonic)

lemma planeWave_eq {w : ℝ} {R : End} (hf : Mode R w f) (hr : R.det = 1)
    (hw : w ≠ tr R) (v : Pair) :
    planeWave R w f (R v) - R (planeWave R w f v) = f v := by
  rw [planeWave, wave_eq hf hr (lin_clm R) _ (planeDamp_lin ..), ← add_apply,
    add_adj, smul_apply, one_apply_eq_self, ← sub_smul, planeDamp,
    smul_inv_smul₀ (sub_ne_zero.mpr hw)]
  exact fun _ => by rw [← mul_apply_pair, mul_adj_cancel hr, one_apply_eq_self]

lemma planeSolve_eq (h : Apart (rot θ) S) (hf : Quad f) (v : Pair) :
    planeSolve (rot θ) f (rot θ v) - rot θ (planeSolve (rot θ) f v) = f v := by
  rw [planeSolve, planeSolve, map_add, add_sub_add_comm,
    planeWave_eq (modeRadial θ f) (det_rot θ) h.r2.symm,
    planeWave_eq (modeHarmonic θ hf) (det_rot θ) h.pr,
    harmonic, add_sub_cancel]

end

/-! ## Matrix output -/

/-- Anticommuting part. -/
def anti (M : End) : End := M - center M

def ad (S M : End) : End := S * M * adj S

def damp (S : End) (w : ℝ) (M : End) : End :=
  (w - 2)⁻¹ • center M + (w - tau S)⁻¹ • anti M

section

variable (M : End) (φ : ℝ)

lemma ad_lin (S) : Lin (ad S) :=
  (Lin.right_mul (adj S)).comp (Lin.left_mul S)

lemma ad_inverse {S : End} (hs : S.det = 1) : ad S (ad (adj S) M) = M := by
  rw [ad, ad, adj_adj, ← mul_assoc, ← mul_assoc, mul_adj_cancel hs,
    one_mul, mul_assoc, mul_adj_cancel hs, mul_one]

lemma damp_lin (S) (w) : Lin (damp S w) :=
  ((lin_clm center).smul _).add ((Lin.id.sub (lin_clm center)).smul _)

private lemma center_quarter : center (adj J * M * J) = center M := by
  rw [← rot_pi_div_two, center_conj]

private lemma anti_aux {N : End} (h : center N = 0) :
    N * J = -(J * N) := by
  have hc : (N + adj J * N * J) * J = J * (N + adj J * N * J) := by
    rw [add_mul, mul_assoc _ J J, J_mul_J, mul_add, ← mul_assoc J _ J,
      ← mul_assoc J (adj J) N, mul_adj_cancel det_J, one_mul, adj_J,
      neg_mul, neg_mul_neg, mul_one, add_comm]
  have hz : N + adj J * N * J = 0 := by
    rw [← center_fixed hc, map_add, center_quarter, h, add_zero]
  rw [eq_neg_iff_add_eq_zero, add_comm]
  calc
    _ = J * (N + adj J * N * J) := by
      rw [mul_add, ← mul_assoc J _ J, ← mul_assoc J (adj J), mul_adj_cancel det_J, one_mul]
    _ = _ := by rw [hz, mul_zero]

lemma anti_J : anti M * J = -(J * anti M) :=
  anti_aux (by rw [anti, map_sub, center_center, sub_self])

lemma ad_anti : ad (rot φ) (anti M) = (rot φ * rot φ) * anti M := by
  suffices h : anti M * adj (rot φ) = rot φ * anti M by
    rw [ad, mul_assoc, h, mul_assoc]
  rw [adj_rot, rot, rot, Real.cos_neg, Real.sin_neg, mul_add, add_mul,
    mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
    mul_one, one_mul, anti_J, neg_smul, smul_neg, neg_neg]

lemma modeAnti : ad (rot φ) (anti M) + ad (rot (-φ)) (anti M) =
    tau (rot φ) • anti M := by
  rw [ad_anti, ad_anti, ← add_mul, ← adj_rot, ← adj_mul, add_adj, smul_mul_assoc, one_mul]
  rfl

lemma ad_center : ad (rot φ) (center M) = center M := by
  rw [ad, ← center_rot, mul_assoc, mul_adj_cancel (det_rot φ), mul_one]

lemma damp_eq {w} (h : w ≠ tau (rot φ)) :
    w • damp (rot φ) w M -
      (ad (rot φ) (damp (rot φ) w M) + ad (adj (rot φ)) (damp (rot φ) w M)) =
      (w - 2) • (w - 2)⁻¹ • center M + anti M := by
  rw [damp, smul_add, adj_rot, (ad_lin _).map_add, (ad_lin _).map_add,
    add_add_add_comm (ad _ _), add_sub_add_comm]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [(ad_lin _).map_smul, (ad_lin _).map_smul, ad_center, ad_center, sub_smul, two_smul]
  · rw [(ad_lin _).map_smul, (ad_lin _).map_smul, ← smul_add, modeAnti,
      smul_comm _ (tau _), ← sub_smul, smul_inv_smul₀ (sub_ne_zero.mpr h)]

end

def matrixWave (R S : End) (w : ℝ) (f : Pair → End) : Pair → End :=
  wave R (ad (adj S)) (damp S w) f

def linearSolve (R S : End) (f : Pair → End) : Pair → End :=
  matrixWave R S (tr R) f

def quadSolve (R S : End) (f : Pair → End) (v : Pair) : End :=
  matrixWave R S 2 (radial f) v + matrixWave R S (tau R) (harmonic f) v

section

variable {f : Pair → End} {θ φ : ℝ}

lemma linearSolve_lin (R S) (hf : Lin f) : Lin (linearSolve R S f) :=
  wave_lin R (ad_lin (adj S)) (damp_lin S (tr R)) hf

lemma quadSolve_quad (R S) (hf : Quad f) : Quad (quadSolve R S f) :=
  (wave_quad R (ad_lin (adj S)) (damp_lin S 2) (radial_quad f)).add
    (wave_quad R (ad_lin (adj S)) (damp_lin S (tau R)) hf.harmonic)

local notation "R" => rot θ
local notation "S" => rot φ

lemma matrixWave_raw {w : ℝ} (hf : Mode R w f) (hw : w ≠ tau S) (v : Pair) :
    matrixWave R S w f (R v) - ad S (matrixWave R S w f v) =
      (w - 2) • (w - 2)⁻¹ • center (f v) + anti (f v) := by
  rw [matrixWave, wave_eq hf (det_rot θ) (ad_lin S)
    (fun _ => ad_inverse _ (det_rot φ)) (damp_lin ..), damp_eq _ φ hw]

lemma matrixWave_eq {w : ℝ} (hf : Mode R w f) (hw : w ≠ tau S) (hw' : w ≠ 2) (v : Pair) :
    matrixWave R S w f (R v) - ad S (matrixWave R S w f v) = f v := by
  rw [matrixWave_raw hf hw, smul_inv_smul₀ (sub_ne_zero.mpr hw'), anti, add_sub_cancel]

lemma linearSolve_eq (h : Apart R S) (hf : Lin f) (v : Pair) :
    linearSolve R S f (R v) - ad S (linearSolve R S f v) = f v :=
  matrixWave_eq (modeLin R hf) h.rq h.r2 v

lemma quadSolve_eq (h : Apart R S) (hf : Quad f) (v : Pair) :
    quadSolve R S f (R v) - ad S (quadSolve R S f v) =
      f v - radius v • center (avg f) := by
  rw [quadSolve, quadSolve, (ad_lin S).map_add, add_sub_add_comm,
    matrixWave_eq (modeHarmonic θ hf) h.pq h.p2, matrixWave_raw (modeRadial θ f) h.q2.symm,
    sub_self, zero_smul, zero_add, harmonic, anti, radial, map_smul]
  abel

end

/-! ## Vanishing when datum zero -/

lemma radial_zero : radial (fun _ => (0 : X)) = fun _ => 0 := by
  funext v
  simp [radial, avg]

lemma harmonic_zero : harmonic (fun _ => (0 : X)) = fun _ => 0 := by
  funext v
  simp [harmonic, radial_zero]

lemma wave_zero (R : End) {d k : X → X} (hd : Lin d) (hk : Lin k) :
    wave R d k (fun _ => 0) = fun _ => 0 := by
  funext v
  rw [wave, hk.map_zero, hd.map_zero, sub_self]

lemma planeSolve_zero (R) : planeSolve R (fun _ => 0) = fun _ => 0 := by
  funext v
  rw [planeSolve, planeWave, planeWave, radial_zero, harmonic_zero,
    wave_zero R (lin_clm _) (planeDamp_lin ..), wave_zero R (lin_clm _) (planeDamp_lin ..),
    add_zero]

lemma linearSolve_zero (R S) : linearSolve R S (fun _ => 0) = fun _ => 0 :=
  wave_zero R (ad_lin (adj S)) (damp_lin S (tr R))

/-! ## Open condition and target rotations -/

open Filter
open scoped Real ContDiff Topology

lemma smooth_tau {n : ℕ∞ω} : ContDiff ℝ n tau :=
  tr.contDiff.comp (contDiff_id.mul contDiff_id)

lemma Apart.eventually {ι : Type*} {l : Filter ι} {r s : ι → End} {R S}
    (h : Apart R S) (hr : Tendsto r l (𝓝 R)) (hs : Tendsto s l (𝓝 S)) :
    ∀ᶠ i in l, Apart (r i) (s i) := by
  have ha := (tr.continuous.tendsto R).comp hr
  have hb := ((smooth_tau (n := 0)).continuous.tendsto R).comp hr
  have hc := ((smooth_tau (n := 0)).continuous.tendsto S).comp hs
  filter_upwards [ha.eventually_ne h.r2, hb.eventually_ne h.p2, hc.eventually_ne h.q2,
    (hb.sub ha).eventually_ne (sub_ne_zero.mpr h.pr),
    (ha.sub hc).eventually_ne (sub_ne_zero.mpr h.rq),
    (hb.sub hc).eventually_ne (sub_ne_zero.mpr h.pq)]
    with i ha hb hc hd he hf
  exact ⟨ha, hb, hc, sub_ne_zero.mp hd, sub_ne_zero.mp he, sub_ne_zero.mp hf⟩

lemma apart_targets : Apart (rot (π/2)) (rot (π/3)) := by
  have h (θ) : tau (rot θ) = 2 * (2*cos θ ^2 - 1) := by
    rw [tau, ← rot_add, tr_rot, ← two_mul, Real.cos_two_mul]
  constructor <;> norm_num [h]

end

end OAI.MathematicalPhysics.NewtonianGravity.Two.F.Twist
