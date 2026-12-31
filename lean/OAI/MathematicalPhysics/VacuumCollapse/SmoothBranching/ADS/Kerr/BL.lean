module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorEllKerrBLAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Kerr.ExteriorEllKerrVacuum
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Unit-mass Kerr calculations

We derive the formula both in Cartesian and in polar coordinates. The latter
also verifies vacuum, invoking a calculation of the Ricci tensor in a pinned
form.

Also important are calculations at Schwarzschild, including an explicit
expression for Christoffel symbols.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Kerr.BL

set_option autoImplicit false

noncomputable section

section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix RealArith

open Ax _root_.Filter
open scoped _root_.Matrix Matrix.Norms.Elementwise _root_.ContDiff Topology
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ### Cartesian expression -/

variable (a : ℝ) (p : V 4)

def tang : Mat 4 4 := 1 - square dt - square (dr p)

lemma dot_four (u v : V 4) :
    u ⬝ᵥ v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 :=
  Fin.sum_univ_four _

lemma dr_eq :
    dr p = vec4 0 ((srad p)⁻¹ * p 1) ((srad p)⁻¹ * p 2) ((srad p)⁻¹ * p 3) := by
  apply ext4 <;> rfl

lemma dr_zero : dr p 0 = 0 := rfl

lemma dr_axis : dr p ⬝ᵥ axis p = 0 := by
  rw [dr_eq, axis, dot_four]
  simp only [vec4_0, vec4_1, vec4_2, vec4_3]
  rarith

lemma bil_sq (x v w : V 4) :
    bil (square x) v w = x ⬝ᵥ v * x ⬝ᵥ w := bil_vecMulVec x x v w

lemma bil_tang (v w : V 4) :
    bil (tang p) v w = v ⬝ᵥ w - v 0 * w 0 - dr p ⬝ᵥ v * dr p ⬝ᵥ w := by
  simp only [tang, sub_bil, bil_one, bil_sq, dt_dotProduct]

lemma sq_symm (x : V 4) : (square x).IsSymm := by
  rw [isSymm_iff_bil]
  intro v w
  rw [bil_sq, bil_sq, mul_comm]

lemma tang_symm : (tang p).IsSymm :=
  (Matrix.isSymm_one.sub (sq_symm _)).sub (sq_symm _)

lemma unit_symm : (unitAngular p).IsSymm :=
  (tang_symm p).smul _

lemma symm_bl : (bl a p).IsSymm :=
  (((sq_symm _).smul _).sub ((sq_symm _).smul _)).add (((unit_symm p).pull _).smul _)

lemma bil_unit (v w : V 4) :
    bil (unitAngular p) v w = (srad p ^ 2)⁻¹ * bil (tang p) v w :=
  smul_bil _ _ _ _

lemma axial_dot (v : V 4) :
    axialForm p ⬝ᵥ v = (srad p ^ 2)⁻¹ * (axis p ⬝ᵥ v) :=
  smul_dotProduct _ _ _

lemma gamma_dot (v : V 4) :
    gamma a p ⬝ᵥ v = v 0 - a * (axialForm p ⬝ᵥ v) := by
  rw [gamma, sub_dotProduct, dt_dotProduct, smul_dotProduct, smul_eq_mul]

lemma bil_unit_axis (v : V 4) :
    bil (unitAngular p) (axis p) v = axialForm p ⬝ᵥ v := by
  have h : axis p 0 = 0 := rfl
  rw [bil_unit, bil_tang, h, dr_axis, zero_mul, zero_mul, sub_zero, sub_zero, axial_dot]

lemma bil_unit_axis' (v : V 4) :
    bil (unitAngular p) v (axis p) = axialForm p ⬝ᵥ v := by
  rw [(unit_symm p).bil_comm, bil_unit_axis]

lemma vec_move (u v w : V 4) : Matrix.vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  rw [Matrix.vecMulVec_mulVec]
  exact funext fun i => mul_comm (u i) (v ⬝ᵥ w)

lemma adjust_move (v : V 4) :
    adjust a p *ᵥ v = v - ((a / sigma a p) * (gamma a p ⬝ᵥ v)) • axis p := by
  rw [adjust, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    vec_move, mul_smul]

variable {p}

lemma sigma_eq (hp : 0 < srad p) :
    sigma a p = srad p ^ 2 + a ^ 2 - a ^ 2 * (axialForm p ⬝ᵥ axis p) := by
  rw [sigma, axial_dot, axis, dot_four]
  simp only [vec4_0, vec4_1, vec4_2, vec4_3, div_pow]
  rarith [srad_sq p * (a^2 * (srad p^2)⁻¹),
    mul_inv_cancel₀ (pow_ne_zero 2 hp.ne') * (a^2)]

lemma eta_eq : eta 4 = 1 - (2:ℝ) • square dt := by
  apply bil_ext
  intro v w
  rw [bil_eta (m := 3), sub_bil, smul_bil, bil_one, bil_sq, dt_dotProduct, dt_dotProduct,
    dot_four]
  rw [dotProduct, Fin.sum_univ_three]
  change -(v 0 * w 0) + (v 1 * w 1 + v 2 * w 2 + v 3 * w 3) = _
  rarith

private lemma expand (s d θ τ f g r Y t h A a : ℝ)
    (hs : s ≠ 0) (hd : d = s - 2*r + a^2*A)
    (ht : θ = t - a*f) (hh : τ = h - a*g) :
    -(d/s) * (θ*τ) +
      s * (Y - a/s*τ*f - a/s*θ*(g - a/s*τ*A)) =
    s*Y - t*h + (2*r/s)*(θ*τ) + a^2*(f*g) := by
  have e : s*s⁻¹ = 1 := mul_inv_cancel₀ hs
  rarith [
    hd * (s⁻¹*θ*τ),
    e * (θ*τ + a*τ*f + a*θ*g - a^2*s⁻¹*θ*τ*A),
    ht * (τ + a*g), hh * t]

/-- Particularly simple form of the line element:
`-dt² + (σ/Δ) dr² + σ dΩ² + a² ax² + (2r/σ) γ²`. -/
lemma cart (hp : 0 < srad p) (v w : V 4) :
    bil (bl a p) v w =
      -(v 0 * w 0) +
      (sigma a p / delta a (srad p)) * (dr p ⬝ᵥ v * dr p ⬝ᵥ w) +
      sigma a p * bil (unitAngular p) v w +
      a^2 * (axialForm p ⬝ᵥ v * axialForm p ⬝ᵥ w) +
      (2 * srad p / sigma a p) * (gamma a p ⬝ᵥ v * gamma a p ⬝ᵥ w) := by
  have hd : delta a (srad p) =
      sigma a p - 2*srad p + a^2*(axialForm p ⬝ᵥ axis p) := by
    rw [delta, sigma_eq a hp]
    rarith
  dsimp only [bl]
  rw [add_bil, sub_bil, smul_bil, smul_bil, smul_bil, bil_sq, bil_sq,
    bil_pull, adjust_move, adjust_move, bil_sub_left, bil_smul_left,
    bil_sub_right, bil_sub_right, bil_smul_right, bil_smul_right,
    bil_unit_axis, bil_unit_axis, bil_unit_axis']
  rarith [expand _ _ _ _ _ _ _ (bil (unitAngular p) v w) _ _ _ _
    (sigma_pos a hp).ne' hd (gamma_dot a p v) (gamma_dot a p w)]

lemma degenerate (hp : srad p = 0) : bl a p = 0 := by
  have h : sigma a p = 0 := by simp [sigma, hp]
  simp [bl, h]

lemma cartM (hp : 0 < srad p) :
    bl a p = eta 4 +
      (2*srad p / sigma a p) • square (gamma a p) +
      (sigma a p / delta a (srad p) - 1) • square (dr p) +
      (sigma a p / srad p ^ 2 - 1) • tang p +
      (a^2) • square (axialForm p) := by
  apply bil_ext
  intro v w
  rw [cart a hp, eta_eq]
  simp only [add_bil, smul_bil, bil_sq, bil_unit, sub_bil, bil_one, dt_dotProduct,
    bil_tang]
  rarith

lemma delta0 (r : ℝ) : delta 0 r = r * (r - 2) := by
  unfold delta
  rarith

lemma bl_zero (hp : 2 < srad p) :
    bl 0 p = eta 4 + (2 / srad p) • square dt + (2 / (srad p - 2)) • square (dr p) := by
  have hr : 0 < srad p := by rarith [hp]
  have hd := sub_ne_zero.mpr hp.ne'
  have h : sigma 0 p = srad p ^ 2 := by simp [sigma]
  have h₁ : srad p ^ 2 / delta 0 (srad p) - 1 = 2 / (srad p - 2) := by
    rw [delta0, sq, mul_div_mul_left _ _ hr.ne']
    rarith [mul_inv_cancel₀ hd]
  have h₂ : 2 * srad p / srad p ^ 2 = 2 / srad p := by
    rw [sq, mul_div_mul_right _ _ hr.ne']
  rw [cartM 0 hr, h, h₁, h₂, div_self (pow_ne_zero _ hr.ne')]
  simp [gamma]

/-! ### Symmetries -/

variable (p)

lemma time (t : ℝ) : bl a (shiftT t p) = bl a p := by
  have hs : sigma a (shiftT t p) = sigma a p := by
    rw [sigma, sigma, srad_shiftT]
    rfl
  have hr : dr (shiftT t p) = dr p := by rw [dr, dr, srad_shiftT, sp_shiftT]
  have h : axis (shiftT t p) = axis p := rfl
  simp only [bl, gamma, axialForm, adjust, unitAngular, srad_shiftT, hs, hr, h]

lemma dr_dot (v : V 4) :
    dr p ⬝ᵥ v = (srad p)⁻¹ * (p ⬝ᵥ v - p 0 * v 0) := by
  rw [dr_eq, dot_four, dot_four]
  simp only [vec4_0, vec4_1, vec4_2, vec4_3]
  rarith

lemma rot_dot (z : ℝ) (v w : V 4) :
    rot z v ⬝ᵥ rot z w = v ⬝ᵥ w := by
  simp only [rot, dot_four, vec4_0, vec4_1, vec4_2, vec4_3]
  rarith [Real.sin_sq_add_cos_sq z * (v 1 * w 1 + v 2 * w 2)]

lemma axis_rot (z : ℝ) : axis (rot z p) = rot z (axis p) := by
  apply ext4 <;>
    simp only [axis, rot, vec4_0, vec4_1, vec4_2, vec4_3] <;> rarith

lemma rot_bil (z : ℝ) (v w : V 4) :
    bil (bl a (rot z p)) (rot z v) (rot z w) = bil (bl a p) v w := by
  rcases (srad_nonneg p).eq_or_lt with h|h
  · rw [degenerate a h.symm, degenerate a ((srad_rot _ _).trans h.symm), zero_bil, zero_bil]
  have h' : 0 < srad (rot z p) := by rwa [srad_rot]
  have hs : sigma a (rot z p) = sigma a p := by rw [sigma, sigma, srad_rot]; rfl
  have hz (v : V 4) : rot z v 0 = v 0 := rfl
  simp only [cart a h', cart a h, hs, bil_unit, bil_tang, dr_dot, gamma_dot, axial_dot,
    srad_rot, axis_rot, hz, rot_dot]

lemma toric_bl : ToricAt (bl a) p where
  time := time a p
  axial z := by
    have e : rotM z * bl a p * (rotM z)ᵀ = pull (bl a p) (rotM (-z)) := by
      rw [pull, transpose_rotM, transpose_rotM, neg_neg]
    rw [e]
    apply bil_ext
    intro v w
    rw [bil_pull, rotM_mulVec, rotM_mulVec, ← rot_bil a p z,
      rot_rot_neg, rot_rot_neg]

lemma rev_dot (v w : V 4) :
    rev v ⬝ᵥ rev w = v ⬝ᵥ w := by
  simp only [rev, dot_four, vec4_0, vec4_1, vec4_2, vec4_3]
  rarith

lemma axis_rev : axis (rev p) = -rev (axis p) := by
  apply ext4 <;>
    simp only [axis, rev, Pi.neg_apply, vec4_0, vec4_1, vec4_2, vec4_3] <;> rarith

lemma rev_bil (v w : V 4) :
    bil (bl a (rev p)) (rev v) (rev w) = bil (bl a p) v w := by
  rcases (srad_nonneg p).eq_or_lt with h|h
  · rw [degenerate a h.symm, degenerate a ((srad_rev _).trans h.symm), zero_bil, zero_bil]
  have h' : 0 < srad (rev p) := by rwa [srad_rev]
  have hs : sigma a (rev p) = sigma a p := by
    rw [sigma, sigma, srad_rev, rev, vec4_3, neg_div, neg_sq]
  have hz (v : V 4) : rev v 0 = -v 0 := rfl
  have hr (v : V 4) : axialForm (rev p) ⬝ᵥ rev v = -(axialForm p ⬝ᵥ v) := by
    rw [axial_dot, axial_dot, axis_rev, neg_dotProduct, rev_dot, srad_rev, mul_neg]
  have hg (v : V 4) : gamma a (rev p) ⬝ᵥ rev v = -(gamma a p ⬝ᵥ v) := by
    rw [gamma_dot, gamma_dot, hz, hr]
    rarith
  simp only [cart a h', cart a h, hs, bil_unit, bil_tang, dr_dot, hr, hg,
    srad_rev, hz, neg_mul_neg, rev_dot]

lemma rev_bl : ReversibleAt (bl a) p := by
  have e : revM * bl a p * revM = pull (bl a p) revM := by rw [pull, transpose_revM]
  rw [ReversibleAt, e]
  apply bil_ext
  intro v w
  rw [bil_pull, revM_mulVec, revM_mulVec, ← rev_bil a p, rev_rev, rev_rev]

/-! ### Spacelike slices -/

variable {a p}

lemma dot_nonneg (v : V 4) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

lemma dr_sq (hp : 0 < srad p) : dr p ⬝ᵥ dr p = 1 := by
  rw [dr_eq, dot_four]
  simp only [vec4_0, vec4_1, vec4_2, vec4_3]
  rarith [srad_sq p * ((srad p)⁻¹ ^ 2),
    congrArg (fun x : ℝ => x^2) (mul_inv_cancel₀ hp.ne')]

lemma tang_nonneg (hp : 0 < srad p) {v : V 4} (hv : v 0 = 0) :
    0 ≤ bil (tang p) v v := by
  have h := dot_nonneg (v - (dr p ⬝ᵥ v) • dr p)
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, dotProduct_comm v (dr p), dr_sq hp] at h
  rw [bil_tang, hv]
  rarith [h]

lemma positive (ha : |a| < 1) (hr : rplus a < srad p)
    (v : V 4) (hv : v 0 = 0) (hne : v ≠ 0) : 0 < bil (bl a p) v v := by
  have hp := (rplus_pos a).trans hr
  have hs := sigma_pos a hp
  have h₁ : srad p ^ 2 ≤ sigma a p :=
    le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have h₂ : delta a (srad p) ≤ sigma a p := by
    apply le_trans _ h₁
    rw [delta]
    rarith [one_le_rplus a, hr, one_sub_sq_pos ha]
  have h₃ : 0 ≤ sigma a p / srad p ^ 2 - 1 :=
    sub_nonneg.mpr ((one_le_div (sq_pos_of_pos hp)).mpr h₁)
  have h₄ : 0 ≤ sigma a p / delta a (srad p) - 1 :=
    sub_nonneg.mpr ((one_le_div (delta_pos ha hr)).mpr h₂)
  have h : 0 < v ⬝ᵥ v :=
    (dot_nonneg v).lt_of_ne' (mt dotProduct_self_eq_zero.mp hne)
  rw [cartM a hp, eta_eq]
  simp only [add_bil, sub_bil, smul_bil, bil_sq, bil_one, dt_dotProduct, hv]
  rarith [h,
    h₃ * tang_nonneg hp hv,
    h₄ * sq_nonneg (dr p ⬝ᵥ v),
    div_pos (mul_pos zero_lt_two hp) hs * sq_nonneg (gamma a p ⬝ᵥ v),
    sq_nonneg a * sq_nonneg (axialForm p ⬝ᵥ v)]

lemma dr_dt (p : V 4) : dr p ⬝ᵥ dt = 0 := by rw [dotProduct_comm, dt_dotProduct, dr_zero]

lemma sliced_bl (ha : |a| < 1) (hr : rplus a < srad p) : Sliced (bl a p) := by
  have hp := (rplus_pos a).trans hr
  have hs := sigma_pos a hp
  have hd := delta_pos ha hr
  let v := (srad p ^ 2 + a^2) • dt + a • axis p
  refine sliced_of_pos (u := v) (symm_bl ..) ?_ (positive ha hr)
  have hz : axis p 0 = 0 := rfl
  have ht : axialForm p ⬝ᵥ dt = 0 := by
    rw [axial_dot, dotProduct_comm, dt_dotProduct, hz, mul_zero]
  have hrad : dr p ⬝ᵥ v = 0 := by simp [v, dr_axis, dr_dt]
  have hg : gamma a p ⬝ᵥ v = sigma a p := by
    rw [gamma_dot, sigma_eq a hp]
    simp only [v, Pi.add_apply, Pi.smul_apply, hz, dt_zero, dotProduct_add,
      dotProduct_smul, smul_eq_mul, ht]
    rarith
  have hadj : adjust a p *ᵥ v = (srad p ^ 2 + a^2) • dt := by
    rw [adjust_move, hg, div_mul_cancel₀ _ hs.ne', add_sub_cancel_right]
  dsimp only [bl]
  rw [add_bil, sub_bil, smul_bil, smul_bil, smul_bil, bil_sq, bil_sq,
    bil_pull, hadj, bil_smul_smul, bil_unit, bil_tang, dr_dt, dt_dotProduct, dt_zero, hrad, hg]
  rarith [div_pos hd hs * sq_pos_of_pos hs]

/-! ### Polar coordinates -/

open Real (cos sin)
variable (q : V 4)

def J (v : V 4) : V 4 := polarJac q *ᵥ v

lemma J_eq (v : V 4) :
    J q v = rot (q 1) (vec4
      (v 0)
      (cos (q 3) * v 2 - sin (q 3) * q 2 * v 3)
      (q 2 * cos (q 3) * v 1)
      (sin (q 3) * v 2 + cos (q 3) * q 2 * v 3)) := by
  apply ext4 <;>
    simp only [J, Matrix.mulVec, polarJac, rows4_0, rows4_1, rows4_2, rows4_3, dot_four,
      rot, vec4_0, vec4_1, vec4_2, vec4_3] <;> rarith

lemma J_zero (v : V 4) : J q v 0 = v 0 := by rw [J_eq]; rfl

lemma J_dot (v w : V 4) :
    J q v ⬝ᵥ J q w =
      v 0 * w 0 + v 2 * w 2 + q 2 ^ 2 * (cos (q 3)^2 * (v 1 * w 1) + v 3 * w 3) := by
  rw [J_eq, J_eq, rot_dot, dot_four]
  simp only [vec4_0, vec4_1, vec4_2, vec4_3]
  rarith [Real.sin_sq_add_cos_sq (q 3) * (v 2 * w 2 + q 2 ^ 2 * (v 3 * w 3))]

lemma J_polar : J q (vec4 (q 0) 0 (q 2) 0) = polar q := by
  rw [J_eq, polar_eq, rot]
  apply ext4 <;> simp only [vec4_0, vec4_1, vec4_2, vec4_3] <;> rarith

lemma J_axis : J q (vec4 0 1 0 0) = axis (polar q) := by
  rw [J_eq, polar_eq, rot, axis]
  apply ext4 <;> simp only [vec4_0, vec4_1, vec4_2, vec4_3] <;> rarith

variable {q}

lemma radial_J (hq : q ∈ polarDom) (v : V 4) :
    dr (polar q) ⬝ᵥ J q v = v 2 := by
  rw [dr_dot, srad_polar hq, polar_zero, ← J_polar, J_dot, J_zero]
  simp only [vec4_0, vec4_1, vec4_2, vec4_3]
  rarith [mul_inv_cancel₀ hq.1.ne' * (v 2)]

lemma angular_J (hq : q ∈ polarDom) (v w : V 4) :
    bil (unitAngular (polar q)) (J q v) (J q w) =
      cos (q 3)^2 * (v 1 * w 1) + v 3 * w 3 := by
  rw [bil_unit, bil_tang, J_dot, J_zero, J_zero, radial_J hq, radial_J hq, srad_polar hq]
  rarith [mul_inv_cancel₀ (pow_ne_zero 2 hq.1.ne') * (cos (q 3)^2 * (v 1 * w 1) + v 3 * w 3)]

lemma axial_J (hq : q ∈ polarDom) (v : V 4) :
    axialForm (polar q) ⬝ᵥ J q v = cos (q 3)^2 * v 1 := by
  rw [← bil_unit_axis, ← J_axis, angular_J hq]
  simp

lemma bil_polarMatrix (A B D R S : ℝ) (v w : V 4) :
    bil (polarMatrix A B D R S) v w =
      A * (v 0 * w 0) + B * (v 0 * w 1 + v 1 * w 0) + D * (v 1 * w 1) +
      R * (v 2 * w 2) + S * (v 3 * w 3) := by
  simp only [bil, polarMatrix, Matrix.mulVec, dot_four, rows4_0, rows4_1, rows4_2, rows4_3,
    vec4_0, vec4_1, vec4_2, vec4_3]
  rarith

lemma pullback_bl (a : ℝ) (hq : q ∈ polarDom) :
    Coord.pullback polar (bl a) q = polarBL a q := by
  apply bil_ext
  intro v w
  have hp : 0 < srad (polar q) := by rw [srad_polar hq]; exact hq.1
  rw [Coord.pullback, jacmat_polar, bil_pull]
  change bil _ (J q v) (J q w) = _
  dsimp only [polarBL]
  simp only [cart a hp, J_zero, srad_polar hq, sigma_polar a hq, radial_J hq, gamma_dot,
    angular_J hq, axial_J hq, bil_polarMatrix]
  rarith [sigmaPolar_eq a (q 2) (q 3) * (cos (q 3)^2 * (v 1 * w 1))]

lemma polar_line (a : ℝ) (hq : q ∈ polarDom) (v w : V 4) :
    bil (polarBL a q) v w = line a (q 2) (q 3) v w := by
  let r := q 2
  let m := r^2 + a^2
  let c := cos (q 3)^2
  let s := sigmaPolar a r (q 3)
  let d := delta a r
  have hs : s = m - a^2*c := sigmaPolar_eq ..
  have hd : d = m - 2*r := by dsimp [d,m,delta]; rarith
  have he : s*s⁻¹ = 1 := mul_inv_cancel₀ (sigmaPolar_pos a hq.1 _).ne'
  have e₁ : -1 + 2*r/s = -d/s + c/s*a^2 := by
    rarith [hd * s⁻¹, hs * s⁻¹, he]
  have e₂ : -(2*r/s)*a*c = d/s*a*c - c/s*m*a := by
    rarith [hd * (s⁻¹*a*c)]
  have e₃ : (m + 2*r/s*a^2*c)*c = -(d/s)*(a*c)^2 + c/s*m^2 := by
    rarith [he * (m*c), hd * (s⁻¹ * (a*c)^2), hs * (s⁻¹*m*c)]
  dsimp only [polarBL, line, theta, psi]
  rw [bil_polarMatrix, e₁, e₂, e₃]
  dsimp only [m,s,r,d,c]
  rarith

lemma det_block (a r y : ℝ) (hr : 0 < r) :
    let g := 2*r/sigmaPolar a r y
    let c := cos y ^ 2
    (-1 + g) * (r^2 + a^2 + g*a^2*c) - (g*a)^2*c = -delta a r := by
  dsimp only [delta]
  rarith [sigmaPolar_eq a r y * (2*r/sigmaPolar a r y),
    mul_inv_cancel₀ (sigmaPolar_pos a hr y).ne' * (2*r)]

lemma det_pm (A B D R S : ℝ) :
    (polarMatrix A B D R S).det = (A*D - B^2)*R*S := by
  let m := polarMatrix A B D R S
  rw [Matrix.det_succ_row _ 3, Fin.sum_univ_four]
  have h : (m.submatrix (3 : Fin 4).succAbove (3 : Fin 4).succAbove).det = (A*D-B^2)*R := by
    rw [Matrix.det_fin_three]
    change A*D*R - A*0*0 - B*B*R + B*0*0 + 0*B*0 - 0*D*0 = _
    rarith
  rw [h]
  simp only [polarMatrix, rows4_3, vec4_0, vec4_1, vec4_2, vec4_3,
    mul_zero, zero_mul, zero_add]
  change (-1:ℝ)^6 * S * _ = _
  rarith

lemma det_polarBL (ha : |a| < 1) (hq : q ∈ polarDom) (hr : rplus a < q 2) :
    (polarBL a q).det = -((sigmaPolar a (q 2) (q 3) * cos (q 3)) ^ 2) := by
  dsimp only [polarBL]
  rw [det_pm]
  have h := det_block a (q 2) (q 3) hq.1
  dsimp only at h
  rarith [h *
    (cos (q 3)^2 * sigmaPolar a (q 2) (q 3)^2 / delta a (q 2)),
    mul_inv_cancel₀ (delta_pos ha hr).ne' *
    (cos (q 3)^2 * sigmaPolar a (q 2) (q 3)^2)]

lemma pm_apply (A B D R S : ℝ) (v : V 4) :
    polarMatrix A B D R S *ᵥ v =
    vec4 (A*v 0 + B*v 1) (B*v 0 + D*v 1) (R*v 2) (S*v 3) := by
  apply ext4 <;>
    simp only [polarMatrix, Matrix.mulVec, dot_four, rows4_0, rows4_1, rows4_2, rows4_3,
      vec4_0, vec4_1, vec4_2, vec4_3, zero_mul, add_zero, zero_add]

lemma pm_inverse (A B D : ℝ) {s d c : ℝ} (hs : s ≠ 0) (hd : d ≠ 0) (hc : c ≠ 0)
    (h : A*D - B^2*c = -d) :
    (polarMatrix A (B*c) (D*c) (s/d) s)⁻¹ =
      polarMatrix (-D/d) (B/d) (-A/(d*c)) (d/s) s⁻¹ := by
  apply Matrix.inv_eq_right_inv
  apply bil_ext
  intro u v
  rw [bil_one, bil]
  congr 1
  rw [← Matrix.mulVec_mulVec, pm_apply, pm_apply]
  have e : -A/(d*c) = -A/d/c := (div_div _ _ _).symm
  rw [e]
  have hd' := mul_inv_cancel₀ hd
  have hc' := mul_inv_cancel₀ hc
  have hs' := mul_inv_cancel₀ hs
  apply ext4 <;> simp only [vec4_0, vec4_1, vec4_2, vec4_3]
  · rarith [h * (v 0 / d), hd' * v 0, hc' * (A*B/d*v 1)]
  · rarith [h * (v 1 / d), hd' * v 1, hc' * (A*D/d*v 1)]
  · rarith [hd' * (v 2 * s * s⁻¹), hs' * v 2]
  · rarith [hs' * v 3]

lemma inv_polarBL (ha : |a| < 1) (hq : q ∈ polarDom) (hr : rplus a < q 2) :
    (polarBL a q)⁻¹ = polarInvBL a q := by
  dsimp only [polarBL, polarInvBL]
  have e (t : ℝ) : 1 - t = -(-1 + t) := by rarith
  rw [e]
  apply pm_inverse _ _ _ (sigmaPolar_pos a hq.1 _).ne' (delta_pos ha hr).ne'
    (pow_ne_zero _ (cos_pos hq).ne')
  rw [neg_mul, neg_sq]
  exact det_block a _ _ hq.1

/-! ### Smoothness and determinant -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}

lemma cd_sq {f : E → V 4} (h : ContDiffAt ℝ ω f x) :
    ContDiffAt ℝ ω (fun y => square (f y)) x := by
  apply contDiffAt_matrix.mpr
  intro i j
  exact (contDiffAt_pi.mp h i).mul (contDiffAt_pi.mp h j)

variable {P : E → V 4} (hP : ContDiffAt ℝ ω P x) (hp : 0 < srad (P x))
include hP hp

lemma cd_tang : ContDiffAt ℝ ω (fun y => tang (P y)) x :=
  contDiffAt_const.sub (cd_sq ((contDiffAt_dr hp).fun_comp x hP))

lemma cd_axial : ContDiffAt ℝ ω (fun y => axialForm (P y)) x :=
  ((((contDiffAt_srad hp).fun_comp x hP).pow 2).inv (pow_ne_zero _ hp.ne')).smul
    (contDiff_axis.contDiffAt.fun_comp x hP)

variable {A : E → ℝ} (hA : ContDiffAt ℝ ω A x)
include hA

lemma cd_gamma : ContDiffAt ℝ ω (fun y => gamma (A y) (P y)) x :=
  contDiffAt_const.sub (hA.smul (cd_axial hP hp))

lemma cd_sigma : ContDiffAt ℝ ω (fun y => sigma (A y) (P y)) x :=
  let hr := (contDiffAt_srad hp).fun_comp x hP
  (hr.pow 2).add ((hA.pow 2).mul (((contDiffAt_pi.mp hP 3).div hr hp.ne').pow 2))

lemma cd_bl (hd : delta (A x) (srad (P x)) ≠ 0) :
    ContDiffAt ℝ ω (fun y => bl (A y) (P y)) x := by
  have hr := (contDiffAt_srad hp).fun_comp x hP
  have hs := cd_sigma hP hp hA
  have hd' : ContDiffAt ℝ ω (fun y => delta (A y) (srad (P y))) x :=
    ((hr.pow 2).sub (contDiffAt_const.mul hr)).add (hA.pow 2)
  refine ContDiffAt.congr_of_eventuallyEq
    (f := fun y => eta 4 +
      (2*srad (P y) / sigma (A y) (P y)) • square (gamma (A y) (P y)) +
      (sigma (A y) (P y) / delta (A y) (srad (P y)) - 1) • square (dr (P y)) +
      (sigma (A y) (P y) / srad (P y) ^ 2 - 1) • tang (P y) +
      (A y ^ 2) • square (axialForm (P y))) ?_ ?_
  · refine (((contDiffAt_const.add ?_).add ?_).add ?_).add ?_
    · exact (((contDiffAt_const.mul hr).div hs (sigma_pos _ hp).ne')).smul
        (cd_sq (cd_gamma hP hp hA))
    · exact ((hs.div hd' hd).sub contDiffAt_const).smul
        (cd_sq ((contDiffAt_dr hp).fun_comp x hP))
    · exact ((hs.div (hr.pow 2) (pow_ne_zero _ hp.ne')).sub contDiffAt_const).smul
        (cd_tang hP hp)
    · exact (hA.pow 2).smul (cd_sq (cd_axial hP hp))
  · filter_upwards [hr.continuousAt.eventually (lt_mem_nhds hp)] with y hy
    exact cartM _ hy

end

lemma contDiffAt_bl (ha : |a| < 1) (hr : rplus a < srad p) :
    ContDiffAt ℝ ω (Function.uncurry bl) (a, p) :=
  cd_bl contDiffAt_snd ((rplus_pos a).trans hr) contDiffAt_fst (delta_pos ha hr).ne'

lemma cd_bl_const (ha : |a| < 1) (hr : rplus a < srad p) :
    ContDiffAt ℝ ω (bl a) p :=
  cd_bl contDiffAt_id ((rplus_pos a).trans hr) contDiffAt_const (delta_pos ha hr).ne'

lemma extend {E : Type} [TopologicalSpace E] [T2Space E]
    {f g : V 4 → E} (hf : ContinuousAt f p) (hg : ContinuousAt g p)
    (hr : rplus a < srad p)
    (h : ∀ q ∈ polarDom, rplus a < q 2 → f (polar q) = g (polar q)) : f p = g p := by
  let u : ℝ → V 4 := fun t => p + (t - p 1) • vec4 0 1 0 0
  have hu : Tendsto u (𝓝[>] (p 1)) (𝓝 p) := by
    have e : u (p 1) = p := by simp [u]
    have hc : Continuous u :=
      continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)
    nth_rw 3 [← e]
    exact hc.continuousWithinAt
  have hne : ∀ᶠ t in 𝓝[>] (p 1), t ≠ 0 := by
    by_cases he : p 1 = 0
    · rw [he]
      exact (show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).mono fun _ (ht : (0:ℝ) < _) => ht.ne'
    exact eventually_nhdsWithin_of_eventually_nhds (eventually_ne_nhds he)
  apply tendsto_nhds_unique_of_eventuallyEq (hf.tendsto.comp hu) (hg.tendsto.comp hu)
  filter_upwards [hne, hu.eventually
    (continuous_srad.continuousAt.eventually (lt_mem_nhds hr))] with t ht hrt
  have hu1 : u t 1 ≠ 0 := by simpa [u, add_comm] using ht
  have hc : 0 < cylrad (u t) :=
    Real.sqrt_pos_of_pos (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hu1) (sq_nonneg _))
  obtain ⟨q,hq,he⟩ := exists_polar hc
  change f (u t) = g (u t)
  rw [← he]
  exact h q hq (by rw [← srad_polar hq, he]; exact hrt)

lemma det_bl (ha : |a| < 1) (hr : rplus a < srad p) :
    (bl a p).det = -((sigma a p / srad p ^ 2) ^ 2) := by
  have hp := (rplus_pos a).trans hr
  have hσ : ContDiffAt ℝ ω (sigma a) p := cd_sigma contDiffAt_id hp contDiffAt_const
  refine extend (cd_bl_const ha hr).continuousAt.matrix_det
    (((hσ.continuousAt.div (continuous_srad.continuousAt.pow 2)
      (pow_ne_zero _ hp.ne')).pow 2).neg) hr ?_
  intro q hq hr'
  change _ = -((sigma a (polar q) / srad (polar q) ^ 2) ^ 2)
  rw [sigma_polar a hq, srad_polar hq]
  apply mul_left_cancel₀ (pow_ne_zero 2 (det_polar_ne hq))
  rw [← det_pull, ← Coord.pullback, pullback_bl a hq, det_polarBL ha hq hr',
    jacmat_polar, det_polarJac]
  field_simp [hq.1.ne']

lemma metric_bl (ha : |a| < 1) (hr : rplus a < srad p) :
    Coord.IsMetricAt ω (bl a) p where
  contDiffAt := cd_bl_const ha hr
  eventually_isSymm := Eventually.of_forall (symm_bl a)
  det_ne := by
    rw [det_bl ha hr]
    have hp := (rplus_pos a).trans hr
    exact neg_ne_zero.mpr (pow_ne_zero _
      (div_ne_zero (sigma_pos a hp).ne' (pow_ne_zero _ hp.ne')))

lemma ricci_bl [CurvatureAPI] (ha : |a| < 1) (hr : rplus a < srad p) :
    Coord.ricci (bl a) p = 0 := by
  have hc := (metric_bl ha hr).ricci_contDiffAt (s := ω) le_top
  refine extend hc.continuousAt continuousAt_const hr ?_
  intro q hq hr'
  have hm : Coord.IsMetricAt 2 (bl a) (polar q) :=
    (metric_bl ha (by rwa [srad_polar hq])).of_le le_top
  have hd := det_polar_ne hq
  apply (pull_eq_iff hd).mp
  rw [zero_pull]
  change Coord.pullback polar (Coord.ricci (bl a)) q = 0
  rw [← hm.ricci_pullback contDiff_polar.contDiffAt hd]
  refine vacuum_line a q (sigmaPolar_pos a hq.1 _) (delta_pos ha hr') (cos_pos hq).ne'
    _ (hm.pullback contDiff_polar.contDiffAt hd) ?_
  filter_upwards [isOpen_polarDom.mem_nhds hq] with y hy u v
  rw [pullback_bl a hy, polar_line a hy]

public theorem provider [CurvatureAPI] : BLTheory where
  toric_bl := toric_bl
  rev_bl := rev_bl
  symm_bl := symm_bl
  bl_zero := bl_zero
  pullback_bl _ hq _ := pullback_bl _ hq
  inv_polarBL := inv_polarBL
  det_polarBL := det_polarBL
  contDiffAt_bl := contDiffAt_bl
  det_bl := det_bl
  metric_bl := metric_bl
  sliced_bl := sliced_bl
  ricci_bl := ricci_bl

/-! ### Asymptotic flatness -/

section

def d (a z : ℝ) (x : V 4) : ℝ :=
  srad x ^ 2 - 2 * z * srad x + (z*a)^2

def b (x : V 4) : ℝ := (x 3 / srad x)^2

def tail (a z : ℝ) (x : V 4) : Mat 4 4 :=
  (2*srad x / sigma (z*a) x) • square (gamma (z*a) x) +
  ((2*srad x + z*a^2*(b x - 1)) / d a z x) • square (dr x) +
  (z*a^2*b x / srad x ^ 2) • tang x +
  (z*a^2) • square (axialForm x)

variable {x : V 4} {z : ℝ}

lemma d_pos (a : ℝ) (h : 2 * |z| < srad x) : 0 < d a z x := by
  have h₁ : 0 < srad x := by rarith [h, abs_nonneg z]
  have h₂ : 2*z < srad x := by rarith [le_abs_self z, h]
  rw [d]
  rarith [h₁ * h₂, sq_nonneg (z*a)]

lemma cd_tail (a : ℝ) (h : 2 * |z| < srad x) :
    ContDiffAt ℝ ω (fun w : ℝ × ℝ × V 4 => tail w.1 w.2.1 w.2.2) (a,z,x) := by
  have hp : 0 < srad x := by rarith [h, abs_nonneg z]
  have ha : ContDiffAt ℝ ω Prod.fst (a,z,x) := contDiffAt_fst
  have hz : ContDiffAt ℝ ω (fun w : ℝ × ℝ × V 4 => w.2.1) (a,z,x) :=
    contDiffAt_snd.fst
  have hx : ContDiffAt ℝ ω (fun w : ℝ × ℝ × V 4 => w.2.2) (a,z,x) :=
    contDiffAt_snd.snd
  have hr : ContDiffAt ℝ ω (fun w : ℝ × ℝ × V 4 => srad w.2.2) (a,z,x) :=
    (contDiffAt_srad hp).fun_comp _ hx
  have hc := hz.mul (ha.pow 2)
  have hb : ContDiffAt ℝ ω (fun w : ℝ × ℝ × V 4 => b w.2.2) (a,z,x) :=
    (((contDiffAt_pi.mp hx) 3).div hr hp.ne').pow 2
  have hd : ContDiffAt ℝ ω (fun w : ℝ × ℝ × V 4 => d w.1 w.2.1 w.2.2) (a,z,x) :=
    ((hr.pow 2).sub ((contDiffAt_const.mul hz).mul hr)).add ((hz.mul ha).pow 2)
  unfold tail
  apply ContDiffAt.add
  · apply ContDiffAt.add
    · apply ContDiffAt.add
      · exact ((contDiffAt_const.mul hr).div (cd_sigma hx hp (hz.mul ha))
          (sigma_pos _ hp).ne').smul (cd_sq (cd_gamma hx hp (hz.mul ha)))
      · exact (((contDiffAt_const.mul hr).add (hc.mul (hb.sub contDiffAt_const))).div
          hd (d_pos a h).ne').smul (cd_sq ((contDiffAt_dr hp).fun_comp _ hx))
    · exact ((hc.mul hb).div (hr.pow 2) (pow_ne_zero _ hp.ne')).smul (cd_tang hx hp)
  · exact hc.smul (cd_sq (cd_axial hx hp))

lemma sq_smul (z : ℝ) (v : V 4) : square (z • v) = (z^2) • square v := by
  apply Matrix.ext
  intro i j
  change z * v i * (z * v j) = z^2 * (v i * v j)
  rarith

lemma tail_eq (a : ℝ) (h : 2 * |z| < srad x) (hz : 0 < z) :
    bl a (z⁻¹ • x) = eta 4 + z • tail a z x := by
  have hp : 0 < srad x := by rarith [h, abs_nonneg z]
  have ez := mul_inv_cancel₀ hz.ne'
  have ez' : z^2 * z⁻¹^2 = 1 := by rw [← mul_pow, ez, one_pow]
  let y := z⁻¹ • x
  have hr : srad y = z⁻¹ * srad x := by
    rw [srad, sp_smul, rad_smul, abs_of_pos (inv_pos.mpr hz)]
  have hpy : 0 < srad y := hr.symm ▸ mul_pos (inv_pos.mpr hz) hp
  have hd : z^2 * delta a (srad y) = d a z x := by
    rw [delta, d, hr]
    rarith [ez' * (srad x^2), ez * (z * srad x)]
  have hs : z^2 * sigma a y = sigma (z*a) x := by
    have he : y 3 = z⁻¹ * x 3 := rfl
    rw [sigma, sigma, he, hr, mul_div_mul_left _ _ (inv_ne_zero hz.ne')]
    rarith [ez' * (srad x^2)]
  have hn : dr y = dr x := by
    rw [dr, hr, sp_smul, smul_smul, mul_inv_rev, inv_inv,
      mul_assoc, ez, mul_one]
    rfl
  have ha : axialForm y = z • axialForm x := by
    have hy : axis y = z⁻¹ • axis x := by
      apply ext4 <;> simp [axis, y]
    rw [axialForm, axialForm, hy, hr, mul_pow, mul_inv_rev, inv_pow, inv_inv,
      smul_smul, smul_smul]
    congr 1
    rarith [ez * (z * (srad x ^ 2)⁻¹)]
  have ht : tang y = tang x := by rw [tang, hn]; rfl
  have hg : gamma a y = gamma (z*a) x := by
    rw [gamma, gamma, ha, smul_smul, mul_comm a z]
  have he₁ : 2*srad y / sigma a y = z * (2*srad x / sigma (z*a) x) := by
    rw [← mul_div_mul_left _ _ (pow_ne_zero 2 hz.ne'), hs, hr]
    rarith [ez * (z*2*srad x / sigma (z*a) x)]
  have he₂ : sigma a y / delta a (srad y) - 1 =
      z * ((2*srad x + z*a^2*(b x - 1)) / d a z x) := by
    rw [← mul_div_mul_left _ _ (pow_ne_zero 2 hz.ne'), hs, hd, sigma, b]
    have h' := mul_inv_cancel₀ (d_pos a h).ne'
    unfold d at h' ⊢
    rarith [h']
  have he₃ : sigma a y / srad y ^ 2 - 1 =
      z * (z*a^2*b x / srad x ^ 2) := by
    rw [← mul_div_mul_left _ _ (pow_ne_zero 2 hz.ne'), hs, hr, mul_pow,
      ← mul_assoc, ez', one_mul, sigma, b]
    rarith [mul_inv_cancel₀ (pow_ne_zero 2 hp.ne')]
  have he₄ : a^2 * z^2 = z * (z*a^2) := by rarith
  rw [cartM a hpy, he₁, he₂, he₃, hg, hn, ht, ha, sq_smul, smul_smul, he₄]
  simp only [tail, smul_add, smul_smul, add_assoc]

end

/-! ### Schwarzschild -/

open Ext.EE.Spot

lemma pd_inv (i : Fin 4) {f : V 4 → ℝ} (hf : DifferentiableAt ℝ f p) (hn : f p ≠ 0) :
    pd i (fun y => (f y)⁻¹) p = -((f p)⁻¹ ^ 2) * pd i f p := by
  have he : (fun y => (f y)⁻¹ * f y) =ᶠ[𝓝 p] fun _ => (1 : ℝ) :=
    (hf.continuousAt.eventually (eventually_ne_nhds hn)).mono fun _ hh => inv_mul_cancel₀ hh
  have hd : pd i (fun y => (f y)⁻¹ * f y) p = 0 := by
    rw [pd, he.fderiv_eq]
    exact pd_const _
  rw [pd_fun_mul (hf.fun_inv hn) hf] at hd
  apply mul_right_cancel₀ hn
  rarith [hd, inv_mul_cancel₀ hn * ((f p)⁻¹ * pd i f p)]

lemma diff_sr (hp : 0 < srad p) : DifferentiableAt ℝ srad p :=
  (contDiffAt_srad hp).differentiableAt (one_ne_zero)

lemma dr_comp (p : V 4) (j : Fin 4) :
    dr p j = (srad p)⁻¹ * (p j - dt j * p 0) := by
  rw [dr_eq, dt]
  fin_cases j <;>
    simp

lemma tang_comp (p : V 4) (i j : Fin 4) :
    tang p i j = (1 : Mat 4 4) i j - dt i * dt j - dr p i * dr p j := rfl

lemma D_dr (hp : 0 < srad p) (i j : Fin 4) :
    pd i (fun y => dr y j) p = (srad p)⁻¹ * tang p i j := by
  have hj (j : Fin 4) : DifferentiableAt ℝ (fun y => y j) p :=
    (differentiable_apply j).differentiableAt
  have hj' := (hj 0).const_mul (dt j)
  have hd : pd i (fun y : V 4 => y 0) p = dt i := by
    simp only [pd_proj, dt_eq, Pi.single_apply, eq_comm]
  rw [show (fun y => dr y j) = _ from funext (fun y => dr_comp y j),
    pd_fun_mul ((diff_sr hp).fun_inv hp.ne') ((hj j).fun_sub hj'),
    pd_inv i (diff_sr hp) hp.ne', pd_srad hp, pd_fun_sub (hj j) hj',
    pd_const_mul, hd, pd_proj, tang_comp, Matrix.one_apply]
  simp only [show (j = i) = (i = j) from propext eq_comm]
  rarith [dr_comp p j * ((srad p)⁻¹ * dr p i)]

def u (p : V 4) := (srad p)⁻¹
def v (p : V 4) := (srad p - 2)⁻¹
def f (p : V 4) := 1 - 2 * u p
def g (p : V 4) := 1 + 2 * v p

lemma sr_pos (hp : 2 < srad p) : 0 < srad p := by rarith [hp]

lemma uv (hp : 2 < srad p) : v p - u p = 2 * u p * v p := by
  unfold u v
  rarith [inv_mul_cancel₀ (sr_pos hp).ne' * (srad p - 2)⁻¹,
    inv_mul_cancel₀ (sub_ne_zero.mpr hp.ne') * (srad p)⁻¹]

lemma ug (hp : 2 < srad p) : u p * g p = v p := by
  rw [g]
  rarith [uv hp]

lemma fg (hp : 2 < srad p) : f p * g p = 1 := by
  rw [f,g]
  rarith [uv hp]

lemma dm_zero (hp : 2 < srad p) (i j k : Fin 4) :
    dm (bl 0) p i j k =
      -2 * u p ^ 2 * dr p i * dt j * dt k -
      2 * v p ^ 2 * dr p i * dr p j * dr p k +
      2 * v p * u p * (tang p i j * dr p k + tang p i k * dr p j) := by
  have hp' := sr_pos hp
  have he : (fun y => bl 0 y j k) =ᶠ[𝓝 p] (fun y =>
      eta 4 j k + ((2 * dt j * dt k) * u y + 2 * (v y * (dr y j * dr y k)))) := by
    filter_upwards [continuous_srad.continuousAt.eventually (lt_mem_nhds hp)] with y hy
    rw [bl_zero hy]
    simp only [square, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.vecMulVec_apply, u, v]
    rarith
  have hdr (j : Fin 4) : DifferentiableAt ℝ (fun y => dr y j) p :=
    (contDiffAt_pi.mp (contDiffAt_dr hp') j).differentiableAt one_ne_zero
  have hr := diff_sr hp'
  have hu : DifferentiableAt ℝ u p := hr.inv hp'.ne'
  have hd : DifferentiableAt ℝ (fun y => srad y - 2) p := hr.sub_const _
  have hn := sub_ne_zero.mpr hp.ne'
  have hv : DifferentiableAt ℝ v p := hd.inv hn
  have hjk : DifferentiableAt ℝ (fun y => dr y j * dr y k) p := (hdr j).mul (hdr k)
  have hb : DifferentiableAt ℝ (fun y => 2 * (v y * (dr y j * dr y k))) p :=
    (hv.mul hjk).const_mul _
  change pd i (fun y => bl 0 y j k) p = _
  rw [pd, he.fderiv_eq, ← pd, pd_const_add,
    pd_fun_add (hu.const_mul _) hb, pd_const_mul, pd_const_mul,
    pd_fun_mul hv hjk, pd_fun_mul (hdr _) (hdr _), D_dr hp', D_dr hp']
  unfold u v
  rw [pd_inv i hr hp'.ne', pd_inv i hd hn, pd_sub_const, pd_srad hp']
  rarith

def inverse (p : V 4) : Mat 4 4 :=
  eta 4 - (2 / srad p) • square (dr p) - (2 / (srad p - 2)) • square dt

lemma inv_eq (p : V 4) : inverse p =
    1 - (2 * u p) • square (dr p) - (1 + g p) • square dt := by
  rw [inverse, eta_eq, g, u, v]
  apply Matrix.ext
  intro i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rarith

lemma inv_dt (p : V 4) : inverse p *ᵥ dt = (-g p) • dt := by
  rw [inv_eq, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, Matrix.smul_mulVec, square, square, vec_move,
    vec_move, dr_dt, dt_dotProduct, dt_zero]
  ext
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rarith

lemma inv_dr (hp : 0 < srad p) : inverse p *ᵥ dr p = f p • dr p := by
  rw [inv_eq, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, Matrix.smul_mulVec, square, square, vec_move,
    vec_move, dr_sq hp, dt_dotProduct, dr_zero, f]
  ext
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rarith

lemma mul_sq (A : Mat 4 4) (x : V 4) (i j : Fin 4) :
    (A * square x) i j = (A *ᵥ x) i * x j := by
  simp only [Matrix.mul_apply, square, Matrix.vecMulVec_apply, Matrix.mulVec,
    dotProduct, Finset.sum_mul, mul_assoc]

lemma inv_bl_zero (hp : 2 < srad p) : (bl 0 p)⁻¹ = inverse p := by
  have h : bl 0 p =
      1 + (g p - 1) • square (dr p) - (1 + f p) • square dt := by
    rw [bl_zero hp, eta_eq, g, f, u, v]
    apply Matrix.ext
    intro i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    rarith
  apply Matrix.inv_eq_left_inv
  rw [h, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_smul]
  apply Matrix.ext
  intro i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, mul_sq, inv_dt,
    inv_dr (sr_pos hp)]
  rw [inv_eq]
  simp only [Matrix.sub_apply, Matrix.smul_apply, square, Matrix.vecMulVec_apply,
    Pi.smul_apply, smul_eq_mul]
  have hu : f p = 1 - 2*u p := rfl
  rarith [fg hp * (dr p i * dr p j + dt i * dt j), hu * (dr p i * dr p j)]

def lc (p : V 4) (j k : Fin 4) : V 4 :=
  fun i => Ext.EE.half *
    (dm (bl 0) p j k i + dm (bl 0) p k j i - dm (bl 0) p i j k)

lemma lc_eq (hp : 2 < srad p) (j k : Fin 4) :
    lc p j k =
      (-(u p^2) * (dr p j * dt k + dr p k * dt j)) • dt +
      (u p^2 * dt j * dt k - v p^2 * dr p j * dr p k +
        2*v p*u p * tang p j k) • dr p := by
  have e (i j : Fin 4) : tang p i j = tang p j i := (tang_symm p).apply _ _
  have hh : (Ext.EE.half : ℝ) = 1/2 := by norm_num [Ext.EE.half]
  funext i
  simp only [lc, dm_zero hp, hh, e, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rarith

lemma christ_apply (hp : 2 < srad p) (i j k : Fin 4) :
    christ (bl 0) p i j k = (inverse p *ᵥ lc p j k) i := by
  rw [christ, Ext.EE.christ, inv_bl_zero hp, Finset.mul_sum, Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro n _
  rw [lc]
  rarith

lemma f_eq (p : V 4) : 1 - 2 / srad p = f p := by rw [f, u, div_eq_mul_inv]

lemma christ_zero (hp : 2 < srad p) (i : Fin 4) :
    Matrix.of (christ (bl 0) p i) =
      (dt i / (srad p^2 * (1 - 2 / srad p))) •
        (Matrix.vecMulVec dt (dr p) + Matrix.vecMulVec (dr p) dt) +
      (dr p i / srad p^2) •
        ((1 - 2 / srad p) • square dt -
         (1 - 2 / srad p)⁻¹ • square (dr p) + (2:ℝ) • tang p) := by
  have hg : (f p)⁻¹ = g p := inv_eq_of_mul_eq_one_right (fg hp)
  have hu : (srad p ^ 2)⁻¹ = u p ^ 2 := by rw [u, inv_pow]
  rw [f_eq, div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev, hg, hu]
  apply Matrix.ext
  intro j k
  rw [Matrix.of_apply, christ_apply hp, lc_eq hp, ← ug hp, Matrix.mulVec_add,
    Matrix.mulVec_smul, Matrix.mulVec_smul, inv_dt, inv_dr (sr_pos hp)]
  simp only [Pi.add_apply, Pi.smul_apply, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, square, Matrix.vecMulVec_apply, smul_eq_mul]
  rarith [fg hp * (u p^2 * dr p i * (g p*dr p j * dr p k - 2*tang p j k))]

lemma christ_zero_tt (hp : 2 < srad p) (i : Fin 4) :
    christ (bl 0) p i 0 0 =
      ((1 - 2 / srad p) / srad p ^ 2) * dr p i := by
  change Matrix.of (christ (bl 0) p i) 0 0 = _
  rw [christ_zero hp]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, tang_comp, square,
    Matrix.vecMulVec_apply, Matrix.one_apply_eq, dr_zero, dt_zero, smul_eq_mul]
  rarith

public theorem extra : BLExtraTheory where
  D_dr := D_dr
  christ_zero := christ_zero
  christ_zero_tt := christ_zero_tt
  inv_bl_zero := inv_bl_zero
  normalised := ⟨_, fun a _ _ _ h => ⟨cd_tail a h, tail_eq a h⟩⟩

end

public section

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Kerr.BL.provider SmoothBranching.ADS.Kerr.BL.extra

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Kerr.BL
