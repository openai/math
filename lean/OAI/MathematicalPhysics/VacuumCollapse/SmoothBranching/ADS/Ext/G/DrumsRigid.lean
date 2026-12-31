module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Wall
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcLimits

/-!
# Rigid motions and empty frame

Constant body time-shift and orthogonal map, commuting with the rotation
generator. They act on spacetime and on bundle fields in the empty frame.
We include delay, axial rotation and parity. Over the zoom field.

Separately we introduce the Cartesian tensor convention for TT on the wall,
for use in the Yang-Mills reduction. And `FrameTheory` for calculations
with the empty metric.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc AxK
open scoped Matrix

section Rigid
variable [Zoom]

/-- A rigid motion: time shift plus orthogonal map commuting with the
rotation generator. -/
@[ext]
structure Rigid where
  shift : K
  ortho : Sq 3 K
  ortho_mul : ortho * orthoᵀ = 1
  comm : ortho * rotGen = rotGen * ortho

namespace Rigid

variable (R S : Rigid)

/-- Action on points -/
def φ (x : KV 4) : KV 4 :=
  ktx (x 0 + R.shift) (R.ortho *ᵥ ksp x)

/-- Add identity component first. -/
def extend {n : ℕ} (M : Sq n K) : Sq (n+1) K :=
  Matrix.of (Fin.cons (ktx 1 0) (fun i => ktx 0 (M i)))

def mat4 : Sq 4 K := extend R.ortho

def mat5 : Sq 5 K := extend R.mat4

/-- Pull back a spacetime covariant 2-tensor (fiber action). -/
def cloth : Sq 4 K →ₗ[K] Sq 4 K where
  toFun τ := R.mat4ᵀ * τ * R.mat4
  map_add' _ _ := by rw [mul_add, add_mul]
  map_smul' _ _ := by simp

/-- Pull back a bundle endomorphism (fiber action). -/
def ink : Sq 5 K →ₗ[K] Sq 5 K where
  toFun τ := R.mat5ᵀ * τ * R.mat5
  map_add' _ _ := by rw [mul_add, add_mul]
  map_smul' _ _ := by simp

/-- Pull back an endomorphism-valued one-form (fiber action). -/
def paint : Paint K →ₗ[K] Paint K where
  toFun τ i := ∑ j, R.mat4 j i • R.ink (τ j)
  map_add' _ _ := by funext i; simp [Finset.sum_add_distrib]
  map_smul' t _ := by funext i; simp [smul_comm _ t, Finset.smul_sum]

theorem cloth_apply (m) : R.cloth m = R.mat4ᵀ * m * R.mat4 := rfl

theorem ink_apply (m) : R.ink m = R.mat5ᵀ * m * R.mat5 := rfl

theorem paint_apply (m) (i) : R.paint m i = ∑ j, R.mat4 j i • R.ink (m j) := rfl

/-! ## Group laws -/

theorem transpose_mul : R.orthoᵀ * R.ortho = 1 :=
  mul_eq_one_comm.mp R.ortho_mul

attribute [simp] ortho_mul transpose_mul

instance : Group Rigid where
  one := ⟨0, 1, by simp, by simp⟩
  mul R S :=
    { shift := R.shift + S.shift
      ortho := R.ortho * S.ortho
      ortho_mul := by
        rw [Matrix.transpose_mul, mul_assoc, ← mul_assoc S.ortho, S.ortho_mul, one_mul, R.ortho_mul]
      comm := by rw [mul_assoc, S.comm, ← mul_assoc, R.comm, mul_assoc] }
  inv R :=
    { shift := -R.shift
      ortho := R.orthoᵀ
      ortho_mul := by simp
      comm := by
        calc
          _ = R.orthoᵀ * (rotGen * R.ortho) * R.orthoᵀ := by simp [mul_assoc]
          _ = rotGen * R.orthoᵀ := by simp [← R.comm, ← mul_assoc] }
  mul_assoc _ _ _ := Rigid.ext (add_assoc ..) (mul_assoc ..)
  one_mul _ := Rigid.ext (zero_add _) (one_mul _)
  mul_one _ := Rigid.ext (add_zero _) (mul_one _)
  inv_mul_cancel R := Rigid.ext (neg_add_cancel _) R.transpose_mul

@[simp] theorem shift_one : shift 1 = 0 := rfl
@[simp] theorem ortho_one : ortho 1 = 1 := rfl

@[simp] theorem shift_mul : (R * S).shift = R.shift + S.shift := rfl
@[simp] theorem ortho_prod : (R * S).ortho = R.ortho * S.ortho := rfl

@[simp] theorem shift_inv : R⁻¹.shift = -R.shift := rfl
@[simp] theorem ortho_inv : R⁻¹.ortho = R.orthoᵀ := rfl

@[simp] theorem φ_one (x) : φ 1 x = x := by simp [φ]

theorem φ_mul (x) : (R * S).φ x = R.φ (S.φ x) := by
  simp only [φ, shift_mul, ortho_prod, ktx_zero, ksp_ktx]
  rw [add_comm R.shift, add_assoc, Matrix.mulVec_mulVec]

@[simp] theorem φ_inv_φ (x) : R⁻¹.φ (R.φ x) = x := by rw [← φ_mul]; simp

@[simp] theorem φ_φ_inv (x) : R.φ (R⁻¹.φ x) = x := by rw [← φ_mul]; simp

section Extend
variable {n : ℕ} (M L : Sq n K)

@[simp] theorem extend_zero_zero : extend M 0 0 = 1 := rfl

@[simp] theorem extend_zero_succ (j : Fin n) : extend M 0 j.succ = 0 := by simp [extend]

@[simp] theorem extend_succ_zero (i : Fin n) : extend M i.succ 0 = 0 := by simp [extend]

@[simp] theorem extend_succ_succ (i j : Fin n) : extend M i.succ j.succ = M i j := by simp [extend]

@[simp] theorem extend_one : extend (1 : Sq n K) = 1 := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [Matrix.one_apply, Ne.symm (Fin.succ_ne_zero _)]

theorem extend_mul : extend (M * L) = extend M * extend L := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]

theorem extend_transpose : extend Mᵀ = (extend M)ᵀ := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp

theorem extend_mulVec (v : KV (n+1)) :
    extend M *ᵥ v = ktx (v 0) (M *ᵥ ksp v) := by
  funext i
  cases i using Fin.cases <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, ksp_apply]

end Extend

@[simp] theorem mat4_one : mat4 1 = 1 := extend_one

@[simp] theorem mat5_one : mat5 1 = 1 := by simp [mat5]

@[simp] theorem mat4_mul : (R * S).mat4 = R.mat4 * S.mat4 := extend_mul ..

@[simp] theorem mat5_mul : (R * S).mat5 = R.mat5 * S.mat5 := by rw [mat5, mat4_mul, extend_mul]; rfl

@[simp] theorem mat4_inv : R⁻¹.mat4 = R.mat4ᵀ := extend_transpose ..

@[simp] theorem mat5_inv : R⁻¹.mat5 = R.mat5ᵀ := by simp [mat5, extend_transpose]

@[simp] theorem mat4_mul_transpose : R.mat4 * R.mat4ᵀ = 1 := by
  rw [← mat4_inv, ← mat4_mul]; simp

@[simp] theorem mat5_mul_transpose : R.mat5 * R.mat5ᵀ = 1 := by
  rw [← mat5_inv, ← mat5_mul]; simp

@[simp] theorem transpose_mul_mat4 : R.mat4ᵀ * R.mat4 = 1 :=
  mul_eq_one_comm.mp R.mat4_mul_transpose

@[simp] theorem transpose_mul_mat5 : R.mat5ᵀ * R.mat5 = 1 :=
  mul_eq_one_comm.mp R.mat5_mul_transpose

@[simp] theorem cloth_one (m) : cloth 1 m = m := by simp [cloth_apply]

@[simp] theorem ink_one (m) : ink 1 m = m := by simp [ink_apply]

@[simp] theorem paint_one (m) : paint 1 m = m := by
  funext i
  simp [paint_apply, Matrix.one_apply]

theorem cloth_mul (m) : (R * S).cloth m = S.cloth (R.cloth m) := by
  simp [cloth_apply, mul_assoc]

theorem ink_mul (m) : (R * S).ink m = S.ink (R.ink m) := by
  simp [ink_apply, mul_assoc]

theorem paint_mul (m) : (R * S).paint m = S.paint (R.paint m) := by
  funext i
  simp only [paint_apply, mat4_mul, Matrix.mul_apply, Finset.sum_smul, ink_mul, map_sum,
    map_smul, Finset.smul_sum]
  rw [Finset.sum_comm]
  simp_rw [smul_smul, mul_comm (S.mat4 _ _)]

/-! ## Derivative and regularity -/

theorem mat4_mulVec (x) : R.mat4 *ᵥ x = ktx (x 0) (R.ortho *ᵥ ksp x) :=
  extend_mulVec ..

theorem mat5_mulVec (x) : R.mat5 *ᵥ x = ktx (x 0) (R.mat4 *ᵥ ksp x) :=
  extend_mulVec ..

theorem φ_affine : R.φ = fun x => R.mat4 *ᵥ x + ktx R.shift 0 := by
  funext x
  rw [φ, mat4_mulVec, ← ktx_add, add_zero]

theorem φ_sub_φ (x y) : R.φ x - R.φ y = R.mat4 *ᵥ (x-y) := by
  rw [φ_affine, Matrix.mulVec_sub]
  exact add_sub_add_right_eq_sub ..

theorem hol_φ {s} : Hol R.φ s := by
  rw [φ_affine]
  exact (Hol.id.linear R.mat4.mulVecLin).add (.const _)

theorem holAt_φ {x} : HolAt R.φ x := ⟨0, R.hol_φ⟩

@[simp] theorem difZ_φ (x v) : difZ R.φ x v = R.mat4 *ᵥ v := by
  rw [φ_affine]
  exact (((HasDifZ.id.linear R.mat4.mulVecLin).add (.const _)).congr_value (add_zero _)).difZ

theorem price_of_orthogonal {n : ℕ} {M : Sq n K} (h : M * Mᵀ = 1) : Price 0 M := by
  intro i j
  have h₁ : ∑ k, (M i k) ^ 2 = 1 := by
    simpa [Matrix.mul_apply, pow_two] using congrArg (fun A => A i i) h
  have h₂ : (M i j) ^ 2 ≤ 1 ^ 2 := by
    rw [one_pow, ← h₁]
    exact Finset.single_le_sum (f := fun k => (M i k)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
  exact Price.one.of_abs_le (sq_le_sq.mp h₂)

theorem price_ortho : Price 0 R.ortho := price_of_orthogonal R.ortho_mul
theorem price_mat4 : Price 0 R.mat4 := price_of_orthogonal R.mat4_mul_transpose
theorem price_mat5 : Price 0 R.mat5 := price_of_orthogonal R.mat5_mul_transpose

theorem mapsTo_φ (p x) : Set.MapsTo R.φ (disc p x) (disc p (R.φ x)) := by
  intro y hy
  obtain ⟨q, hq, h⟩ := mem_disc.mp hy
  refine ⟨q, hq, ?_⟩
  rw [φ_sub_φ]
  simpa only [zero_add] using R.price_mat4.mulVec h

@[simp] theorem φ_zeroCoord (x) : R.φ x 0 = x 0 + R.shift := rfl

@[simp] theorem ksp_φ (x) : ksp (R.φ x) = R.ortho *ᵥ ksp x := ksp_ktx ..

@[simp] theorem srad_φ (x) : srad (R.φ x) = srad x := by
  simp only [srad, ksp_φ]
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, transpose_mul,
    Matrix.one_mulVec]

@[simp] theorem z_φ (x) : z (R.φ x) = z x := by simp [z]
@[simp] theorem omega_φ (x) : omega (R.φ x) = omega x := by simp [omega]

theorem sdir_φ (x) : sdir (R.φ x) = R.ortho *ᵥ sdir x := by
  simp [sdir, Matrix.mulVec_smul]

theorem dr_φ (x) : dr (R.φ x) = R.mat4 *ᵥ dr x := by
  simp [dr, mat4_mulVec, Matrix.mulVec_smul]

/-! ## Examples -/

def delay (t : K) : Rigid where
  shift := t
  ortho := 1
  ortho_mul := by simp
  comm := by simp

@[simp] theorem shift_delay (t) : (delay t).shift = t := rfl
@[simp] theorem ortho_delay (t) : (delay t).ortho = 1 := rfl

theorem φ_delay (t x) : (delay t).φ x = shiftT t x := by simp [φ, shiftT]

@[simp] theorem mat4_delay (t) : (delay t).mat4 = 1 := extend_one
@[simp] theorem mat5_delay (t) : (delay t).mat5 = 1 := by simp [mat5]

def parity : Rigid where
  shift := 0
  ortho := -1
  ortho_mul := by simp
  comm := by simp

@[simp] theorem shift_parity : parity.shift = 0 := rfl
@[simp] theorem ortho_parity : parity.ortho = -1 := rfl

theorem φ_parity (x) : parity.φ x = AxK.parity x := by simp [φ, AxK.parity, Matrix.neg_mulVec]

theorem mat4_parity : parity.mat4 = AxK.parityM := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [mat4, AxK.parityM, keta, Matrix.diagonal_apply, Matrix.one_apply, Ne.symm (Fin.succ_ne_zero _)]

def yaw3 (θ : K) : Sq 3 K :=
  Matrix.of <| vec3 (vec3 θ.cos (-θ.sin) 0) (vec3 θ.sin θ.cos 0) (vec3 0 0 1)

theorem yaw3_poly (θ : K) : yaw3 θ =
    1 + θ.sin • rotGen + (1 - θ.cos) • (rotGen ^ 2) := by
  ext i j
  rw [Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, pow_two,
    Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [yaw3, rotGen]

theorem commute_yaw3 {M : Sq 3 K} (h : Commute M rotGen) (θ : K) : Commute M (yaw3 θ) := by
  rw [yaw3_poly]
  exact ((Commute.one_right M).add_right (h.smul_right _)).add_right ((h.pow_right 2).smul_right _)

theorem yaw3_mul_transpose (θ : K) : yaw3 θ * (yaw3 θ)ᵀ = 1 := by
  apply vecExt3 <;> apply vecExt3 <;>
    simp [yaw3, Matrix.mul_apply, Fin.sum_univ_three]
  · rw [add_comm, ← pow_two, ← pow_two, K.sin_sq_add_cos_sq]
  · rw [mul_comm, add_neg_cancel]
  · rw [mul_comm, add_neg_cancel]
  · rw [← pow_two, ← pow_two, K.sin_sq_add_cos_sq]

def yaw (θ : K) : Rigid where
  shift := 0
  ortho := yaw3 θ
  ortho_mul := yaw3_mul_transpose θ
  comm := (commute_yaw3 (.refl _) θ).symm.eq

@[simp] theorem shift_yaw (θ) : (yaw θ).shift = 0 := rfl
@[simp] theorem ortho_yaw (θ) : (yaw θ).ortho = yaw3 θ := rfl

theorem mat4_yaw (θ) : (yaw θ).mat4 = rotM θ := by
  apply ext4 <;> apply ext4 <;> rfl

theorem φ_yaw (θ x) : (yaw θ).φ x = rot θ x := by
  simp only [φ_affine, mat4_yaw, shift_yaw, ktx_zero_zero, add_zero]
  apply ext4 <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, rotM, rot, sub_eq_add_neg]

theorem comm_yaw (θ) : R * yaw θ = yaw θ * R :=
  Rigid.ext (add_comm ..) (commute_yaw3 R.comm _).eq

theorem comm_turn (d : Drum K) : R.ortho * d.turn = d.turn * R.ortho :=
  (Commute.smul_right R.comm d.spin).eq

end Rigid

/-! ## TT convention in Cartesian coordinates -/

namespace Drum

variable (d : Drum K)

/-- Empty inverse, projected to tangential slots. -/
def tangential (x : KV 4) : Sq 4 K :=
  (d.blank x)⁻¹ - Matrix.vecMulVec (dr x) (dr x)

/-- Covariant derivative of a covariant 2-tensor (empty metric). -/
def nabla (τ : KV 4 → Sq 4 K) (x : KV 4) (i j k : Fin 4) : K :=
  difZ τ x (Pi.single i 1) j k -
    ∑ p, (gamma d.blank x p i j * τ x p k + gamma d.blank x p i k * τ x j p)

def wallTrace (τ : KV 4 → Sq 4 K) (x : KV 4) : K :=
  ((d.blank x)⁻¹ * τ x).trace

def wallDiv (τ : KV 4 → Sq 4 K) (x : KV 4) : KV 4 :=
  fun k => ∑ i, ∑ j, d.tangential x i j * d.nabla τ x i j k

/-- TT condition at a point of the wall (no regularity included).
Tangential divergence need not be projected on the free index
because the wall is totally geodesic in the empty metric. -/
structure StressAt (τ : KV 4 → Sq 4 K) (x : KV 4) : Prop where
  symm : (τ x).IsSymm
  tangent : τ x *ᵥ dr x = 0
  trace : d.wallTrace τ x = 0
  div : d.wallDiv τ x = 0

end Drum

end Rigid

/-! ## Empty frame -/

open Wall

namespace Drum

variable [Zoom] (d : Drum K)

/-- Away from radial and angular coordinate degeneracy -/
structure RegularAt (x : KV 4) : Prop where
  radius : 0 < srad x
  sin : K.sin (srad x) ≠ 0
  rate : d.rate ≠ 0

/-- Rows are the unit-sphere tangent frame -/
def angularBasis (x : KV 4) : KMat 3 4 := Matrix.of (tangent x)

/-- Empty frame geometry and derivatives at a regular point. -/
structure EmptyFrame (x : KV 4) : Prop where
  -- Regularity
  near : NearZ x {y | d.RegularAt y}
  blankHol : HolAt d.blank x
  dangleHol : HolAt d.dangle x
  -- Rotating spherical derivative
  difZ_sdir (v) :
    difZ sdir x v = d.dangle x *ᵥ v - (v 0) • (d.turn *ᵥ sdir x)
  -- Duality
  time_tick : d.dtime ⬝ᵥ tick d x = 1
  time_dr : d.dtime ⬝ᵥ dr x = 0
  time_tangent i : d.dtime ⬝ᵥ tangent x i = 0
  dr_tick : dr x ⬝ᵥ tick d x = 0
  dr_dr : dr x ⬝ᵥ dr x = 1
  dr_tangent i : dr x ⬝ᵥ tangent x i = 0
  angle_tick : d.dangle x *ᵥ tick d x = 0
  angle_dr : d.dangle x *ᵥ dr x = 0
  angle_tangent i : d.dangle x *ᵥ tangent x i = roundQ x i
  angle_sdir : (d.dangle x)ᵀ *ᵥ sdir x = 0
  tangent_sdir : (angularBasis x)ᵀ *ᵥ sdir x = 0
  split :
    Matrix.vecMulVec (tick d x) d.dtime + Matrix.vecMulVec (dr x) (dr x) +
      (angularBasis x)ᵀ * d.dangle x = 1
  -- Metric pairing
  det : (d.blank x).det ≠ 0
  symm : (d.blank x).IsSymm
  blank_tick : d.blank x *ᵥ tick d x = -d.dtime
  blank_dr : d.blank x *ᵥ dr x = dr x
  blank_tangent i :
    d.blank x *ᵥ tangent x i = K.sin (srad x) ^ 2 • d.dangle x i
  blank_inv :
    (d.blank x)⁻¹ =
      Matrix.vecMulVec (dr x) (dr x) - Matrix.vecMulVec (tick d x) (tick d x) +
      (K.sin (srad x))⁻¹ ^ 2 • ((angularBasis x)ᵀ * angularBasis x)
  -- Christoffels
  gamma_time i j : ∑ k, gamma d.blank x k i j * d.dtime k = 0
  gamma_dr i j :
    difZ dr x (Pi.single i 1) j - (∑ k, gamma d.blank x k i j * dr x k) =
      K.sin (srad x) * K.cos (srad x) * ((d.dangle x)ᵀ * d.dangle x) i j
  gamma_angle i j l :
    difZ d.dangle x (Pi.single i 1) l j + dt i * (d.turn * d.dangle x) l j -
        (∑ k, gamma d.blank x k i j * d.dangle x l k) =
      -(sdir x l) * ((d.dangle x)ᵀ * d.dangle x) i j -
        (K.cos (srad x) / K.sin (srad x)) * (dr x i * d.dangle x l j + dr x j * d.dangle x l i)

/-- Rigid covariance -/
structure FrameRigid (R : Rigid) (x : KV 4) : Prop where
  time : R.mat4 *ᵥ d.dtime = d.dtime
  tick_eq : tick d (R.φ x) = R.mat4 *ᵥ tick d x
  angle : d.dangle (R.φ x) * R.mat4 = R.ortho * d.dangle x
  tangent : angularBasis (R.φ x) * R.mat4 = R.ortho * angularBasis x
  blank : R.cloth (d.blank (R.φ x)) = d.blank x

end Drum

/-! ## Regularity on the ribbon -/

section

variable [Zoom]

structure Drum.Framed (d : Drum K) : Prop where
  ne : d.rate ≠ 0
  rate : Price 0 d.rate
  rate_inv : Price 0 d.rate⁻¹
  spin : Price 0 d.spin

/-- Within the price-zero radius of the wall. -/
def Around : Set (KV 4) :=
  {x | High 0 (z x)}

/-- Basic regularity on the ribbon -/
structure Velvet {A R : Type} [Prices A] [Arcs A] [Reps A R] (f : KV 4 → A) : Prop where
  lift : LiftsOn f Around
  price {x} : x ∈ Around → Price 0 (f x)
  hol {x} : x ∈ Around → Hol f (disc 0 x)

structure RibbonVelvet : Prop where
  disc_subset {x} : x ∈ Around → disc 0 x ⊆ Around
  radius : Velvet srad
  radius_inv : Velvet (fun x => (srad x)⁻¹)
  depth : Velvet z
  scale : Velvet omega
  sin : Velvet (fun x => K.sin (srad x))
  sin_inv : Velvet (fun x => (K.sin (srad x))⁻¹)
  direction : Velvet sdir
  dr : Velvet dr
  tangent : Velvet tangent
  roundQ : Velvet roundQ
  X : Velvet Drum.X

structure Drum.FramedVelvet (d : Drum K) : Prop extends RibbonVelvet where
  regularAt {x} : x ∈ Around → d.RegularAt x
  tick : Velvet (Wall.tick d)
  dangle : Velvet d.dangle
  blank : Velvet d.blank
  blank_inv : Velvet (fun x => (d.blank x)⁻¹)
  coframe : Velvet (fun x => d.coframe x 0)
  gamma : Velvet (Drum.gamma d.blank)

end

namespace Drums

class FrameTheory : Prop where
  wall [Zoom] {d : Drum K} {x} : z x = 0 → d.rate ≠ 0 → d.RegularAt x
  empty [Zoom] {d : Drum K} {x} : d.RegularAt x → d.EmptyFrame x
  rigid [Zoom] (d : Drum K) (R : Rigid) (x) : d.FrameRigid R x

  velvet [Zoom] : RibbonVelvet
  framed [Zoom] {d : Drum K} : d.Framed → d.FramedVelvet
  dif [Zoom]
    {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] [Reps A R]
    [AddCommGroup R] [Module ℝ R] [RepsCart A R]
    {f : KV 4 → A} {v : KV 4 → KV 4} :
    Velvet f → Velvet v → Velvet (fun x => difZ f x (v x))

end Drums

theorem Drum.RegularAt.frame [Zoom] [Drums.FrameTheory] {d : Drum K} {x} (h : d.RegularAt x) :
    d.EmptyFrame x := Drums.FrameTheory.empty h

variable [Zoom]

theorem Drum.Framed.velvet [Drums.FrameTheory] {d : Drum K} (h : d.Framed) :
    d.FramedVelvet := Drums.FrameTheory.framed h

namespace Velvet

section Pi
variable {ι : Type} {A R : ι → Type}
  [∀ i, Prices (A i)] [∀ i, Arcs (A i)] [∀ i, Reps (A i) (R i)] {f : KV 4 → ∀ i, A i}

theorem pi (h : ∀ i, Velvet (fun x => f x i)) : Velvet f where
  lift := .pi (fun i => (h i).lift)
  price hx i := (h i).price hx
  hol hx _ a b i := (h i).hol hx a b

theorem apply (h : Velvet f) (i) : Velvet (fun x => f x i) where
  lift := h.lift.apply i
  price hx := h.price hx i
  hol hx _ a b := h.hol hx a b i

end Pi

variable {A R : Type} [Prices A] [Arcs A] [Reps A R]

theorem matrix {m n : Type} {f : KV 4 → Matrix m n A}
    (h : ∀ i j, Velvet (fun x => f x i j)) : Velvet f :=
  pi (fun i => pi (h i))

theorem entry {m n : Type} {f : KV 4 → Matrix m n A}
    (h : Velvet f) (i j) : Velvet (fun x => f x i j) :=
  apply (apply h i) j

theorem const {a : A} (h : Price 0 a) : Velvet (fun _ => a) :=
  ⟨.const _, fun _ => h, fun _ => .const _⟩

variable {f g : KV 4 → A}

theorem congr [Drums.FrameTheory] (hf : Velvet f) (e : Around.EqOn f g) : Velvet g where
  lift := hf.lift.congr e
  price hx := e hx ▸ hf.price hx
  hol hx := (hf.hol hx).congr (e.mono (Drums.FrameTheory.velvet.disc_subset hx))

variable [AddCommGroup A] [Module K A] [Cart A]

theorem zero : Velvet (fun _ => (0 : A)) := const .zero

variable [AddCommGroup R] [Module ℝ R] [RepsCart A R]

theorem add (hf : Velvet f) (hg : Velvet g) : Velvet (fun x => f x + g x) :=
  ⟨hf.lift.add hg.lift, fun hx => (hf.price hx).add (hg.price hx),
    fun hx => (hf.hol hx).add (hg.hol hx)⟩

theorem neg (hf : Velvet f) : Velvet (fun x => -f x) :=
  ⟨hf.lift.neg, fun hx => (hf.price hx).neg, fun hx => (hf.hol hx).neg⟩

theorem sub (hf : Velvet f) (hg : Velvet g) : Velvet (fun x => f x - g x) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

theorem sum {ι : Type} {s : Finset ι} {u : ι → KV 4 → A} (h : ∀ i ∈ s, Velvet (u i)) :
    Velvet (fun x => ∑ i ∈ s, u i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero (A := A))
  | @insert i s hs ih =>
    simp only [Finset.sum_insert hs]
    exact (h i (Finset.mem_insert_self ..)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem smul {c : KV 4 → K} (hc : Velvet c) (hf : Velvet f) : Velvet (fun x => c x • f x) :=
  ⟨hc.lift.smul hf.lift, fun hx => by simpa only [zero_add] using (hc.price hx).smul (hf.price hx),
    fun hx => (hc.hol hx).smul (hf.hol hx)⟩

theorem mul {a b : KV 4 → K} (ha : Velvet a) (hb : Velvet b) : Velvet (fun x => a x * b x) :=
  ha.smul hb

theorem dif [Drums.FrameTheory] {v : KV 4 → KV 4} (hf : Velvet f) (hv : Velvet v) :
    Velvet (fun x => difZ f x (v x)) :=
  Drums.FrameTheory.dif hf hv

end Velvet

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G
