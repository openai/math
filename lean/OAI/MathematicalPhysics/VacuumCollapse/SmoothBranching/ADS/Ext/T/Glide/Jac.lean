module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Regular
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory

/-!
# Jacobians in glider geometry

A few local identities for the chart operations (`jac`, `pull`).
Includes the change of coordinates for acceleration (`connection_pull`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide

set_option autoImplicit false

public section
noncomputable section

open ZoomCalc Filter
open scoped Matrix

variable [Zoom]

local notation "V" => KV 4
local notation "M" => KMat 4 4

variable {F G : V → V} {x : V}

theorem jac_congr (e : F =ᶠ[nhdsZ x] G) : jac F x = jac G x :=
  Matrix.ext fun i _ => difZ_congr (e.mono fun _ h => congrFun h i) _

theorem jac_eq_of_hasDifZ {A : M} (h : ∀ v, HasDifZ F x v (A *ᵥ v)) :
    jac F x = A := by
  ext i j
  rw [jac, Matrix.of_apply, ((h _).apply i).difZ, Matrix.mulVec_single_one]
  rfl

theorem jac_id (x : V) : jac (fun y => y) x = 1 :=
  jac_eq_of_hasDifZ fun _ => by rw [Matrix.one_mulVec]; exact .id

theorem jac_mulVec_const (A : M) (x : V) :
    jac (fun y => A *ᵥ y) x = A :=
  jac_eq_of_hasDifZ fun _ => HasDifZ.id.linear (Matrix.toLin' A)

theorem jac_affine (b : V) (A : M) (x : V) :
    jac (fun y => b + A *ᵥ y) x = A :=
  jac_eq_of_hasDifZ fun _ => by
    rw [← zero_add (A *ᵥ _)]
    exact (HasDifZ.const b).add (HasDifZ.id.linear (Matrix.toLin' A))

variable [ArcTheory]

theorem jac_mulVec (h : HolAt F x) (v : V) :
    jac F x *ᵥ v = difZ F x v := by
  have e : jac F x = LinearMap.toMatrix' h.difZLinear := by
    ext i j
    rw [LinearMap.toMatrix'_apply]
    exact h.difZ_apply _ _
  rw [e, LinearMap.toMatrix'_mulVec]
  rfl

theorem jac_comp (hf : HolAt F (G x)) (hg : HolAt G x) :
    jac (F ∘ G) x = jac F (G x) * jac G x :=
  jac_eq_of_hasDifZ fun v => by
    rw [← Matrix.mulVec_mulVec, jac_mulVec hg, jac_mulVec hf]
    exact (hg.hasDifZ v).comp hf

theorem pull_comp (g : V → M) (hf : HolAt F (G x)) (hg : HolAt G x) :
    pull g (F ∘ G) x = pull (pull g F) G x := by
  simp only [pull, Function.comp_apply, jac_comp hf hg, Matrix.transpose_mul, Matrix.mul_assoc]

/-! ## First and second derivatives -/

private abbrev transposeM : M →ₗ[K] M := (Matrix.transposeLinearEquiv _ _ K K).toLinearMap

theorem jac_holAt (hf : HolAt F x) : HolAt (jac F) x := by
  change HolAt (fun x i j => jac F x i j) x
  exact holAt_pi_iff.mpr fun i => holAt_pi_iff.mpr fun _ =>
    (hf.apply i).holAt_difZ_const _

theorem difZ_jac (hf : HolAt F x) (v w : V) :
    difZ (jac F) x v *ᵥ w = difZ (fun y => difZ F y w) x v :=
  calc
    _ = difZ (fun y => jac F y *ᵥ w) x v :=
      ((jac_holAt hf).difZ_linear ((Matrix.mulVecBilin K K).flip w) v).symm
    _ = _ := difZ_congr (hf.eventually.mono fun _ h => jac_mulVec h w) v

variable {g : V → M}

theorem pull_holAt (hg : HolAt g (F x)) (hf : HolAt F x) :
    HolAt (pull g F) x :=
  (((jac_holAt hf).linear transposeM).mul (hg.comp hf)).mul (jac_holAt hf)

theorem difZ_pull (hg : HolAt g (F x)) (hf : HolAt F x) (v : V) :
    difZ (pull g F) x v =
      (difZ (jac F) x v)ᵀ * g (F x) * jac F x +
      (jac F x)ᵀ * difZ g (F x) (difZ F x v) * jac F x +
      (jac F x)ᵀ * g (F x) * difZ (jac F) x v := by
  have hj := jac_holAt hf
  change difZ (fun y => transposeM (jac F y) * g (F y) * jac F y) x v = _
  rw [((hj.linear transposeM).mul (hg.comp hf)).difZ_mul hj,
    (hj.linear transposeM).difZ_mul (hg.comp hf), hj.difZ_linear, hg.difZ_comp hf, add_mul]
  rfl

/-! ## Connection law -/

/-- Pairing a connection term against a test vector. -/
theorem pair_connection (hg : HolAt g x) (hd : (g x).det ≠ 0) (v w : V) :
    pair (g x) w (connection g x v) =
      pair (difZ g x v) w v - pair (difZ g x w) v v / 2 := by
  have e : difZ g x w = ∑ i, w i • difZ g x (Pi.single i 1) := by
    simp_rw [← hg.difZ_dir_smul, ← hg.difZ_dir_sum, ← Pi.single_smul]
    simp only [smul_eq_mul, mul_one, Finset.univ_sum_single]
  simp only [connection, pair, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hd.isUnit,
    Matrix.one_mulVec, dotProduct_sub, e, Matrix.sum_mulVec, dotProduct_sum,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Finset.sum_div, mul_div_assoc]
  rfl

section
omit [ArcTheory]

theorem eq_of_pair_left {A : M} (hd : A.det ≠ 0) {v w : V}
    (e : ∀ z, pair A z v = pair A z w) : v = w :=
  Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr hd.isUnit)
    (funext fun i => by
      simpa only [pair, single_dotProduct, one_mul] using e (Pi.single i 1))

namespace Jacobian

theorem pair_conj (A B C : M) (u v : V) :
    pair (Aᵀ * B * C) u v = pair B (A *ᵥ u) (C *ᵥ v) := by
  rw [pair, pair, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

theorem pair_swap {A : M} (h : A.IsSymm) (u v : V) :
    pair A u v = pair A v u := by
  rw [pair, pair, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, h.eq, dotProduct_comm]

theorem pair_add (A B : M) (u v : V) :
    pair (A + B) u v = pair A u v + pair B u v := by
  rw [pair, Matrix.add_mulVec, dotProduct_add]
  rfl

theorem pair_right_add (A : M) (u v w : V) :
    pair A u (v+w) = pair A u v + pair A u w := by
  rw [pair, Matrix.mulVec_add, dotProduct_add]
  rfl

theorem pair_scale (a : K) (A : M) (u v : V) :
    pair (a • A) u v = a * pair A u v := by
  rw [pair, Matrix.smul_mulVec, dotProduct_smul]
  rfl

end Jacobian
end

open Jacobian

theorem connection_scale (hg : HolAt g x) (hd : (g x).det ≠ 0)
    {a : K} (ha : a ≠ 0) (v : V) :
    connection (fun y => a • g y) x v = connection g x v := by
  have hs : HolAt (fun y => a • g y) x := (HolAt.const a).smul hg
  have hsd : (a • g x).det ≠ 0 := by
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ ha) hd
  apply eq_of_pair_left hsd
  intro w
  rw [pair_connection hs hsd, hg.difZ_const_smul, hg.difZ_const_smul,
    pair_scale, pair_scale, pair_scale, pair_connection hg hd]
  ring

/-- Connection term in a changed chart. -/
theorem connection_pull (hg : HolAt g (F x)) (hf : HolAt F x)
    (hs : (g (F x)).IsSymm) (hd : (g (F x)).det ≠ 0)
    (hj : (jac F x).det ≠ 0) (v : V) :
    difZ F x (connection (pull g F) x v) =
      connection g (F x) (difZ F x v) + difZ (fun y => difZ F y v) x v := by
  have hdet : (pull g F x).det ≠ 0 := by
    rw [pull, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero hj hd) hj
  apply eq_of_pair_left hd
  intro z
  let w := (jac F x)⁻¹ *ᵥ z
  have h : jac F x *ᵥ w = z := by
    unfold w
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hj.isUnit, Matrix.one_mulVec]
  rw [← h, ← jac_mulVec hf, ← pair_conj, ← pull,
    pair_connection (pull_holAt hg hf) hdet, pair_right_add, pair_connection hg hd]
  simp only [difZ_pull hg hf, pair_add, pair_conj, jac_mulVec hf, difZ_jac hf]
  rw [hf.difZ_comm v w, pair_swap hs (difZ F x v)]
  ring

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide
