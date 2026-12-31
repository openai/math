module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Spin.CalcSphereSpinDef
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas

/-!
# Quaternion rotation algebra

The same rotations in two presentations:

* `Global.Q`: `rotation g` for an actual quaternion `g`.
  `asQuat` identifies `X 3` with the pure imaginaries, so rotation
  becomes conjugation (`asQuat_rotation`).
* `Spin`: in coordinates. Operations on all `X 4`,
  the group action laws on `shell 4`, linearity and smoothness.
  For more on the action on the 2-sphere see also `Spin` (file).
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open scoped Accelerate FastAdditive

open scoped Quaternion

namespace Global.Q

@[simp] lemma len_quatCoord (g : ℍ[ℝ]) : len (quatCoord g) = ‖g‖ := by
  rw [len_eq]
  exact Quaternion.norm_toLp_equivTuple g

@[simp] lemma norm_quatCoord_symm (x : X 4) : ‖quatCoord.symm x‖ = len x := by
  rw [← len_quatCoord, quatCoord.apply_symm_apply]

lemma quatCoord_apply (g : ℍ[ℝ]) :
    quatCoord g = ![g.re, g.imI, g.imJ, g.imK] := rfl

@[simp] lemma quatCoord_head (g : ℍ[ℝ]) : quatCoord g 0 = g.re := rfl

lemma imVec_eq (g : ℍ[ℝ]) : imVec g = X.tail (quatCoord g) := by
  funext i
  fin_cases i <;> rfl

lemma asQuat_eq (x : X 3) : asQuat x = quatCoord.symm (X.cons 0 x) := rfl

@[simp] lemma quatCoord_asQuat (x : X 3) : quatCoord (asQuat x) = X.cons 0 x := by
  rw [asQuat_eq, quatCoord.apply_symm_apply]

@[simp] lemma re_asQuat (x : X 3) : (asQuat x).re = 0 := rfl

@[simp] lemma imVec_asQuat (x : X 3) : imVec (asQuat x) = x := by
  rw [imVec_eq, quatCoord_asQuat, X.tail_cons]

lemma asQuat_imVec {g : ℍ[ℝ]} (hg : g.re = 0) : asQuat (imVec g) = g := by
  apply quatCoord.injective
  rw [quatCoord_asQuat, imVec_eq]
  simpa only [quatCoord_head, hg] using X.cons_tail (quatCoord g)

@[simp] lemma norm_asQuat (x : X 3) : ‖asQuat x‖ = len x := by
  rw [← len_quatCoord, quatCoord_asQuat]
  apply (sq_eq_sq₀ (len_nonneg _) (len_nonneg _)).mp
  rw [X.len_sq_cons, sq, zero_mul, zero_add]

lemma asQuat_injective : Function.Injective asQuat :=
  Function.LeftInverse.injective imVec_asQuat

@[simp] lemma star_asQuat (x : X 3) : star (asQuat x) = -asQuat x :=
  Quaternion.star_eq_neg.mpr rfl

@[simp] lemma asQuat_rotation (g : ℍ[ℝ]) (x : X 3) :
    asQuat (rotation g x) = g * asQuat x * star g := by
  apply asQuat_imVec
  apply Quaternion.star_eq_neg.mp
  rw [star_mul, star_mul, star_star, star_asQuat, neg_mul, mul_neg, mul_assoc]

lemma rotation_mul (g h : ℍ[ℝ]) (x : X 3) :
    rotation (g * h) x = rotation g (rotation h x) := by
  apply asQuat_injective
  simp only [asQuat_rotation, star_mul, mul_assoc]

@[simp] lemma rotation_one (x : X 3) : rotation 1 x = x := by
  apply asQuat_injective
  rw [asQuat_rotation, one_mul, star_one, mul_one]

lemma mul_star_unit {g : ℍ[ℝ]} (hg : ‖g‖ = 1) : g * star g = 1 := by
  rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hg, one_mul]
  rfl

lemma star_mul_unit {g : ℍ[ℝ]} (hg : ‖g‖ = 1) : star g * g = 1 := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hg, one_mul]
  rfl

lemma len_rotation (g : ℍ[ℝ]) (x : X 3) :
    len (rotation g x) = ‖g‖ ^ 2 * len x := by
  rw [← norm_asQuat, asQuat_rotation, norm_mul, norm_mul, Quaternion.norm_star,
    norm_asQuat, sq, mul_right_comm]

lemma len_rotation_unit {g : ℍ[ℝ]} (hg : ‖g‖ = 1) (x : X 3) :
    len (rotation g x) = len x := by rw [len_rotation, hg, one_pow, one_mul]

/-- Pure imaginary inclusion. -/
def asQuatL : X 3 →L[ℝ] ℍ[ℝ] :=
  quatCoord.symm.toContinuousLinearMap.comp
    ((X.consEquiv 3).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ ℝ (X 3)))

lemma asQuatL_apply (x : X 3) : asQuatL x = asQuat x := rfl

/-- Projection onto imaginary coordinates. -/
def imVecL : ℍ[ℝ] →L[ℝ] X 3 :=
  (X.tailL 3).comp quatCoord.toContinuousLinearMap

lemma imVecL_apply (g : ℍ[ℝ]) : imVecL g = imVec g := (imVec_eq g).symm

@[simp] lemma asQuat_add (x y : X 3) : asQuat (x+y) = asQuat x + asQuat y :=
  map_add asQuatL x y

@[simp] lemma asQuat_smul (a : ℝ) (x : X 3) : asQuat (a • x) = a • asQuat x :=
  map_smul asQuatL a x

@[simp] lemma rotation_add (g : ℍ[ℝ]) (x y : X 3) :
    rotation g (x+y) = rotation g x + rotation g y := by
  apply asQuat_injective
  simp only [asQuat_rotation, asQuat_add, mul_add, add_mul]

@[simp] lemma rotation_smul (g : ℍ[ℝ]) (a : ℝ) (x : X 3) :
    rotation g (a • x) = a • rotation g x := by
  apply asQuat_injective
  simp only [asQuat_rotation, asQuat_smul, mul_smul_comm, smul_mul_assoc]

def rotationL (g : ℍ[ℝ]) : X 3 →L[ℝ] X 3 :=
  (LinearMap.mk (AddHom.mk (rotation g) (rotation_add g)) (rotation_smul g)).toContinuousLinearMap

lemma rotationL_apply (g : ℍ[ℝ]) (x : X 3) : rotationL g x = rotation g x := rfl

lemma dot_rotation_unit {g : ℍ[ℝ]} (hg : ‖g‖ = 1) (x y : X 3) :
    rotation g x ⬝ᵥ rotation g y = x ⬝ᵥ y := by
  have h := len_add_sq (rotation g x) (rotation g y)
  rw [← rotation_add, len_rotation_unit hg, len_rotation_unit hg, len_rotation_unit hg,
    len_add_sq] at h
  exact mul_left_cancel₀ two_ne_zero (add_left_cancel (add_right_cancel h.symm))

variable {n : WithTop ℕ∞}

@[fun_prop] lemma contDiff_asQuat : ContDiff ℝ n asQuat := asQuatL.contDiff

@[fun_prop] lemma contDiff_imVec : ContDiff ℝ n imVec := by
  rw [← funext imVecL_apply]
  exact imVecL.contDiff

def quatStarL : ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
  (show ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] from {
    toFun := star
    map_add' := star_add
    map_smul' := Quaternion.star_smul
  }).toContinuousLinearMap

@[fun_prop] lemma contDiff_quatStar : ContDiff ℝ n (star : ℍ[ℝ] → ℍ[ℝ]) :=
  quatStarL.contDiff

@[fun_prop] lemma contDiff_rotation :
    ContDiff ℝ n (fun x : ℍ[ℝ] × X 3 => rotation x.1 x.2) := by
  unfold rotation
  fun_prop

end Global.Q

namespace Spin

open Global.Q

@[simp] lemma toQuat_mul (p q : X 4) : toQuat (mul p q) = toQuat p * toQuat q :=
  toQuat.apply_symm_apply _

@[simp] lemma toQuat_one : toQuat one = 1 := toQuat.apply_symm_apply _

@[simp] lemma toQuat_conj (p : X 4) : toQuat (conj p) = star (toQuat p) :=
  toQuat.apply_symm_apply _

@[simp] lemma norm_toQuat (p : X 4) : ‖toQuat p‖ = len p := norm_quatCoord_symm p

lemma toQuat_cons (x : X 3) : toQuat (X.cons 0 x) = asQuat x := rfl

variable (p q r : X 4)

@[simp] lemma mul_one' : mul p one = p := by
  apply toQuat.injective; rw [toQuat_mul, toQuat_one, _root_.mul_one]

@[simp] lemma one_mul' : mul one p = p := by
  apply toQuat.injective; rw [toQuat_mul, toQuat_one, _root_.one_mul]

lemma mul_assoc' : mul (mul p q) r = mul p (mul q r) := by
  apply toQuat.injective; simp only [toQuat_mul, _root_.mul_assoc]

@[simp] lemma conj_conj' : conj (conj p) = p := by
  apply toQuat.injective; rw [toQuat_conj, toQuat_conj, star_star]

@[simp] lemma conj_one' : conj one = one := by
  apply toQuat.injective; rw [toQuat_conj, toQuat_one, star_one]

lemma conj_mul' : conj (mul p q) = mul (conj q) (conj p) := by
  apply toQuat.injective; simp only [toQuat_conj, toQuat_mul, star_mul]

@[simp] lemma len_one : len one = 1 := by rw [← norm_toQuat, toQuat_one, norm_one]

@[simp] lemma len_mul : len (mul p q) = len p * len q := by
  rw [← norm_toQuat, toQuat_mul, norm_mul, norm_toQuat, norm_toQuat]

@[simp] lemma len_conj : len (conj p) = len p := by
  rw [← norm_toQuat, toQuat_conj, Quaternion.norm_star, norm_toQuat]

@[simp] lemma mul_add' : mul p (q+r) = mul p q + mul p r := by
  apply toQuat.injective; simp only [map_add, toQuat_mul, mul_add]

@[simp] lemma add_mul' : mul (p+q) r = mul p r + mul q r := by
  apply toQuat.injective; simp only [map_add, toQuat_mul, add_mul]

@[simp] lemma mul_smul' (a : ℝ) : mul p (a • q) = a • mul p q := by
  apply toQuat.injective; simp only [map_smul, toQuat_mul, mul_smul_comm]

@[simp] lemma smul_mul' (a : ℝ) : mul (a • p) q = a • mul p q := by
  apply toQuat.injective; simp only [map_smul, toQuat_mul, smul_mul_assoc]

@[simp] lemma conj_add' : conj (p+q) = conj p + conj q := by
  apply toQuat.injective; simp only [map_add, toQuat_conj, star_add]

@[simp] lemma conj_smul' (a : ℝ) : conj (a • p) = a • conj p := by
  apply toQuat.injective; rw [toQuat_conj, map_smul, Quaternion.star_smul, map_smul, toQuat_conj]

lemma one_mem : one ∈ shell 4 := len_one

lemma mul_mem {p q : X 4} (hp : p ∈ shell 4) (hq : q ∈ shell 4) : mul p q ∈ shell 4 := by
  change len _ = _
  rw [len_mul, show len p = 1 from hp, show len q = 1 from hq, one_mul]

lemma conj_mem {p : X 4} (hp : p ∈ shell 4) : conj p ∈ shell 4 :=
  (len_conj _).trans hp

lemma mul_conj_of_mem {p : X 4} (hp : p ∈ shell 4) : mul p (conj p) = one := by
  apply toQuat.injective
  rw [toQuat_mul, toQuat_conj, toQuat_one]
  exact mul_star_unit ((norm_toQuat _).trans hp)

lemma conj_mul_of_mem {p : X 4} (hp : p ∈ shell 4) : mul (conj p) p = one := by
  apply toQuat.injective
  rw [toQuat_mul, toQuat_conj, toQuat_one]
  exact star_mul_unit ((norm_toQuat _).trans hp)

variable (x y : X 3)

lemma act_mul : act (mul p q) x = act p (act q x) := by
  unfold act
  rw [toQuat_mul, rotation_mul]

@[simp] lemma act_one : act one x = x := by
  unfold act
  rw [toQuat_one, rotation_one]

def actL : X 3 →L[ℝ] X 3 := rotationL (toQuat p)

lemma actL_apply : actL p x = act p x := rfl

@[simp] lemma act_zero : act p 0 = 0 := map_zero (actL p)

@[simp] lemma act_add : act p (x+y) = act p x + act p y := map_add (actL p) _ _

@[simp] lemma act_smul (a : ℝ) : act p (a • x) = a • act p x := map_smul (actL p) a x

@[simp] lemma act_neg_left : act (-p) x = act p x := by
  apply asQuat_injective
  unfold act
  rw [asQuat_rotation, asQuat_rotation, map_neg, star_neg, neg_mul, neg_mul_neg]

lemma len_act : len (act p x) = len p ^ 2 * len x := by
  unfold act
  rw [len_rotation, norm_toQuat]

lemma len_act_of_mem {p : X 4} (hp : p ∈ shell 4) (x : X 3) : len (act p x) = len x :=
  len_rotation_unit ((norm_toQuat _).trans hp) x

lemma dot_act_of_mem {p : X 4} (hp : p ∈ shell 4) (x y : X 3) :
    act p x ⬝ᵥ act p y = x ⬝ᵥ y :=
  dot_rotation_unit ((norm_toQuat _).trans hp) x y

lemma act_mem {p : X 4} {x : X 3} (hp : p ∈ shell 4) (hx : x ∈ shell 3) :
    act p x ∈ shell 3 := (len_act_of_mem hp _).trans hx

@[simp] lemma actT_head : actT p q 0 = q 0 := X.cons_zero _ _

@[simp] lemma actT_tail : X.tail (actT p q) = act p (X.tail q) := X.tail_cons _ _

lemma actT_mul : actT (mul p q) r = actT p (actT q r) := by
  apply X.ext_tail <;> simp only [actT_head, actT_tail, act_mul]

@[simp] lemma actT_one : actT one p = p := by
  unfold actT
  rw [act_one, X.cons_tail]

@[simp] lemma actT_neg_left : actT (-p) q = actT p q := by
  unfold actT
  rw [act_neg_left]

@[simp] lemma actT_add : actT p (q+r) = actT p q + actT p r := by
  unfold actT
  rw [Pi.add_apply, X.tail_add, act_add, X.cons_add]

@[simp] lemma actT_smul (a : ℝ) : actT p (a • q) = a • actT p q := by
  unfold actT
  rw [Pi.smul_apply, smul_eq_mul, X.tail_smul, act_smul, X.cons_smul]

def actTL : X 4 →L[ℝ] X 4 :=
  (show X 4 →ₗ[ℝ] X 4 from {
    toFun := actT p
    map_add' := actT_add p
    map_smul' := fun a q => actT_smul p q a
  }).toContinuousLinearMap

lemma actTL_apply : actTL p q = actT p q := rfl

@[simp] lemma actT_zero : actT p 0 = 0 := map_zero (actTL p)

lemma dot_actT_of_mem {p : X 4} (hp : p ∈ shell 4) (x y : X 4) :
    actT p x ⬝ᵥ actT p y = x ⬝ᵥ y := by
  rw [X.dot_tail, X.dot_tail x, actT_head, actT_head, actT_tail, actT_tail, dot_act_of_mem hp]

lemma len_actT_of_mem {p : X 4} (hp : p ∈ shell 4) (x : X 4) :
    len (actT p x) = len x := by
  apply (sq_eq_sq₀ (len_nonneg _) (len_nonneg _)).mp
  rw [len_sq_dot, len_sq_dot, dot_actT_of_mem hp]

def leftL : X 4 →L[ℝ] X 4 :=
  (show X 4 →ₗ[ℝ] X 4 from {
    toFun := fun q => mul p q
    map_add' := mul_add' p
    map_smul' := fun a q => mul_smul' p q a
  }).toContinuousLinearMap

lemma leftL_apply : leftL p q = mul p q := rfl

def rightL : X 4 →L[ℝ] X 4 :=
  (show X 4 →ₗ[ℝ] X 4 from {
    toFun := fun q => mul q p
    map_add' := fun _ _ => add_mul' _ _ p
    map_smul' := fun a q => smul_mul' q p a
  }).toContinuousLinearMap

lemma rightL_apply : rightL p q = mul q p := rfl

def conjL : X 4 →L[ℝ] X 4 :=
  (show X 4 →ₗ[ℝ] X 4 from {
    toFun := fun q => conj q
    map_add' := conj_add'
    map_smul' := fun a q => conj_smul' q a
  }).toContinuousLinearMap

lemma conjL_apply : conjL q = conj q := rfl

variable {n : WithTop ℕ∞}

@[fun_prop] lemma smooth_conj : ContDiff ℝ n conj := conjL.contDiff

@[fun_prop] lemma smooth_mul :
    ContDiff ℝ n (fun x : X 4 × X 4 => mul x.1 x.2) := by
  unfold mul
  fun_prop

@[fun_prop] lemma smooth_act :
    ContDiff ℝ n (fun x : X 4 × X 3 => act x.1 x.2) := by
  unfold act
  fun_prop

@[fun_prop] lemma smooth_actT :
    ContDiff ℝ n (fun x : X 4 × X 4 => actT x.1 x.2) := by
  unfold actT
  fun_prop

@[fun_prop] lemma diff_conj : Differentiable ℝ conj :=
  (smooth_conj (n := 1)).differentiable (by trivial)

@[fun_prop] lemma diff_mul : Differentiable ℝ (fun x : X 4 × X 4 => mul x.1 x.2) :=
  (smooth_mul (n := 1)).differentiable (by trivial)

@[fun_prop] lemma diff_act : Differentiable ℝ (fun x : X 4 × X 3 => act x.1 x.2) :=
  (smooth_act (n := 1)).differentiable (by trivial)

@[fun_prop] lemma diff_actT : Differentiable ℝ (fun x : X 4 × X 4 => actT x.1 x.2) :=
  (smooth_actT (n := 1)).differentiable (by trivial)

end Spin

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
