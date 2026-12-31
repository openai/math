module

public import OAI.MathematicalPhysics.NewtonianGravity.CacheSpace
public import OAI.MathematicalPhysics.NewtonianGravity.Center
public import OAI.MathematicalPhysics.NewtonianGravity.Symp.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Pair

open ContinuousLinearMap

/-!
## Instance cache

For performance, `open scoped OAI.MathematicalPhysics.NewtonianGravity.Pair` prioritizes instances below (definitionally
equal to standard ones; assume canonical real max-norm plane instances).
-/

cache_space (priority := 1001) Pair

abbrev End := Pair →L[ℝ] Pair

cache_space (priority := 1001) End

scoped instance (priority := 1001) endRing : Ring End := inferInstance
scoped instance (priority := 1001) : Semiring End := endRing.toSemiring
scoped instance (priority := 1001) : Mul End := endRing.toMul
scoped instance (priority := 1001) : One End := endRing.toOne
scoped instance (priority := 1001) : Monoid End := endRing.toMonoid
scoped instance (priority := 1001) : Algebra ℝ End := inferInstance

/-! ## Coordinates -/

abbrev area : Symp.Bil Pair := Symp.canon ℝ

def e₁ : Pair := (1, 0)
def e₂ : Pair := (0, 1)

variable (A B : End) (x y : Pair)

section Algebra
variable (c : ℝ)

theorem area_apply : area x y = x.1 * y.2 - y.1 * x.2 := by
  simp only [area, Symp.canon_apply, RCLike.inner_apply, conj_trivial, mul_comm]

@[simp] theorem fst_e₁ : e₁.1 = 1 := rfl
@[simp] theorem snd_e₁ : e₁.2 = 0 := rfl
@[simp] theorem fst_e₂ : e₂.1 = 0 := rfl
@[simp] theorem snd_e₂ : e₂.2 = 1 := rfl

theorem expand : x = x.1 • e₁ + x.2 • e₂ := by
  simp [e₁, e₂]

theorem map_expand {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Pair →L[ℝ] E) (x : Pair) : f x = x.1 • f e₁ + x.2 • f e₂ := by
  conv_lhs => rw [expand x, map_add, map_smul, map_smul]

theorem map_ext {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : Pair →L[ℝ] E} (h₁ : f e₁ = g e₁) (h₂ : f e₂ = g e₂) : f = g :=
  ContinuousLinearMap.ext fun v => by rw [map_expand f, map_expand g v, h₁, h₂]

/-- Assemble an endomorphism from its two columns. -/
def cols : (Pair × Pair) →L[ℝ] End :=
  (smulRightL ℝ Pair Pair (fst ℝ ℝ ℝ)).coprod
    (smulRightL ℝ Pair Pair (snd ℝ ℝ ℝ))

theorem cols_apply (p : Pair × Pair) (x : Pair) :
    cols p x = x.1 • p.1 + x.2 • p.2 := rfl

@[simp]
theorem cols_e₁ (p : Pair × Pair) : cols p e₁ = p.1 := by
  rw [cols_apply, fst_e₁, snd_e₁, one_smul, zero_smul, add_zero]

@[simp]
theorem cols_e₂ (p : Pair × Pair) : cols p e₂ = p.2 := by
  rw [cols_apply, fst_e₂, snd_e₂, zero_smul, one_smul, zero_add]

@[simp]
theorem cols_recover : cols (A e₁, A e₂) = A :=
  map_ext (cols_e₁ _) (cols_e₂ _)

theorem mul_apply_pair : (A * B) x = A (B x) := rfl

theorem mul_cols (p : Pair × Pair) :
    A * cols p = cols (A p.1, A p.2) :=
  (cols_recover _).symm.trans (by rw [mul_apply_pair, mul_apply_pair, cols_e₁, cols_e₂])

/-! ## Determinant and area -/

theorem det_eq :
    A.det = (A e₁).1 * (A e₂).2 - (A e₂).1 * (A e₁).2 := by
  rw [det, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, Module.Basis.finTwoProd_zero,
    Module.Basis.finTwoProd_one, Module.Basis.coe_finTwoProd_repr]
  rfl

theorem det_one : (1 : End).det = 1 :=
  map_one LinearMap.det

theorem det_mul : (A * B).det = A.det * B.det :=
  map_mul LinearMap.det _ _

theorem det_pow (n : ℕ) : (A ^ n).det = A.det ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, det_one]
  | succ _ ih => rw [pow_succ, pow_succ, det_mul, ih]

theorem det_smul : (c • A).det = c ^ 2 * A.det := by
  refine (LinearMap.det_smul c A.toLinearMap).trans ?_
  rw [Module.finrank_prod, Module.finrank_self]

theorem det_neg : (-A).det = A.det := by
  rw [← neg_one_smul ℝ A, det_smul, neg_one_sq, one_mul]

theorem det_cols (p : Pair × Pair) : (cols p).det = area p.1 p.2 := by
  rw [det_eq, cols_e₁, cols_e₂, area_apply]

theorem area_map : area (A x) (A y) = A.det * area x y :=
  calc
    _ = (cols (A x, A y)).det := (det_cols _).symm
    _ = _ := by rw [← mul_cols A (x, y), det_mul, det_cols]

theorem preserves_smul_iff :
    Symp.Preserves (c • area) area A ↔ A.det = c := by
  constructor
  · intro h
    have hp := h e₁ e₂
    rw [area_map, smul_apply, smul_apply, smul_eq_mul,
      show area e₁ e₂ = 1 by simp [area_apply], mul_one, mul_one] at hp
    exact hp
  · intro h x y
    rw [area_map, h]
    rfl

theorem preserves_iff :
    Symp.Preserves area area A ↔ A.det = 1 := by
  simpa only [one_smul] using preserves_smul_iff A 1

/-! ## Trace and adjugate -/

/-- Trace. -/
def tr : End →L[ℝ] ℝ :=
  (fst ℝ ℝ ℝ).comp (apply ℝ Pair e₁) + (snd ℝ ℝ ℝ).comp (apply ℝ Pair e₂)

theorem tr_eq : tr A = (A e₁).1 + (A e₂).2 := rfl

/-- Adjugate. -/
def adj : End →L[ℝ] End :=
  tr.smulRight (1 : End) - 1

theorem adj_eq : adj A = tr A • (1 : End) - A := rfl

@[simp]
theorem tr_one : tr 1 = 2 := one_add_one_eq_two

@[simp]
theorem adj_one : adj 1 = 1 := by
  rw [adj_eq, tr_one, two_smul, add_sub_cancel_right]

@[simp]
theorem tr_adj : tr (adj A) = tr A := by
  rw [adj_eq, map_sub, map_smul, tr_one, smul_eq_mul, mul_two, add_sub_cancel_right]

@[simp]
theorem adj_adj : adj (adj A) = A := by
  rw [adj_eq, tr_adj, adj_eq, sub_sub_cancel]

theorem adj_e₁ : adj A e₁ = ((A e₂).2, -(A e₁).2) := by
  rw [adj_eq, tr_eq]
  apply Prod.ext
  · change (_ + _) * 1 - (A e₁).1 = _
    rw [mul_one, add_sub_cancel_left]
  · change _ * 0 - (A e₁).2 = _
    rw [mul_zero, zero_sub]

theorem adj_e₂ : adj A e₂ = (-(A e₂).1, (A e₁).1) := by
  rw [adj_eq, tr_eq]
  apply Prod.ext
  · change _ * 0 - (A e₂).1 = _
    rw [mul_zero, zero_sub]
  · change (_ + _) * 1 - (A e₂).2 = _
    rw [mul_one, add_sub_cancel_right]

theorem area_ext {x y : Pair} (h : ∀ z, area x z = area y z) : x = y := by
  simp only [area_apply] at h
  apply Prod.ext
  · simpa only [fst_e₂, snd_e₂, mul_one, zero_mul, sub_zero] using h e₂
  · simpa only [fst_e₁, snd_e₁, mul_zero, one_mul, zero_sub, neg_inj] using h e₁

private theorem area_aux (a b x y : Pair) :
    area (x.1 • (b.2, -a.2) + x.2 • (-b.1, a.1)) y =
      area x (y.1 • a + y.2 • b) := by
  simp only [area_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem area_adj : area (adj A x) y = area x (A y) := by
  rw [map_expand (adj A) x, map_expand A y, adj_e₁, adj_e₂]
  exact area_aux _ _ _ _

theorem adj_mul : adj (A * B) = adj B * adj A :=
  ContinuousLinearMap.ext fun v => area_ext fun z => by
    rw [area_adj, mul_apply_pair, mul_apply_pair, area_adj, area_adj]

@[simp]
theorem det_adj : (adj A).det = A.det := by
  rw [det_eq, adj_e₁, adj_e₂, det_eq]
  dsimp only
  rw [neg_mul_neg, mul_comm]

theorem adj_mul_self : adj A * A = A.det • (1 : End) :=
  ContinuousLinearMap.ext fun v => area_ext fun z => by
    rw [mul_apply_pair, area_adj, area_map, smul_apply, map_smul, smul_apply]
    rfl

theorem mul_adj_self : A * adj A = A.det • (1 : End) := by
  simpa only [adj_adj, det_adj] using adj_mul_self (adj A)

theorem tr_adj_mul_comm : tr (adj A * B) = tr (adj B * A) := by
  rw [← tr_adj, adj_mul, adj_adj]

theorem tr_mul_comm : tr (A * B) = tr (B * A) := by
  have h := tr_adj_mul_comm A B
  simp only [adj_eq, sub_mul, smul_mul_assoc, one_mul,
    map_sub, map_smul, smul_eq_mul] at h
  rwa [mul_comm, sub_right_inj] at h

theorem cayley_hamilton : A ^ 2 = tr A • A - A.det • (1 : End) := by
  rw [← adj_mul_self, adj_eq, sub_mul, smul_mul_assoc, one_mul, sub_sub_cancel, sq]

theorem tr_adj_mul_self : tr (adj A * A) = 2 * A.det := by
  rw [adj_mul_self, map_smul, tr_one, smul_eq_mul, mul_comm]

theorem det_add : (A + B).det = A.det + tr (adj A * B) + B.det := by
  apply mul_left_cancel₀ (two_ne_zero' ℝ)
  rw [mul_add, mul_add, ← tr_adj_mul_self, ← tr_adj_mul_self, ← tr_adj_mul_self]
  rw [map_add adj, add_mul, mul_add, mul_add, map_add, map_add, map_add,
    tr_adj_mul_comm B A, two_mul, ← add_assoc, add_assoc (tr (adj A * A))]

private theorem inv_aux (h : A.det ≠ 0) :
    A * (A.det⁻¹ • adj A) = 1 ∧ (A.det⁻¹ • adj A) * A = 1 := by
  rw [mul_smul_comm, mul_adj_self, smul_mul_assoc, adj_mul_self, inv_smul_smul₀ h]
  exact ⟨rfl, rfl⟩

theorem isInvertible_iff : A.IsInvertible ↔ A.det ≠ 0 := by
  constructor
  · intro h
    have he : A.det * A.inverse.det = 1 :=
      (det_mul _ _).symm.trans ((congrArg det h.self_comp_inverse).trans det_one)
    exact left_ne_zero_of_mul_eq_one he
  · intro h
    exact .of_inverse (inv_aux A h).1 (inv_aux A h).2

theorem inverse_eq : A.inverse = A.det⁻¹ • adj A := by
  by_cases h : A.det = 0
  · rw [inverse_of_not_isInvertible (by rwa [isInvertible_iff, not_not]),
      h, inv_zero, zero_smul]
  · exact ContinuousLinearMap.inverse_eq (inv_aux A h).1 (inv_aux A h).2

section detOne
variable {A} (h : A.det = 1)
include h

theorem adj_mul_cancel : adj A * A = 1 := by rw [adj_mul_self, h, one_smul]
theorem mul_adj_cancel : A * adj A = 1 := by rw [mul_adj_self, h, one_smul]

theorem inverse_eq_adj : A.inverse = adj A := by
  rw [inverse_eq, h, inv_one, one_smul]

end detOne

/-- Derivative of determinant. -/
def ddet : End →L[ℝ] End →L[ℝ] ℝ :=
  ((compL ℝ End End ℝ) tr).comp ((mul ℝ End).comp adj)

theorem ddet_apply : ddet A B = tr (adj A * B) := rfl

private theorem det_fun : (det : End → ℝ) = fun M => 2⁻¹ * ddet M M := by
  funext M
  rw [ddet_apply, tr_adj_mul_self, inv_mul_cancel_left₀ (two_ne_zero' ℝ)]

private theorem quad {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : E →L[ℝ] E →L[ℝ] ℝ) (sym : ∀ a b, d a b = d b a) (a : E) :
    HasFDerivAt (fun x => 2⁻¹ * d x x) (d a) a := by
  have h := d.hasFDerivAt.clm_apply (hasFDerivAt_id a)
  refine (h.const_mul _).congr_fderiv (ContinuousLinearMap.ext fun b => ?_)
  change 2⁻¹ * (d a b + d b a) = d a b
  rw [sym b a, ← two_mul, inv_mul_cancel_left₀ (two_ne_zero' ℝ)]

theorem hasFDerivAt_det : HasFDerivAt det (ddet A) A := by
  rw [det_fun]
  exact quad ddet tr_adj_mul_comm A

private theorem quad_cd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : E →L[ℝ] E →L[ℝ] ℝ) {n} :
    ContDiff ℝ n (fun x => 2⁻¹ * d x x) :=
  contDiff_const.mul (d.contDiff.clm_apply contDiff_id)

theorem contDiff_det {n} : ContDiff ℝ n (det : End → ℝ) := by
  rw [det_fun]
  exact quad_cd ddet

end Algebra

/-! ## Entries -/

section
variable (a b c d : ℝ)

/-- Matrix in row order. -/
def mat : End :=
  cols ((a, c), (b, d))

@[simp] theorem mat_e₁ : mat a b c d e₁ = (a, c) := cols_e₁ _
@[simp] theorem mat_e₂ : mat a b c d e₂ = (b, d) := cols_e₂ _

@[simp]
theorem mat_recover : mat (A e₁).1 (A e₂).1 (A e₁).2 (A e₂).2 = A :=
  cols_recover A

@[simp]
theorem tr_mat : tr (mat a b c d) = a + d := by
  rw [tr_eq, mat_e₁, mat_e₂]

@[simp]
theorem det_mat : (mat a b c d).det = a * d - b * c := by
  rw [det_eq, mat_e₁, mat_e₂]

@[simp]
theorem adj_mat : adj (mat a b c d) = mat d (-b) (-c) a := by
  apply map_ext
  · rw [adj_e₁, mat_e₂, mat_e₁, mat_e₁]
  · rw [adj_e₂, mat_e₂, mat_e₁, mat_e₂]

theorem mat_apply (x : Pair) :
    mat a b c d x = (a * x.1 + b * x.2, c * x.1 + d * x.2) := by
  rw [mul_comm a, mul_comm b, mul_comm c, mul_comm d]
  rfl

theorem mat_mul (a' b' c' d' : ℝ) :
    mat a b c d * mat a' b' c' d' =
      mat (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d') := by
  apply map_ext
  · rw [mul_apply_pair, mat_e₁, mat_apply, mat_e₁]
  · rw [mul_apply_pair, mat_e₂, mat_apply, mat_e₂]

theorem mat_add (a' b' c' d' : ℝ) :
    mat a b c d + mat a' b' c' d' = mat (a + a') (b + b') (c + c') (d + d') :=
  (cols.map_add _ _).symm

theorem smul_mat (t : ℝ) :
    t • mat a b c d = mat (t * a) (t * b) (t * c) (t * d) :=
  (cols.map_smul _ _).symm

theorem one_eq_mat : (1 : End) = mat 1 0 0 1 :=
  (mat_recover 1).symm
end

/-! ## Rotations -/

open Real (cos sin)
open scoped Real

variable (θ φ : ℝ)

/-- Positive quarter-turn. -/
def J : End := mat 0 (-1) 1 0

theorem J_apply : J x = (-x.2, x.1) := by
  rw [J, mat_apply, zero_mul, neg_one_mul, zero_add, one_mul, zero_mul, add_zero]

@[simp] theorem tr_J : tr J = 0 := by rw [J, tr_mat, zero_add]
@[simp] theorem det_J : J.det = 1 := by rw [J, det_mat, zero_mul, mul_one, zero_sub, neg_neg]

@[simp]
theorem adj_J : adj J = -J := by
  rw [adj_eq, tr_J, zero_smul, zero_sub]

@[simp]
theorem J_mul_J : J * J = -1 := by
  rw [← sq, cayley_hamilton, tr_J, zero_smul, det_J, one_smul, zero_sub]

@[simp]
theorem norm_J_apply : ‖J x‖ = ‖x‖ := by
  rw [J_apply, Prod.norm_def, Prod.norm_def]
  dsimp only
  rw [norm_neg, max_comm]

/-- Rotation by an angle in radians. -/
def rot (θ : ℝ) : End := cos θ • (1 : End) + sin θ • J

theorem rot_eq_mat :
    rot θ = mat (cos θ) (-sin θ) (sin θ) (cos θ) := by
  rw [rot, one_eq_mat, J, smul_mat, smul_mat, mat_add, mul_one, mul_zero, mul_zero,
    mul_neg_one, mul_one, add_zero, zero_add, zero_add]

theorem rot_apply (x : Pair) :
    rot θ x = (cos θ * x.1 - sin θ * x.2, sin θ * x.1 + cos θ * x.2) := by
  rw [rot_eq_mat, mat_apply, neg_mul, sub_eq_add_neg]

@[simp]
theorem tr_rot : tr (rot θ) = 2 * cos θ := by
  rw [rot_eq_mat, tr_mat, two_mul]

@[simp]
theorem det_rot : (rot θ).det = 1 := by
  rw [rot_eq_mat, det_mat, neg_mul, sub_neg_eq_add, ← sq, ← sq, Real.cos_sq_add_sin_sq]

@[simp]
theorem adj_rot : adj (rot θ) = rot (-θ) := by
  rw [rot_eq_mat, adj_mat, rot_eq_mat, Real.cos_neg, Real.sin_neg]

@[simp]
theorem inverse_rot : (rot θ).inverse = rot (-θ) :=
  (inverse_eq_adj (det_rot _)).trans (adj_rot _)

@[simp]
theorem rot_zero : rot 0 = 1 := by
  rw [rot, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero]

theorem rot_pi_div_two : rot (π / 2) = J := by
  rw [rot, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_smul, one_smul, zero_add]

theorem rot_pi : rot π = -1 := by
  rw [rot, Real.cos_pi, Real.sin_pi, neg_smul, one_smul, zero_smul, add_zero]

theorem rot_add : rot (θ + φ) = rot θ * rot φ := by
  rw [rot_eq_mat, rot_eq_mat, rot_eq_mat, mat_mul, Real.cos_add, Real.sin_add,
    neg_mul, mul_neg, neg_mul, mul_neg, sub_eq_add_neg]
  rw [neg_add_rev, add_comm (-(sin θ * sin φ))]

theorem rot_pow (n : ℕ) : rot θ ^ n = rot (n * θ) := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul, rot_zero]
  | succ n h => rw [pow_succ, h, Nat.cast_succ, add_mul, one_mul, rot_add]

theorem rot_mul_comm : rot θ * rot φ = rot φ * rot θ := by
  rw [← rot_add, ← rot_add, add_comm]

theorem J_rot_comm : J * rot θ = rot θ * J := by
  rw [← rot_pi_div_two, rot_mul_comm]

theorem rot_periodic : Function.Periodic rot (2 * π) := fun a => by
  rw [rot, Real.cos_add_two_pi, Real.sin_add_two_pi]
  rfl

@[simp] theorem norm_e₁ : ‖e₁‖ = 1 := by simp [e₁]
@[simp] theorem norm_e₂ : ‖e₂‖ = 1 := by simp [e₂]

@[simp]
theorem norm_J : ‖J‖ = 1 := by
  apply le_antisymm
  · exact J.opNorm_le_bound zero_le_one (fun x => by rw [norm_J_apply, one_mul])
  · have h := J.le_opNorm e₁
    rwa [norm_J_apply, norm_e₁, mul_one] at h

theorem norm_rot_le : ‖rot θ‖ ≤ 2 := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_J, norm_one, mul_one, mul_one, ← one_add_one_eq_two]
  exact add_le_add (Real.abs_cos_le_one _) (Real.abs_sin_le_one _)

theorem contDiff_rot {n} : ContDiff ℝ n rot :=
  (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)

theorem hasDerivAt_rot : HasDerivAt rot (rot θ * J) θ := by
  have : rot θ * J = (- sin θ) • (1 : End) + cos θ • J := by
    rw [rot, add_mul, smul_mul_assoc, smul_mul_assoc, J_mul_J, one_mul,
      smul_neg, neg_smul, add_comm]
  rw [this]
  exact ((Real.hasDerivAt_cos _).smul_const _).add ((Real.hasDerivAt_sin _).smul_const _)

/-! ## Collinearity -/

theorem area_self : area x x = 0 := by rw [area_apply, sub_self]

theorem area_smul_sub (z : Pair) :
    area x z • y - area y z • x = area x y • z := by
  simp only [area_apply]
  apply Prod.ext
  · simp only [Prod.fst_sub, Prod.smul_fst, smul_eq_mul]
    ring
  · simp only [Prod.snd_sub, Prod.smul_snd, smul_eq_mul]
    ring

theorem exists_area_ne_zero {x : Pair} (hx : x ≠ 0) : ∃ z, area x z ≠ 0 := by
  by_contra! h
  exact hx (area_ext fun z => by rw [h, map_zero, zero_apply])

theorem area_eq_zero_iff {x y : Pair} (hx : x ≠ 0) :
    area x y = 0 ↔ ∃ c : ℝ, y = c • x := by
  constructor
  · intro h
    obtain ⟨z, hz⟩ := exists_area_ne_zero hx
    have e := area_smul_sub x y z
    rw [h, zero_smul, sub_eq_zero] at e
    exact ⟨(area x z)⁻¹ * area y z, by rw [mul_smul, ← e, inv_smul_smul₀ hz]⟩
  · rintro ⟨c, rfl⟩
    rw [map_smul, area_self, smul_zero]

end OAI.MathematicalPhysics.NewtonianGravity.Pair
