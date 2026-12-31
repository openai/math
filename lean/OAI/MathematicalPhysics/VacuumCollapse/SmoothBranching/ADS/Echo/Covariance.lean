module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseActionFGTheory

/-!
# Covariance tools

Time translation and spatial inversion (`Bounce`). For instance,
to transport a solution in such a way that we can then project to a
symmetry sector. This keeps track of the *actual* pullbacks, including
that of the gauge vector, that of the source (tensor density) and
behavior of wall values and response coefficients.

We take advantage of these simple symmetries for some direct computations
(e.g. divergence); for transformation of the Einstein operator itself
use action covariance. All local.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo

set_option autoImplicit false

@[expose] public section
noncomputable section

open Collar FG Cal Filter Ext
open scoped Matrix

/-- Coordinate symmetry. -/
structure Bounce (F : Type) where
  time : F
  flip : Bool

namespace Bounce

variable {F : Type} (b : Bounce F)

section

variable (E : Type) [Field E]

def parity : E := if b.flip then -1 else 1

theorem parity_sq : b.parity E * b.parity E = 1 := by
  unfold parity; split <;> simp

def sign : V4 E := put 1 fun _ => b.parity E

def mat : M4 E := Matrix.diagonal (b.sign E)

theorem sign_sq (i) : b.sign E i * b.sign E i = 1 := by
  cases i using Fin.cases
  · exact one_mul _
  · simp only [sign, put_succ, parity_sq]

theorem mat_transpose : (b.mat E)ᵀ = b.mat E := (Matrix.isSymm_diagonal _).eq

theorem mat_sq : b.mat E * b.mat E = 1 := by
  rw [mat, Matrix.diagonal_mul_diagonal]
  ext; simp only [Matrix.diagonal_apply, Matrix.one_apply, sign_sq]

theorem mat_inv : (b.mat E)⁻¹ = b.mat E :=
  Matrix.inv_eq_right_inv (b.mat_sq E)

theorem mat_false (t : F) : (Bounce.mk t false).mat E = 1 := by
  have h (i) : (Bounce.mk t false).sign E i = 1 := by
    cases i using Fin.cases <;> simp [sign, put_succ, parity]
  ext; simp only [mat, Matrix.diagonal_apply, Matrix.one_apply, h]

theorem mat_border : b.mat E = border (b.parity E • 1) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [mat, Matrix.diagonal_apply, sign, border, block_succ, put_succ,
      Ne.symm (Fin.succ_ne_zero _), Matrix.one_apply]

variable [Field F] [Algebra F E]

theorem map_parity : algebraMap F E (b.parity F) = b.parity E := by
  unfold parity; split <;> simp

theorem map_sign (i) : algebraMap F E (b.sign F i) = b.sign E i := by
  cases i using Fin.cases <;> simp [sign, put_succ, map_parity]

theorem map_mat : (b.mat F).map (algebraMap F E) = b.mat E := by
  ext; simp only [mat, Matrix.map_apply, Matrix.diagonal_apply, apply_ite (algebraMap F E),
    map_zero, map_sign]

end

variable [Field F]

def space (w : V3 F) : V3 F := b.parity F • w

def pos (x : V4 F) : V4 F := put (x 0 + b.time) (b.space (tail x))

theorem space_dot (w) : b.space w ⬝ᵥ b.space w = w ⬝ᵥ w := by
  rw [space, smul_dotProduct, dotProduct_smul, smul_smul, parity_sq, one_smul]

theorem factor_space (w) : factor (b.space w) = factor w := by
  simp only [factor, space_dot]

theorem z_pos (x) : z (b.pos x) = z x := by
  simp only [z, pos, tail_put, factor_space]

theorem pos_put (t w) : b.pos (put t w) = put (t + b.time) (b.space w) := by
  simp only [pos, put_zero, tail_put]

theorem pos_pt (y t w) : b.pos (pt y t w) = pt y (t + b.time) (b.space w) := by
  rw [pt, pos_put, space, smul_comm]; rfl

theorem mat_put (t w) : b.mat F *ᵥ put t w = put t (b.space w) := by
  rw [mat_border, border, block_mulVec]
  simp [Matrix.smul_mulVec, space]

theorem pos_of_time_zero (h : b.time = 0) (x) : b.pos x = b.mat F *ᵥ x := by
  rw [pos, h, add_zero, ← mat_put, put_tail]

theorem proj_space (w) : proj (b.space w) = proj w := by
  unfold proj nn space parity; split <;> simp

theorem mat_frame (y w) : b.mat F * frame y w = frame y (b.space w) * b.mat F := by
  rw [mat_border, border, frame, frame, block_mul, block_mul]
  simp [proj_space, Matrix.smul_mulVec, Matrix.vecMul_smul]
  rw [space, smul_comm (slope y), smul_smul (b.parity F) (b.parity F), parity_sq, one_smul,
    smul_comm (rad y)]

variable {E : Type} [Field E]

def vec (X : V4 F → V4 E) (x : V4 F) : V4 E :=
  b.mat E *ᵥ X (b.pos x)

def ten (h : Disk F E) (x : V4 F) : M4 E :=
  b.mat E * h (b.pos x) * b.mat E

theorem vec_apply (X : V4 F → V4 E) (x i) : b.vec X x i = b.sign E i * X (b.pos x) i :=
  Matrix.mulVec_diagonal ..

omit [Field F] in
theorem sandwich (A : M4 E) (i j) :
    (b.mat E * A * b.mat E) i j = b.sign E i * b.sign E j * A i j := by
  rw [mat, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_right_comm]

theorem ten_apply (h : Disk F E) (x i j) :
    b.ten h x i j = b.sign E i * b.sign E j * h (b.pos x) i j :=
  b.sandwich ..

theorem symm_ten {h : Disk F E} {x} (hh : (h (b.pos x)).IsSymm) :
    (b.ten h x).IsSymm := by
  rw [Matrix.IsSymm, ten, Matrix.transpose_mul, Matrix.transpose_mul,
    mat_transpose, hh.eq, ← Matrix.mul_assoc]

theorem ten_inv (h : Disk F E) (x i j) :
    (b.ten h x)⁻¹ i j = b.sign E i * b.sign E j * (h (b.pos x))⁻¹ i j := by
  rw [ten, Matrix.mul_inv_rev, Matrix.mul_inv_rev, mat_inv, ← Matrix.mul_assoc, sandwich]

section

variable [Algebra F E]

theorem base_pos (x) : base E (b.pos x) = base E x := by
  simp only [base, g, pos, tail_put, factor_space]

theorem baseVol_pos (x) : baseVol E (b.pos x) = baseVol E x := by
  simp only [baseVol, pos, tail_put, factor_space]

theorem ten_base : b.ten (base E) = base E := by
  ext x i j
  rw [ten_apply, base_pos, base, g, Matrix.map_apply, Matrix.diagonal_apply]
  split
  · subst j; rw [sign_sq, one_mul]
  · rw [map_zero, mul_zero]

variable {h : Disk F E} {x : V4 F}

theorem radial (hh : RadialVar h (b.pos x)) : RadialVar (b.ten h) x := by
  have v : b.mat E *ᵥ (algebraMap F E ∘ put 0 (tail x)) =
      algebraMap F E ∘ put 0 (tail (b.pos x)) := by
    funext i
    rw [← map_mat, ← (algebraMap F E).map_mulVec, mat_put, pos, tail_put, Function.comp_apply]
  rw [RadialVar, ten, ← Matrix.mulVec_mulVec, v, ← Matrix.mulVec_mulVec, hh, Matrix.mulVec_zero]

variable (h)

theorem pack_ten (y t w) :
    pack (b.ten h) y t w = b.mat E * pack h y (t + b.time) (b.space w) * b.mat E := by
  have e : b.mat E * (frame y w).map (algebraMap F E) =
      (frame y (b.space w)).map (algebraMap F E) * b.mat E := by
    rw [← map_mat, ← Matrix.map_mul, mat_frame, Matrix.map_mul]
  have d := congrArg Matrix.transpose e
  rw [Matrix.transpose_mul, Matrix.transpose_mul, mat_transpose] at d
  simp only [pack, ten, pos_pt, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, e]
  rw [← Matrix.mul_assoc, d]
  simp only [Matrix.mul_assoc]

theorem gamma_ten (y t w) :
    gamma (b.ten h) y t w = gamma h y (t + b.time) (b.space w) := by
  ext i j
  simp only [gamma, Matrix.submatrix_apply, pack_ten, sandwich, sign, put_succ,
    parity_sq, one_mul]

theorem wall_ten (t w) : wall (b.ten h) t w = wall h (t + b.time) (b.space w) :=
  b.gamma_ten ..

theorem coef_ten [Spots F E] (n t w) :
    coef n (b.ten h) t w = coef n h (t + b.time) (b.space w) := by
  simp only [coef, gamma_ten]

end

/-! ## Derivatives -/

variable [LinearOrder F] [IsStrictOrderedRing F] [Streets F] [Spots F F] [City F] [Laws F F]

theorem nice_pos (x) : niceV b.pos x := by
  intro i
  cases i using Fin.cases
  · exact (nice_proj 0).add (nice_const _)
  · simp only [pos, put_succ]
    exact (nice_const _).mul (nice_proj _)

theorem D_pos (x i j) :
    D i (fun y => b.pos y j) x = if i = j then b.sign F j else 0 := by
  cases j using Fin.cases
  · simp only [pos, sign, put_zero]
    rw [D_add (nice_proj _) (nice_const _), D_const, add_zero, D_proj]
  · simp only [pos, sign, put_succ, space, Pi.smul_apply, tail, smul_eq_mul]
    rw [D_const_mul _ (nice_proj _), D_proj, mul_ite, mul_one, mul_zero]

theorem Jac_pos (x) : Jac b.pos x = b.mat F := by
  ext i j
  simp only [Jac, Matrix.of_apply, D_pos, mat, Matrix.diagonal_apply, eq_comm]

variable [Algebra F E] [Spots F E] [Laws F E] {x : V4 F}

theorem D_comp_pos {f : V4 F → E} (h : nice f (b.pos x)) (i) :
    D i (fun y => f (b.pos y)) x = b.sign E i * D i f (b.pos x) := by
  rw [D_comp h (b.nice_pos x)]
  simp only [D_pos, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Algebra.smul_def, map_sign]

variable {X : V4 F → V4 E} {g h : Disk F E}

theorem nice_vec (hx : niceV X (b.pos x)) : niceV (b.vec X) x :=
  (niceM.const _).mulVec (hx.comp (b.nice_pos x))

theorem nice_ten (hg : niceM g (b.pos x)) : niceM (b.ten g) x :=
  ((niceM.const _).mul (hg.comp (b.nice_pos x))).mul (.const _)

open Ext.EE.Spot

theorem dv_vec (hx : niceV X (b.pos x)) (i a) :
    dv (b.vec X) x i a = b.sign E i * b.sign E a * dv X (b.pos x) i a := by
  simp only [dv_apply, vec_apply]
  rw [D_const_mul _ ((hx a).comp (b.nice_pos x)), D_comp_pos _ (hx a),
    ← mul_assoc, mul_comm (b.sign E a)]

theorem dm_ten (hg : niceM g (b.pos x)) (i j k) :
    dm (b.ten g) x i j k =
      b.sign E j * b.sign E k * b.sign E i * dm g (b.pos x) i j k := by
  simp only [dm_apply, ten_apply]
  rw [D_const_mul _ ((hg j k).comp (b.nice_pos x)), D_comp_pos _ (hg j k), ← mul_assoc]

/-! ## Lie derivative and divergence -/

-- To pay for a (summed-out) index in the sign rule.

omit [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Streets F] [Spots F F]
  [City F] [Laws F F] [Algebra F E] [Spots F E] [Laws F E] in
private theorem pay (i) {p q : E} (h : p = b.sign E i * b.sign E i * q) : p = q := by
  rwa [sign_sq, one_mul] at h

theorem lieCov_ten (hx : niceV X (b.pos x)) (hg : niceM g (b.pos x)) :
    lieCov (b.vec X) (b.ten g) x = b.ten (lieCov X g) x := by
  ext i j
  simp only [ten_apply, lieCov, EE.lieCov, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => b.pay a ?_
  rw [dv_vec _ hx, dv_vec _ hx, vec_apply, dm_ten _ hg]
  ring

omit [LinearOrder F] [IsStrictOrderedRing F] [Streets F] [Spots F F]
  [City F] [Laws F F] [Algebra F E] [Spots F E] [Laws F E] in
theorem pair_ten :
    EE.pair (b.ten g x) (b.ten h x) = EE.pair (g (b.pos x)) (h (b.pos x)) := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    b.pay i (b.pay j ?_)
  rw [ten_apply, ten_apply]
  ring

variable [Algebra ℚ E]

theorem christ_ten (hg : niceM g (b.pos x)) (i j k) :
    christ (b.ten g) x i j k =
      b.sign E i * b.sign E j * b.sign E k * christ g (b.pos x) i j k := by
  unfold christ EE.christ
  rw [mul_left_comm _ EE.half, Finset.mul_sum (a := _ * _ * _)]
  refine congrArg (EE.half * ·) (Finset.sum_congr rfl fun a _ => b.pay a ?_)
  rw [ten_inv, dm_ten _ hg, dm_ten _ hg, dm_ten _ hg]
  ring

theorem divDen_ten (hg : niceM g (b.pos x)) (hh : niceM h (b.pos x)) :
    divDen (b.ten g) (b.ten h) x = b.vec (divDen g h) x := by
  funext i
  simp only [vec_apply, divDen, EE.divDen, mul_add, Finset.mul_sum]
  apply congrArg₂
  · refine Finset.sum_congr rfl fun j _ => b.pay j ?_
    rw [dm_ten _ hh]; ring
  · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
      b.pay j (b.pay k ?_)
    rw [christ_ten _ hg, ten_apply]; ring

open WAction

variable [Collar.Theory]

omit [Algebra ℚ E] in
theorem vec_dz : b.vec (dz E z) x = dz E z x := by
  funext i
  simp only [vec_apply, dz]
  rw [← D_comp_pos b (nice_map (nice_z _))]
  simp only [z_pos]

theorem divB_ten (hg : niceM g (b.pos x)) (hh : niceM h (b.pos x)) :
    divB z (b.ten g) (b.ten h) x = b.vec (divB z g h) x := by
  rw [divB, divDen_ten _ hg hh, pair_ten, ← vec_dz b]
  unfold vec divB ten
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, mat_inv,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, z_pos,
    Matrix.mulVec_mulVec (v := dz E z (b.pos x)), mat_sq, Matrix.one_mulVec]

theorem divB_base (hh : niceM h (b.pos x)) :
    divB z (base E) (b.ten h) x = b.vec (divB z (base E) h) x := by
  simpa only [ten_base] using b.divB_ten FG.nice_base hh

/-! ## Action -/

omit [Algebra ℚ E] [Collar.Theory] [Spots F E] [Laws F E] in
theorem jac : WAction.jac E b.pos x = b.mat E := by
  rw [WAction.jac, Jac_pos, map_mat]

omit [Algebra ℚ E] [Collar.Theory] [Spots F E] [Laws F E] in
theorem pull (g : Disk F E) : WAction.pull b.pos 1 g = b.ten g := by
  ext
  rw [WAction.pull, jac, mat_transpose, Pi.one_apply, one_pow, one_smul, ten]

omit [Algebra ℚ E] [Collar.Theory] [Spots F E] [Laws F E] in
theorem pullT (o) (g : Disk F E) : WAction.pullT b.pos 1 o 1 g = b.ten g := by
  cases o
  · exact b.pull g
  · exact b.pull g
  · funext x
    simp only [WAction.pullT, jac, mat_inv, mat_transpose, Pi.one_apply,
      one_pow, one_smul, ten]

variable [WAction.Theory] {μ : V4 F → E}

theorem covariant (hg : IsMetricAt g (b.pos x)) (hz : z x ≠ 0) (hμ : μ (b.pos x) = μ x) :
    Covariant b.pos 1 z z g x μ μ 1 := by
  refine WAction.Theory.covariant (Fintype.card_fin _) (b.nice_pos x) ?_
    (nice_const _) one_ne_zero (nice_z _) (by rwa [z_pos]) ?_ hg _ _ _ ?_
  · rw [Jac_pos]
    intro e
    apply one_ne_zero (α := F)
    rw [← Matrix.det_one (n := Fin 4), ← b.mat_sq, Matrix.det_mul, e, zero_mul]
  · exact Eventually.of_forall fun _ => by rw [z_pos, one_mul]
  · rw [hμ, one_mul, one_pow, one_smul]

theorem dT_base (hz : z x ≠ 0) (hh : SymAt h (b.pos x)) (hμ : μ (b.pos x) = μ x) (o) :
    dT o z μ (base E) (b.ten h) x = b.ten (dT o z μ (base E) h) x := by
  simpa only [pull, ten_base, pullT] using
    (b.covariant metric_base hz hμ).dT_pull o hh

theorem dS_base (hz : z x ≠ 0) (hh : SymAt h (b.pos x)) :
    dS z (baseVol E) (base E) (b.ten h) x = b.ten (dS z (baseVol E) (base E) h) x :=
  b.dT_base hz hh (b.baseVol_pos _) _

end Bounce

/-! ## Linearity tools for the divergence

Including multiplying by a (possibly secular) scalar.
-/

open Ext.EE.Spot WAction

variable {ι F E : Type} [Fintype ι] [DecidableEq ι]
  [Field F] [Field E] [Algebra F E] [Algebra ℚ E]
  [Streets F] [Spots F F] [Spots F E] [Laws F E]
  {z : (ι → F) → F} {g h k : Tensor ι F E} {x : ι → F}

theorem divB_add (hh : niceM h x) (hk : niceM k x) :
    divB z g (fun y => h y + k y) x = divB z g h x + divB z g k x := by
  funext i
  simp only [divB, divDen, EE.divDen, dm_add hh hk, EE.pair, Pi.add_apply, Pi.smul_apply,
    Matrix.add_apply, mul_add, Finset.sum_add_distrib, smul_add, add_smul]
  abel

theorem divB_smul {a : (ι → F) → E} (ha : nice a x) (hh : niceM h x) :
    divB z g (fun y => a y • h y) x =
      z x • ((fun i => D i a x) ᵥ* h x) + a x • divB z g h x := by
  have p : EE.pair (g x) (a x • h x) = a x * EE.pair (g x) (h x) := by
    simp only [EE.pair, Matrix.smul_apply, smul_eq_mul, mul_left_comm _ (a x), Finset.mul_sum]
  have d : divDen g (fun y => a y • h y) x =
      ((fun i => D i a x) ᵥ* h x) + a x • divDen g h x := by
    funext i
    simp only [divDen, EE.divDen, dm_smul ha hh, Matrix.add_apply, Matrix.smul_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      mul_left_comm _ (a x), mul_add, Finset.mul_sum, add_assoc]
    rfl
  rw [divB, p, d, smul_add, add_assoc, mul_smul, smul_comm _ (a x), ← smul_add]
  rfl

theorem divB_const_smul (r : E) (hh : niceM h x) :
    divB z g (fun y => r • h y) x = r • divB z g h x := by
  have d : (fun i => D i (fun _ => r) x) = 0 := funext fun i => D_const _ _
  rw [divB_smul (nice_const _) hh, d, Matrix.zero_vecMul, smul_zero, zero_add]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo
