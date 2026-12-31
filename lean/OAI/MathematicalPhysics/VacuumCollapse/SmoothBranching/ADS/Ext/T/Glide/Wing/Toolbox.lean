module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Wing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.BeltGeometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Jac
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Swift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.BigZ
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KSolve.Solver
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Field
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI

/-!
# Wing toolbox

Tools for the wing construction (`Wing.Theory`).

* Part 1: Matrix tools (`Solid` limited and invertible, two-by-two blocks,
  fiber extensions). Numerical estimates (`Aileron` for meridian
  blocks close to orthogonal, `Almost` for metrics near Minkowski):
  orbit-space block and spatial entries; almost meridional null
  vectors, projective connection errors and bending.
* Part 2: Calculus of coordinate changes and moving planes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Wing

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped KSolve

section

open ZoomCalc Filter Set
open scoped Topology

open ZoomCalc.Cart ZoomCalc.BigZ Jacobian
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise Swift

variable [Zoom]

abbrev V := KV 4
abbrev M := KMat 4 4
abbrev W := KV 2
abbrev N := KMat 2 2

def ev (i : Fin 4) : V := Pi.single i 1

section Matrix

variable {n : ℕ} {X Y : KMat n n}

lemma inj (h : X.det ≠ 0) : Function.Injective X.mulVec :=
  Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr h.isUnit)

lemma iv_mul (h : X.det ≠ 0) : X⁻¹ * X = 1 := Matrix.nonsing_inv_mul X h.isUnit
lemma mul_iv (h : X.det ≠ 0) : X * X⁻¹ = 1 := Matrix.mul_nonsing_inv X h.isUnit

lemma iv_vec (h : X.det ≠ 0) (v) : X⁻¹ *ᵥ X *ᵥ v = v := by
  rw [Matrix.mulVec_mulVec, iv_mul h, Matrix.one_mulVec]

lemma vec_iv (h : X.det ≠ 0) (v) : X *ᵥ X⁻¹ *ᵥ v = v := by
  rw [Matrix.mulVec_mulVec, mul_iv h, Matrix.one_mulVec]

lemma iv (h : X.det ≠ 0) : X⁻¹.det ≠ 0 := by
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
  exact inv_ne_zero h

lemma loss_iv (h : X.det ≠ 0) {p} (k : Price (-p) X.det) : Low p X⁻¹.det := by
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
  simpa only [neg_neg] using k.inv h

lemma symm_conj (h : X.IsSymm) (Y) : (Yᵀ * X * Y).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    h.eq, mul_assoc]

lemma det_conj (Y X : KMat n n) : (Yᵀ * X * Y).det = X.det * Y.det ^ 2 := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  ring

lemma neg_conj (h : X.det < 0) (k : Y.det ≠ 0) : (Yᵀ * X * Y).det < 0 := by
  rw [det_conj]
  exact mul_neg_of_neg_of_pos h (sq_pos_of_ne_zero k)

lemma low_conj {p q} (h : Low p X.det) (k : Low q Y.det) :
    Low (p+2*q) (Yᵀ * X * Y).det := by
  rw [det_conj]
  exact h.mul (by simpa only [Nat.cast_ofNat] using k.pow 2)

lemma twice (Y Z X : KMat n n) :
    Yᵀ * (Zᵀ * X * Z) * Y = (Z * Y)ᵀ * X * (Z * Y) := by
  simp only [Matrix.transpose_mul, mul_assoc]

lemma twice_iv (X : KMat n n) (k : Y.det ≠ 0) :
    Y⁻¹ᵀ * (Yᵀ * X * Y) * Y⁻¹ = X := by
  rw [twice, mul_iv k, Matrix.transpose_one, one_mul, mul_one]

/-! Limited matrix calculus -/

lemma lim_sum {ι : Type} [Fintype ι] {f : ι → K} (h : ∀ i, Limited (f i)) :
    Limited (∑ i, f i) :=
  Finset.sum_induction f _ (fun _ _ => Limited.add) Limited.zero fun i _ => h i

lemma lim_prod {ι : Type} [Fintype ι] {f : ι → K} (h : ∀ i, Limited (f i)) :
    Limited (∏ i, f i) :=
  Finset.prod_induction f _ (fun _ _ => Limited.mul) Limited.one fun i _ => h i

lemma lim_i {v : KV n} (h : Limited v) (i) : Limited (v i) := limited_pi_iff.mp h i

lemma lim_e (h : Limited X) (i j) : Limited (X i j) := limited_matrix_iff.mp h i j

lemma lim_tr (h : Limited X) : Limited Xᵀ :=
  limited_matrix_iff.mpr fun i j => lim_e h j i

lemma lim_vec {v : KV n} (h : Limited X) (k : Limited v) : Limited (X *ᵥ v) :=
  limited_pi_iff.mpr fun i => lim_sum fun j => (lim_e h i j).mul (lim_i k j)

lemma lim_basis (i : Fin n) : Limited (Pi.single i (1 : K) : KV n) :=
  limited_pi_iff.mpr fun j => by
    rw [Pi.single_apply]
    split
    · exact .one
    · exact .zero

lemma lim_ev (i) : Limited (ev i) := lim_basis i

lemma lim_det (h : Limited X) : Limited X.det := by
  rw [Matrix.det_apply']
  refine lim_sum fun σ => Limited.mul ?_ (lim_prod fun i => lim_e h _ _)
  rw [← map_intCast K.real]
  exact .real _

lemma lim_adj (h : Limited X) : Limited X.adjugate :=
  limited_matrix_iff.mpr fun i j => by
    rw [Matrix.adjugate_apply]
    refine lim_det (limited_matrix_iff.mpr fun k l => ?_)
    rw [Matrix.updateRow_apply]
    split
    · exact lim_i (lim_basis i) l
    · exact lim_e h k l

lemma lim_iv (h : Limited X) (k : Limited X.det⁻¹) : Limited X⁻¹ := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv]
  exact k.smul (lim_adj h)

structure Solid (X : KMat n n) : Prop where
  val : Limited X
  det : X.det ≠ 0
  inv : Limited X⁻¹

lemma lim_recip {x : K} (h : 1/2 ≤ |x|) : Limited x⁻¹ :=
  Limited.of_bound (r := 2) (by
    rw [map_ofNat, abs_inv]
    rw [inv_le_comm₀ (by linarith only [h]) (by norm_num)]
    simpa only [one_div] using h)

lemma lim_bd {x y : K} (h : Limited y) (k : |x| ≤ y) : Limited x :=
  h.of_abs_le (k.trans (le_abs_self y))

lemma lim_size_mat [GenericTheory] (h : size X ≤ 2) : Limited X :=
  limited_matrix_iff.mpr fun i j =>
    Limited.of_bound (r := 2) (by rw [map_ofNat]; exact (abs_entry_le_size ..).trans h)

namespace Solid

lemma low (h : Solid X) : Low 0 X.det := by
  have g := (lim_det h.inv).price
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv] at g
  simpa only [inv_inv, neg_zero] using g.inv (inv_ne_zero h.det)

lemma ample (h : Limited X) (k : 1/2 ≤ |X.det|) : Solid X :=
  ⟨h, abs_pos.mp (lt_of_lt_of_le (by norm_num) k), lim_iv h (lim_recip k)⟩

lemma det_inv (h : Solid X) : Limited X.det⁻¹ := by
  rw [← Ring.inverse_eq_inv, ← Matrix.det_nonsing_inv]
  exact lim_det h.inv

lemma mul (h : Solid X) (k : Solid Y) : Solid (X * Y) where
  val := h.val.mul k.val
  det := by rw [Matrix.det_mul]; exact mul_ne_zero h.det k.det
  inv := by rw [Matrix.mul_inv_rev]; exact k.inv.mul h.inv

lemma tr (h : Solid X) : Solid Xᵀ where
  val := lim_tr h.val
  det := by rw [Matrix.det_transpose]; exact h.det
  inv := by rw [← Matrix.transpose_nonsing_inv]; exact lim_tr h.inv

lemma conj (h : Solid X) (k : Solid Y) : Solid (Yᵀ * X * Y) :=
  (k.tr.mul h).mul k

end Solid

end Matrix

/-! ## Two-by-two blocks -/

theorem halves {v w : V} (h : top2 v = top2 w) (k : bot2 v = bot2 w) : v = w := by
  rw [← stack2_eta v, h, k, stack2_eta]

lemma same_dot {v w : V} (h : top2 v = 0) {x : V} (k : bot2 x = bot2 w) :
    v ⬝ᵥ x = v ⬝ᵥ w := by
  rw [dotProduct, dotProduct, Fin.sum_univ_four, Fin.sum_univ_four]
  rw [show v 0 = 0 from congrFun h 0, show v 1 = 0 from congrFun h 1,
    show x 2 = _ from congrFun k 0, show x 3 = _ from congrFun k 1]
  simp [bot2]

def tops : V →ₗ[K] W where
  toFun := top2
  map_add' _ _ := ext2 rfl rfl
  map_smul' _ _ := ext2 rfl rfl

def bots : V →ₗ[K] W where
  toFun := bot2
  map_add' _ _ := ext2 rfl rfl
  map_smul' _ _ := ext2 rfl rfl

def stackMap : (W × W) →ₗ[K] V where
  toFun p := stack2 p.1 p.2
  map_add' _ _ := ext4 rfl rfl rfl rfl
  map_smul' _ _ := ext4 rfl rfl rfl rfl

namespace Front

/-! Simplification of block projections -/

@[scoped simp] lemma t_zero : top2 (0 : V) = 0 := map_zero tops
@[scoped simp] lemma t_add (x y : V) : top2 (x + y) = top2 x + top2 y := map_add tops x y
@[scoped simp] lemma t_sub (x y : V) : top2 (x - y) = top2 x - top2 y := map_sub tops x y
@[scoped simp] lemma t_smul (c : K) (x : V) : top2 (c • x) = c • top2 x := map_smul tops c x

@[scoped simp] lemma t_diag (A B : N) (x : V) :
    top2 (diag2 A B *ᵥ x) = A *ᵥ top2 x := by rw [diag2_mulVec, top2_stack2]

@[scoped simp] lemma b_zero : bot2 (0 : V) = 0 := map_zero bots
@[scoped simp] lemma b_add (x y : V) : bot2 (x + y) = bot2 x + bot2 y := map_add bots x y
@[scoped simp] lemma b_sub (x y : V) : bot2 (x - y) = bot2 x - bot2 y := map_sub bots x y
@[scoped simp] lemma b_smul (c : K) (x : V) : bot2 (c • x) = c • bot2 x := map_smul bots c x

@[scoped simp] lemma b_diag (A B : N) (x : V) :
    bot2 (diag2 A B *ᵥ x) = B *ᵥ bot2 x := by rw [diag2_mulVec, bot2_stack2]
@[scoped simp] lemma t_0 : top2 (ev 0) = Pi.single 0 1 := ext2 rfl rfl
@[scoped simp] lemma t_1 : top2 (ev 1) = Pi.single 1 1 := ext2 rfl rfl
@[scoped simp] lemma t_2 : top2 (ev 2) = 0 := ext2 rfl rfl
@[scoped simp] lemma t_3 : top2 (ev 3) = 0 := ext2 rfl rfl
@[scoped simp] lemma b_0 : bot2 (ev 0) = 0 := ext2 rfl rfl
@[scoped simp] lemma b_1 : bot2 (ev 1) = 0 := ext2 rfl rfl
@[scoped simp] lemma b_2 : bot2 (ev 2) = Pi.single 0 1 := ext2 rfl rfl
@[scoped simp] lemma b_3 : bot2 (ev 3) = Pi.single 1 1 := ext2 rfl rfl

lemma ev_column (X : M) (j) : X *ᵥ ev j = X.col j :=
  Matrix.mulVec_single_one ..

@[scoped simp] lemma ev_col (X : M) (j i) : (X *ᵥ ev j) i = X i j :=
  congrFun (ev_column _ _) i

end Front
open Front

def cols (x y : W) : N := (Matrix.of (vec2 x y))ᵀ

lemma cols_zero (x y : W) : cols x y *ᵥ Pi.single 0 1 = x :=
  Matrix.mulVec_single_one ..

lemma cols_one (x y : W) : cols x y *ᵥ Pi.single 1 1 = y :=
  Matrix.mulVec_single_one ..

lemma cols_mul (x y z : W) : cols x y *ᵥ z = z 0 • x + z 1 • y := by
  ext i
  simp [cols, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]

lemma det_cols (x y : W) : (cols x y).det = detPair x y :=
  (Matrix.det_fin_two ..).trans (congrArg (_ - ·) (mul_comm _ _))

def columns (x y z t : V) : M := (Matrix.of (vec4 x y z t))ᵀ

lemma columns_eq (X : M) :
    columns (X *ᵥ ev 0) (X *ᵥ ev 1) (X *ᵥ ev 2) (X *ᵥ ev 3) = X := by
  ext i j
  simp only [ev_column]
  fin_cases j <;> rfl

lemma columns_mul (x y z t v : V) :
    columns x y z t *ᵥ v =
      v 0 • x + v 1 • y + v 2 • z + v 3 • t := by
  ext i
  simp [columns, Matrix.mulVec, dotProduct, Fin.sum_univ_four, mul_comm]

lemma det_up {x y : V} (hx : bot2 x = 0) (hy : bot2 y = 0) (z t) :
    (columns x y z t).det =
      (cols (top2 x) (top2 y)).det * (cols (bot2 z) (bot2 t)).det := by
  let e : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv
  have h : columns x y z t = Matrix.reindex e e (Matrix.fromBlocks
      (cols (top2 x) (top2 y)) (cols (top2 z) (top2 t)) (cols (bot2 x) (bot2 y))
      (cols (bot2 z) (bot2 t))) := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [h, Matrix.det_reindex_self, hx, hy, show cols 0 0 = 0 by ext i j; fin_cases j <;> rfl,
    Matrix.det_fromBlocks_zero₂₁]

lemma det_diag (A B : N) : (diag2 A B).det = A.det * B.det := by
  have g (X : N) : cols (X.col 0) (X.col 1) = X := by
    ext i j
    fin_cases j <;> rfl
  rw [← columns_eq (diag2 A B), det_up]
  · simp only [t_diag, b_diag, t_0, t_1, b_2, b_3, Matrix.mulVec_single_one, g]
  · simp
  · simp

lemma diag_one : diag2 (1 : N) 1 = 1 := by
  apply Matrix.ext_of_mulVec_single
  intro i
  simp only [diag2_mulVec, Matrix.one_mulVec, stack2_eta]

/-- Extending a fiber matrix. -/
def ex (A : N) : M := diag2 A 1

lemma ex_mul (A B : N) : ex A * ex B = ex (A * B) := by
  rw [ex, ex, diag2_mul, one_mul, ex]

lemma ex_one : ex 1 = 1 := diag_one
lemma det_ex (A) : (ex A).det = A.det := by rw [ex, det_diag, Matrix.det_one, mul_one]

namespace Front

@[scoped simp] lemma t_ex (A) (v : V) : top2 (ex A *ᵥ v) = A *ᵥ top2 v := t_diag ..
@[scoped simp] lemma b_ex (A) (v : V) : bot2 (ex A *ᵥ v) = bot2 v := by
  simp only [ex, b_diag, Matrix.one_mulVec]

@[scoped simp] lemma p_ex (A) (v : V) : (ex A *ᵥ v) 2 = v 2 := congrFun (b_ex A v) 0
@[scoped simp] lemma s_ex (A) (v : V) : (ex A *ᵥ v) 3 = v 3 := congrFun (b_ex A v) 1

end Front

lemma iv_ex {A : N} (h : A.det ≠ 0) : (ex A)⁻¹ = ex A⁻¹ :=
  Matrix.inv_eq_left_inv (by rw [ex_mul, iv_mul h, ex_one])

/-! ## Numerical estimates: meridian and almost Minkowski metric

The meridian Jacobians will have columns close to a signed circle
vector and the circle tangent. Nearly orthogonal: multiplying the unit
belt metric by these Jacobians still gives a nearly Minkowski matrix,
and its inverse is nearly Minkowski too. These numerical statements
are in sup (max-entry) norm.
-/

structure Aileron (D : N) : Prop where
  val : size D ≤ 1.01
  gram : size (Dᵀ * D - 1) ≤ 0.000001

variable [GenericTheory]

lemma size_cols {x y : W} {c} (hx : size x ≤ c) (hy : size y ≤ c) :
    size (cols x y) ≤ c := by
  apply size_matrixK_le_iff.mpr
  intro i j
  fin_cases j
  · exact size_vector_le_iff.mp hx i
  · exact size_vector_le_iff.mp hy i

lemma diag_size {A B : N} {c} (h : size A ≤ c) (k : size B ≤ c) : size (diag2 A B) ≤ c := by
  apply size_matrixK_le_iff.mpr
  intro i j
  have hz : |(0 : K)| ≤ c := by rw [abs_zero]; exact (size_nonneg _).trans h
  rw [size_matrixK_le_iff] at h k
  fin_cases i <;> fin_cases j <;> simp [diag2, stack2] <;>
    first | exact h _ _ | exact k _ _ | simpa using hz

lemma aileron {s ε : K} (he : ε = 1 ∨ ε = -1) {x y : W}
    (hx : size (x - ε • circle s) ≤ 1 / 10^7)
    (hy : size (y - tangent s) ≤ 1 / 10^7) : Aileron (cols x y) := by
  let D := cols x y
  let R := cols (ε • circle s) (tangent s)
  have g : Rᵀ * R = 1 := by
    dsimp only [R]
    ext i j
    have h := K.sin_sq_add_cos_sq s
    rcases he with rfl|rfl <;> fin_cases i <;> fin_cases j <;>
      simp [cols, circle, tangent, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith only [h]
  have v : size R ≤ 1 := by
    have t := K.abs_cos_le_one s
    have u := K.abs_sin_le_one s
    apply size_cols <;> rw [size_vector_le_iff] <;> intro i
    · rcases he with rfl|rfl <;> fin_cases i <;> simp [circle, t, u]
    · fin_cases i <;> simp [tangent, t, u]
  have r : size (D-R) ≤ 1 / 10^7 := by
    rw [show D-R = cols (x - ε • circle s) (y - tangent s) by ext i j; fin_cases j <;> rfl]
    exact size_cols hx hy
  have d : size D ≤ 1.01 := by linarith only [size_le_size_sub_add D R, v, r]
  refine ⟨d, ?_⟩
  rw [show Dᵀ * D - 1 = (D-R)ᵀ * D + Rᵀ * (D-R) by
    rw [Matrix.transpose_sub, sub_mul, mul_sub, g]; abel]
  exact (size_add_le ..).trans ((add_le_add
    (size_matMul_le_of_le ((size_transpose _).trans_le r) d)
    (size_matMul_le_of_le ((size_transpose _).trans_le v) r)).trans (by norm_num))

namespace Aileron

lemma identity : size (1 : N) ≤ 1 :=
  size_matrixK_le_iff.mpr fun i j => by rw [Matrix.one_apply]; split <;> norm_num

variable {D : N}

private lemma det_bound {A : N} (h : size (A - 1) ≤ 0.000001) : 0.9 ≤ A.det := by
  rw [size_matrixK_le_iff] at h
  have h0 := h 0 0
  have h1 := h 0 1
  have h2 := h 1 0
  have h3 := h 1 1
  simp at h0 h1 h2 h3
  rw [Matrix.det_fin_two]
  ksolve [h0, h1, h2, h3]

lemma det (h : Aileron D) : 1/2 ≤ |D.det| := by
  have g := det_bound h.gram
  rw [Matrix.det_mul, Matrix.det_transpose] at g
  ksolve [g]

lemma ext_size (h : Aileron D) : size (diag2 1 D) ≤ 1.01 :=
  diag_size (identity.trans (by norm_num)) h.val

lemma solid (h : Aileron D) : Solid (diag2 1 D) :=
  .ample (lim_size_mat (h.ext_size.trans (by norm_num))) (by
    rw [det_diag, Matrix.det_one, one_mul]
    exact h.det)

lemma column (h : Aileron D) (j) :
    0.9 * |D 0 j| + 1.1 * |D 1 j| ≤ 2 := by
  have g := size_matrixK_le_iff.mp h.gram j j
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.one_apply_eq, Fin.sum_univ_two,
    Matrix.transpose_apply] at g
  have p := sq_nonneg (|D 0 j| - |D 1 j|)
  ksolve [g, p]

lemma eta (h : Aileron D) :
    size ((diag2 1 D)ᵀ * keta 4 * diag2 1 D - keta 4) ≤ 0.000001 := by
  rw [show keta 4 = diag2 (keta 2) 1 by ext i j; fin_cases i <;> fin_cases j <;> rfl,
    diag2_transpose, Matrix.transpose_one, diag2_mul, diag2_mul, one_mul, mul_one, mul_one]
  have minus (A B : N) :
      diag2 A B - diag2 A 1 = diag2 0 (B - 1) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact sub_self _
  rw [minus]
  exact diag_size (by rw [size_zero]; norm_num) h.gram

end Aileron

/-- Approximately Minkowski matrix. -/
def Almost (G : M) : Prop := size (G - keta 4) ≤ 0.00001

lemma Aileron.almost {D} (h : Aileron D) {G} (hg : size (G - keta 4) ≤ 1 / 10^8) :
    Almost ((diag2 1 D)ᵀ * G * diag2 1 D) := by
  unfold Almost
  set T := diag2 (1 : N) D
  rw [show Tᵀ * G * T - keta 4 =
      Tᵀ * (G - keta 4) * T + (Tᵀ * keta 4 * T - keta 4) by rw [mul_sub, sub_mul]; abel]
  exact (size_add_le ..).trans ((add_le_add
    (size_matMul_le_of_le (size_matMul_le_of_le ((size_transpose T).trans_le h.ext_size) hg)
      h.ext_size) h.eta).trans (by norm_num))

namespace Almost

variable {G : M}

lemma eta : size (keta 4) ≤ 1 :=
  size_matrixK_le_iff.mpr fun i j => by
    rw [keta, Matrix.diagonal_apply]; split_ifs <;> norm_num

lemma val (h : Almost G) : size G ≤ 2 :=
  (size_le_size_sub_add G _).trans ((add_le_add h eta).trans (by norm_num))

lemma gap (h : Almost G) : size (1 - keta 4 * G) ≤ 0.00004 := by
  have e : keta 4 * keta 4 = 1 := by
    rw [keta, Matrix.diagonal_mul_diagonal]
    ext i j
    rw [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs <;> norm_num
  rw [← e, ← mul_sub]
  exact (size_matMul_le_of_le eta ((size_sub_rev ..).trans_le h)).trans (by norm_num)

private lemma gap' (h : Almost G) : Fintype.card (Fin 4) * size (1 - keta 4 * G) < 1 := by
  rw [Fintype.card_fin, Nat.cast_ofNat]
  linarith only [h.gap]

lemma det (h : Almost G) : G.det ≠ 0 :=
  (unit_of_approx_inverse h.gap').ne_zero

lemma size_inv (h : Almost G) : size G⁻¹ ≤ 2 := by
  apply (size_inv_le h.gap').trans
  rw [div_le_iff₀ (sub_pos.mpr h.gap'), Fintype.card_fin, Nat.cast_ofNat]
  linarith only [h.gap, eta]

lemma solid (h : Almost G) : Solid G :=
  ⟨lim_size_mat h.val, h.det, lim_size_mat h.size_inv⟩

lemma near_inv (h : Almost G) : size (G⁻¹ - keta 4) ≤ 0.001 := by
  have g := size_matMul_le_of_le h.gap h.size_inv
  rw [sub_mul, one_mul, mul_assoc, mul_iv h.det, mul_one] at g
  exact g.trans (by norm_num)

lemma spatial (h : Almost G) : 1/4 < G⁻¹ 3 3 := by
  have g : |G⁻¹ 3 3 - 1| ≤ 0.001 := size_matrixK_le_iff.mp h.near_inv 3 3
  ksolve [g]

end Almost

/-! ## Quotient metric blocks -/

open Ell.Orbit

namespace Almost

variable {G : M}

lemma gram_neg (h : Almost G) : (gram G).det < 0 := by
  have s := size_matrixK_le_iff.mp h
  rw [Matrix.det_fin_two]
  change G 0 0 * G 1 1 - G 0 1 * G 1 0 < 0
  have h0 := s 0 0
  have h1 := s 0 1
  have h2 := s 1 0
  have h3 := s 1 1
  simp [keta] at h0 h1 h2 h3
  ksolve [h0,h1,h2,h3]

omit [GenericTheory] in
private lemma blocks (hG : G.det ≠ 0) (i) (j) :
    (G.submatrix i fib * G⁻¹.submatrix fib j + G.submatrix i bas * G⁻¹.submatrix bas j : N) =
      (1 : M).submatrix i j := by
  rw [← mul_iv hG]
  ext k l
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.submatrix_apply,
    Fin.sum_univ_two, Fin.sum_univ_four, add_assoc]
  rfl

lemma block_inv (h : Almost G) (hs : G.IsSymm) :
    (base G)⁻¹ = G⁻¹.submatrix bas bas := by
  set B := G⁻¹.submatrix bas bas
  set A := G⁻¹.submatrix fib bas
  have e : gram G * A + mixed G * B = 0 :=
    (blocks h.det fib bas).trans (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
  have s : Ell.Orbit.slide G * B = -A := by
    rw [Ell.Orbit.slide, mul_assoc, eq_neg_of_add_eq_zero_right e, mul_neg, ← mul_assoc,
      iv_mul h.gram_neg.ne, one_mul]
  have tr : (mixed G)ᵀ = G.submatrix bas fib :=
    Matrix.ext fun _ _ => hs.apply _ _
  apply Matrix.inv_eq_right_inv
  rw [base, sub_mul, mul_assoc, s, tr, mul_neg, sub_neg_eq_add, add_comm]
  exact (blocks h.det bas bas).trans (by ext i j; fin_cases i <;> fin_cases j <;> rfl)

lemma base_pos (h : Almost G) (hs : G.IsSymm) : 0 < (base G).det := by
  rw [← inv_pos, ← Ring.inverse_eq_inv, ← Matrix.det_nonsing_inv, h.block_inv hs,
    Matrix.det_fin_two]
  change 0 < G⁻¹ 2 2 * G⁻¹ 3 3 - G⁻¹ 2 3 * G⁻¹ 3 2
  have b := size_matrixK_le_iff.mp h.near_inv
  have h0 := b 2 2
  have h1 := b 2 3
  have h2 := b 3 2
  have h3 := b 3 3
  simp [keta] at h0 h1 h2 h3
  ksolve [h0,h1,h2,h3]

lemma inv_pp (h : Almost G) : 0 < G⁻¹ 2 2 := by
  have g : |G⁻¹ 2 2 - 1| ≤ 0.001 := size_matrixK_le_iff.mp h.near_inv 2 2
  ksolve [g]

lemma base_ss (h : Almost G) (hs : G.IsSymm) :
    base G 1 1 = (base G).det * G⁻¹ 2 2 := by
  have e : G⁻¹ 2 2 = (base G)⁻¹ 0 0 := by rw [h.block_inv hs]; rfl
  rw [e, Matrix.inv_def, Ring.inverse_eq_inv, Matrix.adjugate_fin_two, Matrix.smul_apply,
    smul_eq_mul, mul_inv_cancel_left₀ (h.base_pos hs).ne']
  rfl

lemma ss (h : Almost G) (hs : G.IsSymm) : 0 < base G 1 1 := by
  rw [h.base_ss hs]
  exact mul_pos (h.base_pos hs) h.inv_pp

lemma lapse_eq [Cal.City K] (h : Almost G) (hs : G.IsSymm) {x : K} (hx : 0 < x)
    (he : x ^ 2 * G⁻¹ 2 2 = 1) : lapse G = x := by
  have t := h.base_pos hs
  have s := h.ss hs
  rw [lapse, speed, measureB, div_eq_iff (Cal.rt_pos s.ne').ne']
  apply (sq_eq_sq₀ (Cal.rt_pos t.ne').le (mul_pos hx (Cal.rt_pos s.ne')).le).mp
  rw [mul_pow, Cal.rt_sq, Cal.rt_sq, abs_of_pos t, abs_of_pos s, h.base_ss hs,
    mul_left_comm, he, mul_one]

end Almost

/-! Bottom index of inverse metric -/

namespace Front

omit [GenericTheory]

@[scoped simp] lemma pair_ev_left (G) (i) (v) : pair G (ev i) v = (G *ᵥ v) i := by
  rw [pair, ev, single_dotProduct, one_mul]

lemma row_preserved {R : M} {i} (h : ∀ v, (R *ᵥ v) i = v i) :
    Rᵀ *ᵥ ev i = ev i := by
  ext j
  rw [ev_col, Matrix.transpose_apply, ← ev_col R, h]
  simp [ev, Pi.single_apply, eq_comm]

lemma inv_preserved {R : M} {i} (hr : R.det ≠ 0) (h : ∀ v, (R *ᵥ v) i = v i) (G : M) :
    (Rᵀ * G * R)⁻¹ i i = G⁻¹ i i := by
  have ih (v) : (R⁻¹ *ᵥ v) i = v i := by
    rw [← h (R⁻¹ *ᵥ v), vec_iv hr]
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.transpose_nonsing_inv,
    ← ev_col (_ * (_ * _)),
    ← Matrix.mulVec_mulVec, ih, ← Matrix.mulVec_mulVec, row_preserved ih, ev_col]

lemma inv_ex {A : N} (h : A.det ≠ 0) (G : M) :
    ((ex A)ᵀ * G * ex A)⁻¹ 2 2 = G⁻¹ 2 2 :=
  inv_preserved (by rw [det_ex]; exact h) (p_ex A) G

end Front

lemma Aileron.spatial {D} (h : Aileron D) {G} (hg : size (G - keta 4) ≤ 1 / 10^8)
    {R : M} (hr : R.det ≠ 0) (hb : ∀ v, bot2 (R *ᵥ v) = D *ᵥ bot2 v) :
    1/4 < (Rᵀ * G * R)⁻¹ 3 3 := by
  let S := diag2 (1 : N) D
  have hs (v) : ((S⁻¹ * R) *ᵥ v) 3 = v 3 := by
    have e : bot2 ((S⁻¹ * R) *ᵥ v) = bot2 v := by
      have : D.det ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by norm_num) h.det)
      apply inj this
      rw [← b_diag 1, Matrix.mulVec_mulVec, ← mul_assoc,
        mul_iv h.solid.det, one_mul, hb]
    exact congrFun e 1
  have hn : (S⁻¹ * R).det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero (iv h.solid.det) hr
  have e := inv_preserved hn hs (Sᵀ * G * S)
  rw [twice, ← mul_assoc S, mul_iv h.solid.det, one_mul] at e
  rw [e]
  exact (h.almost hg).spatial

/-! ## Almost meridional null vectors -/

namespace Almost

variable {G : M} {v : V}

lemma cone (h : Almost G)
    (null : pair G v v = 0) (axial : |(G *ᵥ v) 1| ≤ 1)
    (p : v 2 = 0) (s : v 3 = 1) : size v ≤ 5 := by
  have model (i) : (keta 4 *ᵥ v) i =
      (if i.val = 0 then -1 else 1) * v i := by
    rw [keta, Matrix.mulVec_diagonal]
  have err := size_mulVec_le_of_le h (le_refl (size v))
  rw [Fintype.card_fin, Nat.cast_ofNat] at err
  have z := size_vector_le_iff.mp err 1
  rw [Matrix.sub_mulVec, Pi.sub_apply, model] at z
  simp only [Fin.val_one, one_ne_zero, ↓reduceIte, one_mul] at z
  have cone := abs_dotProduct_le_of_le (le_refl (size v)) err
  rw [Matrix.sub_mulVec, dotProduct_sub, show v ⬝ᵥ _ = 0 from null, zero_sub, abs_neg,
    dotProduct, Fin.sum_univ_four] at cone
  simp [model, p, s] at cone
  by_contra! hv
  have u : |v 1| ≤ size v / 4 := by ksolve [z, axial, hv]
  have t : |v 0| ≤ 0.9 * size v := by ksolve [cone, hv, u]
  have final : size v ≤ 0.9 * size v := size_vector_le_iff.mpr fun i => by
    fin_cases i
    · exact t
    · exact u.trans (by ksolve [hv])
    · change |v 2| ≤ _; rw [p]; ksolve [hv]
    · change |v 3| ≤ _; rw [s]; ksolve [hv]
  ksolve [hv, final]

end Almost

section Connection

variable [ArcTheory]

lemma Almost.connection_error {g : MetricK} {x : V} (h : Almost (g x)) (hg : HolAt g x)
    {a : K} (ha : 0 < a)
    (gentle : ∀ i, ∃ f : K, size (difZ g x (ev i) - f • g x) ≤ a / 10^12)
    {v : V} (hv : size v ≤ 21) (hn : pair (g x) v v = 0) :
    ∃ f : K, size (connection g x v - f • v) ≤ a / 10^6 := by
  choose f hf using gentle
  let c := ∑ i, v i * f i
  refine ⟨c, ?_⟩
  let e := a / 10^12
  have k : size (difZ g x v - c • g x) ≤ 84 * e := by
    have k' : difZ g x v = ∑ i, v i • difZ g x (ev i) := by
      simp_rw [← hg.difZ_dir_smul, ← hg.difZ_dir_sum, ev, ← Pi.single_smul, smul_eq_mul]
      simp only [mul_one, Finset.univ_sum_single]
    rw [k', show c • g x = _ from Finset.sum_smul, ← Finset.sum_sub_distrib]
    refine (size_sum_le_of_le (r := 21*e) (fun i _ => ?_)).trans (by
      rw [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat]; ksolve [])
    rw [mul_smul, ← smul_sub, size_smul]
    exact mul_le_mul ((abs_apply_le_size ..).trans hv) (hf i) (size_nonneg _) (by norm_num)
  let F : V := fun i => pair (difZ g x (ev i)) v v / 2
  have kf : size F ≤ 4000 * e := size_vector_le_iff.mpr fun i => by
    have r := abs_dotProduct_le_of_le hv (size_mulVec_le_of_le (hf i) hv)
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, ← pair,
      ← pair, hn, smul_zero, sub_zero, Fintype.card_fin, Nat.cast_ofNat] at r
    unfold F e
    ksolve [r,ha]
  have r : connection g x v - c • v =
      (g x)⁻¹ *ᵥ ((difZ g x v - c • g x) *ᵥ v - F) := by
    change (g x)⁻¹ *ᵥ (_ - F) - c • v = _
    symm
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, sub_right_comm _ _ F, Matrix.mulVec_sub,
      Matrix.mulVec_smul, iv_vec h.det]
  rw [r]
  refine (size_mulVec_le_of_le h.size_inv ((size_sub_le ..).trans
    (add_le_add (size_mulVec_le_of_le k hv) kf))).trans ?_
  rw [Fintype.card_fin, Nat.cast_ofNat]
  unfold e
  ksolve [ha]

end Connection

/-- Bending test in unscaled meridian coordinates. `k` is a connection
term on the null velocity; its meridian components after applying the
Jacobian are, up to errors and a projective term, just the meridian
acceleration `z` from the second differential of the coordinate map. -/
lemma Aileron.bend {x y} (h : Aileron (cols x y)) {z} {a : K} (ha : 0 < a)
    (test : |detPair z y - a * detPair x y| ≤ a / 10^6)
    {k : V} {e : V} (map : cols x y *ᵥ bot2 k = bot2 e + z) {f : K}
    (err : size (bot2 e - f • y) ≤ a / 10^6) :
    |k 2 / a - 1| ≤ 1 / 10000 := by
  let d := bot2 e - f • y
  have u : |detPair d y| ≤ 3 * (a / 10^6) := by
    have c (i) : |y i| ≤ 1.01 := size_matrixK_le_iff.mp h.val i 1
    have r (i) : |d i| ≤ a / 10^6 := size_vector_le_iff.mp err i
    unfold detPair
    ksolve [c 0, c 1, r 0, r 1, ha]
  have w : detPair d y = k 2 * detPair x y - detPair z y := by
    rw [cols_mul] at map
    unfold d
    rw [eq_sub_of_add_eq map.symm]
    simp [detPair, bot2]
    ring
  have v := h.det
  rw [det_cols] at v
  have s : |k 2 - a| * |detPair x y| ≤ 4 * (a / 10^6) := by
    rw [← abs_mul]
    ksolve [ha, u, w, test]
  have b : |k 2 - a| * (1/2) ≤ _ :=
    (mul_le_mul_of_nonneg_left v (abs_nonneg _)).trans s
  rw [div_sub_one ha.ne', abs_div, abs_of_pos ha, div_le_iff₀ ha]
  linarith only [ha, b]

end

/-!
# Pullback toolbox for wing charts

* Polarized connection `Γ` in the Jacobian conventions, with a Koszul
  identity.
* Packets `Mesh` (local metric) and `Route` (coordinate change pulling
  one local metric to another). Change formulas include geodesic
  acceleration (Eulerian velocity field).
* Hamiltonian flow calculation.
* Gaussian gauge.
* Vacuum on the moving axis (`Axis.Crown.vacuum`).
* Jets of metric and velocity there (`Axis.Helm.axis`, `.along`).

All over a single zoom.
-/

open ZoomCalc Filter Set
open scoped Topology

open ZoomCalc.Cart ZoomCalc.BigZ Jacobian
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise Swift

open Front

variable [Zoom]

section

def Γ (g : MetricK) (x u v : V) : V :=
  fun i => ∑ j, ∑ k, EE.Spot.christ g x i j k * u j * v k

structure Mesh (g : MetricK) (x : V) : Prop where
  hol : HolAt g x
  symmetric : ∀ᶠ y in nhdsZ x, (g y).IsSymm
  det : (g x).det ≠ 0

variable {g G : MetricK} {x : V}

namespace Front

lemma pair_left_add (A) (u v w) : pair A (u+v) w = pair A u w + pair A v w :=
  add_dotProduct ..

lemma pair_left_smul (A) (c : K) (u v) :
    pair A (c • u) v = c * pair A u v :=
  smul_dotProduct ..

lemma pair_right_smul (A) (c : K) (u v) :
    pair A u (c • v) = c * pair A u v := by
  rw [pair, Matrix.mulVec_smul, dotProduct_smul]
  rfl

@[scoped simp] lemma pair_zero_left (A) (v) : pair A 0 v = 0 :=
  zero_dotProduct ..

@[scoped simp] lemma pair_zero_right (A) (u) : pair A u 0 = 0 := by simp [pair]

@[scoped simp] lemma pair_zero (u v) : pair 0 u v = 0 := by simp [pair]

lemma Γ_add (g : MetricK) (x u v w) :
    Γ g x (u+v) w = Γ g x u w + Γ g x v w := by
  ext
  simp only [Γ, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

lemma Γ_right_add (g : MetricK) (x u v w) :
    Γ g x u (v+w) = Γ g x u v + Γ g x u w := by
  ext
  simp only [Γ, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma Γ_smul (g : MetricK) (x) (c : K) (u v) :
    Γ g x (c • u) v = c • Γ g x u v := by
  ext
  simp only [Γ, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc, mul_left_comm _ c]

lemma Γ_right_smul (g : MetricK) (x) (c : K) (u v) :
    Γ g x u (c • v) = c • Γ g x u v := by
  ext
  simp only [Γ, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc, mul_left_comm _ c]

lemma Γ_low (g : MetricK) (x i j) :
    Γ g x (ev i) (ev j) =
      (g x)⁻¹ *ᵥ (fun k => EE.christLow (EE.Spot.dm g x) k i j) := by
  ext k
  simp [Γ, ev, Pi.single_apply]
  exact EE.christ_eq ..

lemma half : (EE.half : K) = 1/2 := by
  norm_num [EE.half]

@[elab_as_elim] lemma by_basis {P : V → Prop} (basis : ∀ i, P (ev i))
    (add : ∀ u v, P u → P v → P (u+v))
    (smul : ∀ (c : K) u, P u → P (c • u)) (v : V) : P v := by
  rw [← Finset.univ_sum_single v]
  refine Finset.sum_induction _ _ add ?_ ?_
  · simpa only [zero_smul] using smul 0 _ (basis 0)
  · intro i _
    simpa only [ev, ← Pi.single_smul, smul_eq_mul, mul_one] using smul (v i) _ (basis i)

omit [Zoom] in
lemma centerZ {A : Type} [AddCommGroup A] [Prices A] [PriceGroup A] {x : A}
    {P : A → Prop} (h : ∀ᶠ y in nhdsZ x, P y) : P x :=
  mem_of_mem_nhdsZ (S := {y | P y}) h

end Front

namespace Mesh

lemma spot (h : Mesh g x) : EE.Spot.IsMetricAt g x :=
  ⟨Cal.niceM_zoom.mpr h.hol, h.symmetric, h.det⟩

lemma sym (h : Mesh g x) : (g x).IsSymm :=
  (centerZ h.symmetric : _)

lemma congr (h : Mesh g x) (e : g =ᶠ[nhdsZ x] G) : Mesh G x where
  hol := h.hol.congr e
  symmetric := (h.symmetric.and e).mono fun _ ⟨hs,he⟩ => he ▸ hs
  det := (centerZ e) ▸ h.det

variable [ArcTheory]

lemma entry (h : Mesh g x) (v i j) :
    difZ (fun y => g y i j) x v = difZ g x v i j :=
  ((h.hol.apply i).difZ_apply j v).trans (congrFun (h.hol.difZ_apply i v) j)

lemma diff_sym (h : Mesh g x) (v) : (difZ g x v).IsSymm := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.transpose_apply, ← h.entry, ← h.entry]
  exact difZ_congr (h.symmetric.mono fun _ hy => hy.apply i j) v

lemma dm (h : Mesh g x) (i) : EE.Spot.dm g x i = difZ g x (ev i) :=
  Matrix.ext fun _ _ => h.entry ..

lemma koszul (h : Mesh g x) (w u v) :
    2 * pair (g x) w (Γ g x u v) =
      pair (difZ g x u) v w + pair (difZ g x v) u w - pair (difZ g x w) u v := by
  induction u using by_basis
  case add => rw [Γ_add, pair_right_add, h.hol.difZ_dir_add, pair_add, pair_left_add, pair_left_add,
      mul_add]; rename_i _ _ a b; rw [a,b]; abel
  case smul c _ a =>
    rw [Γ_smul, pair_right_smul, h.hol.difZ_dir_smul, pair_scale, pair_left_smul,
      pair_left_smul, mul_left_comm, a]; ring
  rename_i i
  induction v using by_basis
  case add _ _ a b =>
    rw [Γ_right_add, pair_right_add, pair_left_add, h.hol.difZ_dir_add, pair_add,
      pair_right_add, mul_add, a,b]; abel
  case smul c _ a =>
    rw [Γ_right_smul, pair_right_smul, pair_left_smul, h.hol.difZ_dir_smul, pair_scale,
      pair_right_smul, mul_left_comm, a]; ring
  rename_i j
  induction w using by_basis
  case add _ _ a b =>
    rw [pair_left_add, pair_right_add, pair_right_add, h.hol.difZ_dir_add,
      pair_add, mul_add, a,b]; abel
  case smul c _ a =>
    rw [pair_left_smul, pair_right_smul, pair_right_smul, h.hol.difZ_dir_smul,
      pair_scale, mul_left_comm, a]; ring
  case basis k =>
    rw [pair_ev_left, Γ_low, vec_iv h.det, EE.christLow, half]
    simp only [pair_ev_left, ev_col, h.dm]
    ring

lemma diagonal (h : Mesh g x) (v) : Γ g x v v = connection g x v := by
  apply eq_of_pair_left h.det
  intro w
  rw [pair_connection h.hol h.det, pair_swap (h.diff_sym _) w]
  linear_combination h.koszul w v v / 2

lemma swap (h : Mesh g x) (u v) : Γ g x u v = Γ g x v u := by
  apply eq_of_pair_left h.det
  intro w
  linear_combination (h.koszul w u v - h.koszul w v u - pair_swap (h.diff_sym w) u v) / 2

lemma polar (h : Mesh g x) (u v) :
    connection g x (u + v) =
      connection g x u + connection g x v + (2 : K) • Γ g x u v := by
  simp only [← h.diagonal, Γ_add, Γ_right_add, h.swap v u, two_smul K]
  abel

end Mesh

lemma connection_congr (e : g =ᶠ[nhdsZ x] G) (v) : connection g x v = connection G x v := by
  simp only [connection, centerZ e, difZ_congr e]

lemma Mesh.Γ_lim [ArcTheory] (h : Mesh g x) (inv : Limited (g x)⁻¹)
    (first : ∀ v, Limited v → Limited (difZ g x v)) {u v} (hu : Limited u) (hv : Limited v) :
    Limited (Γ g x u v) := by
  have halfLim : Limited (1/2 : K) := by
    simpa only [map_div₀, map_one, map_ofNat] using Limited.real (1/2)
  have d (i j k) : Limited (EE.Spot.dm g x i j k) := by
    rw [h.dm]
    exact lim_e (first _ (lim_ev _)) _ _
  refine limited_pi_iff.mpr fun i => lim_sum fun j => lim_sum fun k =>
    Limited.mul (Limited.mul ?_ (lim_i hu j)) (lim_i hv k)
  rw [EE.Spot.christ, EE.christ_eq]
  refine lim_sum fun l => (lim_e inv _ _).mul ?_
  rw [EE.christLow, half]
  exact halfLim.mul (((d ..).add (d ..)).sub (d ..))

/-! ## Change of chart -/

/-- The destination metric `g` pulls back along `F` to give `G`. -/
structure Route (G g : MetricK) (F : V → V) (x : V) : Prop where
  target : Mesh g (F x)
  hol : HolAt F x
  jacDet : (jac F x).det ≠ 0
  eqn : G =ᶠ[nhdsZ x] pull g F

namespace Route

variable {F : V → V}

lemma eq (r : Route G g F x) :
    G x = (jac F x)ᵀ * g (F x) * jac F x := (centerZ r.eqn : _)

lemma pairing (r : Route G g F x) (u v) :
    pair (G x) u v = pair (g (F x)) (jac F x *ᵥ u) (jac F x *ᵥ v) := by
  rw [r.eq, pair_conj]

variable [ArcTheory]

lemma source (r : Route G g F x) : Mesh G x := by
  refine Mesh.congr ?_ r.eqn.symm
  refine ⟨pull_holAt r.target.hol r.hol, ?_, ?_⟩
  · exact (r.hol.contAtZ.tendsto.eventually r.target.symmetric).mono fun _ h => symm_conj h _
  · rw [pull, det_conj]
    exact mul_ne_zero r.target.det (pow_ne_zero _ r.jacDet)

lemma connect (r : Route G g F x) (v) :
    jac F x *ᵥ connection G x v =
      connection g (F x) (jac F x *ᵥ v) + difZ (jac F) x v *ᵥ v := by
  rw [jac_mulVec r.hol, connection_congr r.eqn,
    connection_pull r.target.hol r.hol r.target.sym r.target.det r.jacDet,
    jac_mulVec r.hol, difZ_jac r.hol]

lemma mixed (r : Route G g F x) (u v) :
    jac F x *ᵥ Γ G x u v =
      Γ g (F x) (jac F x *ᵥ u) (jac F x *ᵥ v) + difZ (jac F) x u *ᵥ v := by
  have swap : difZ (jac F) x v *ᵥ u = difZ (jac F) x u *ᵥ v := by
    rw [difZ_jac r.hol, difZ_jac r.hol, r.hol.difZ_comm]
  have e := r.connect (u+v)
  rw [r.source.polar, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul,
    Matrix.mulVec_add, r.target.polar, (jac_holAt r.hol).difZ_dir_add,
    Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_add, swap,
    r.connect u, r.connect v] at e
  apply smul_right_injective _ (two_ne_zero (α := K))
  linear_combination (norm := module) e

end Route

namespace Front

section

variable {X : Type} [Add X] [SMul K X] {y w : X}

lemma correct {A : Type} [Sub A] [SMul K A] [Prices A] {F : X → A} {a b}
    (h : HasDifZ F y w a) (e : a = b) : HasDifZ F y w b := e ▸ h

lemma diff_vec {F : X → M} {F'} {v : X → V} {v'}
    (h : HasDifZ F y w F') (hv : HasDifZ v y w v') :
    HasDifZ (fun y => F y *ᵥ v y) y w (F' *ᵥ v y + F y *ᵥ v') :=
  h.bilinear hv (Matrix.mulVecBilin K K)

lemma diff_dot {u v : X → V} {u' v'}
    (h : HasDifZ u y w u') (hv : HasDifZ v y w v') :
    HasDifZ (fun y => u y ⬝ᵥ v y) y w (u' ⬝ᵥ v y + u y ⬝ᵥ v') :=
  h.bilinear hv (dotProductBilin K K)

lemma diff_pair {F : X → M} {u v : X → V} {u' v' F'}
    (h : HasDifZ F y w F') (hu : HasDifZ u y w u') (hv : HasDifZ v y w v') :
    HasDifZ (fun y => pair (F y) (u y) (v y)) y w
      (pair (F y) u' (v y) + (pair F' (u y) (v y) + pair (F y) (u y) v')) := by
  unfold pair
  rw [← dotProduct_add]
  exact diff_dot hu (diff_vec h hv)

end

end Front

namespace Route

variable [ArcTheory] {F v : V → V}

/-- Push a velocity `v` to vector-valued `w`, still a function in
the source chart; test the geodesic equation there. -/
lemma geodesic (r : Route G g F x) (hv : HolAt v x)
    {w : V → V} (e : (fun y => jac F y *ᵥ v y) =ᶠ[nhdsZ x] w)
    (hw : difZ w x (v x) + connection g (F x) (w x) = 0) :
    difZ v x (v x) + connection G x (v x) = 0 := by
  apply inj r.jacDet
  rw [Matrix.mulVec_zero, Matrix.mulVec_add, r.connect]
  rw [← centerZ e, ← difZ_congr e,
    (diff_vec ((jac_holAt r.hol).hasDifZ _) (hv.hasDifZ _)).difZ] at hw
  linear_combination (norm := abel) hw

lemma geodesic_field (r : Route G g F x) (hv : HolAt v x)
    {w : V → V} (e : (fun y => jac F y *ᵥ v y) =ᶠ[nhdsZ x] fun y => w (F y))
    (hol : HolAt w (F x))
    (hw : difZ w (F x) (w (F x)) + connection g (F x) (w (F x)) = 0) :
    difZ v x (v x) + connection G x (v x) = 0 := by
  apply r.geodesic hv e
  rw [hol.difZ_comp r.hol, ← jac_mulVec r.hol, show jac F x *ᵥ v x = w (F x) from (centerZ e : _)]
  exact hw

end Route

section Ricci

open EE.Spot (ricci)

variable [ArcTheory] [Cal.ZoomTheory]

lemma Route.ricci_pull [EE.Theory] {F} (r : Route G g F x) :
    ricci G x = pull (ricci g) F x := by
  have h : EE.Spot.IsChartAt F x :=
    ⟨Cal.niceV_zoom.mpr r.hol, r.jacDet⟩
  have e : ricci G x = ricci (pull g F) x := by
    have m := r.source.spot.nice
    rw [EE.Spot.ricci, EE.Spot.ricci, EE.Spot.dm_congr m r.eqn, EE.Spot.ddm_congr m r.eqn,
      centerZ r.eqn]
  exact e.trans (h.ricci_pull r.target.spot)

lemma Route.ricci_eq [EE.Theory] {F} (r : Route G g F x) {lam : K}
    (h : ricci g (F x) = lam • g (F x)) :
    ricci G x = lam • G x := by
  rw [r.ricci_pull, pull, h, Matrix.mul_smul, Matrix.smul_mul, r.eq]

omit [ArcTheory] [Cal.ZoomTheory] in
lemma Mesh.scale (h : Mesh g x) {a : K} (ha : a ≠ 0) : Mesh (fun y => a • g y) x where
  hol := (HolAt.const _).smul h.hol
  symmetric := h.symmetric.mono fun _ s => s.smul _
  det := by rw [Matrix.det_smul]; exact mul_ne_zero (pow_ne_zero _ ha) h.det

end Ricci

/-! ## Geodesic velocities -/

/-- Along a geodesic velocity field, the squared speed has derivative zero. -/
lemma Mesh.speed [ArcTheory] (h : Mesh g x) {v : V → V} (hv : HolAt v x)
    (geo : difZ v x (v x) + connection g x (v x) = 0) :
    HasDifZ (fun y => pair (g y) (v y) (v y)) x (v x) 0 := by
  apply correct (diff_pair (h.hol.hasDifZ (v x)) (hv.hasDifZ _) (hv.hasDifZ _))
  -- expand against geodesic equation
  have e := congrArg (pair (g x) (v x)) geo
  rw [pair_right_add, pair_connection h.hol h.det, pair_zero_right] at e
  rw [pair_swap h.sym (difZ v x (v x))]
  linear_combination 2 * e

/-- To prove a geodesic equation on a chart, verify Hamilton's momentum
equation in the ambient space, differentiating momentum in the given
direction of motion. -/
lemma Route.hamilton [ArcTheory] {F} (r : Route G g F x)
    {v w : V → V} (hv : HolAt v x) (hw : HolAt w x)
    (e : (fun y => jac F y *ᵥ v y) =ᶠ[nhdsZ x] w)
    (mom : difZ (fun y => g (F y) *ᵥ w y) x (v x) =
      fun i => pair (difZ g (F x) (ev i)) (w x) (w x) / 2) :
    difZ v x (v x) + connection G x (v x) = 0 := by
  apply r.geodesic hv e
  rw [(diff_vec ((r.target.hol.comp r.hol).hasDifZ _) (hw.hasDifZ _)).difZ,
    r.target.hol.difZ_comp r.hol, ← jac_mulVec r.hol] at mom
  rw [show jac F x *ᵥ v x = w x from (centerZ e : _)] at mom
  unfold ev at mom
  apply inj r.target.det
  rw [Matrix.mulVec_add, connection, vec_iv r.target.det, Matrix.mulVec_zero, ← mom]
  abel

/-! ## Coordinate paths and strips -/

namespace Front

lemma tiny {p} {x y : K} (h : High p x) (lo : Low p y) (hy : 0 < y) :
    |x| < y := by
  by_contra! r
  exact lo.of_abs_le ((abs_of_pos hy).trans_le r) h

lemma persist_abs {x r : K} (h : |x| < r) : ∀ᶠ y in nhdsZ x, |y| < r := by
  obtain ⟨p, hp⟩ := exists_low (sub_pos.mpr h).ne'
  refine (eventually_high_nhdsZ p).mono fun y hy => ?_
  have g := tiny hy hp (sub_pos.mpr h)
  linarith only [g, abs_sub_abs_le_abs_sub y x]

def rail (x : V) (i : Fin 4) (t : K) := x + (t-x i) • ev i

@[scoped simp] lemma rail_self (x : V) (i) : rail x i (x i) = x := by simp [rail]
@[scoped simp] lemma rail_idx (x : V) (i) (t) : rail x i t i = t := by simp [rail, ev]
@[scoped simp] lemma rail_other (x : V) (i) (t) (j) (ne : j ≠ i) : rail x i t j = x j := by
  simp [rail, ev, ne]

lemma rail_diff (x i t) : HasDifZ (rail x i) t 1 (ev i) :=
  correct ((HasDifZ.const x).add ((HasDifZ.id.sub (.const (x i))).smul (.const (ev i))))
    (by simp)

lemma rail_lifts (x i U) : LiftsOn (rail x i) U :=
  (LiftsOn.const x).add ((LiftsOn.id.sub (.const (x i))).smul (.const (ev i)))

section

variable [ArcTheory] {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A]
    [Cart A] {f : V → A}

lemma diff_rail (h : HolAt f x) (i) :
    difZ f x (ev i) = difZ (fun t => f (rail x i t)) (x i) 1 := by
  have h' : HolAt f (rail x i (x i)) := by rw [rail_self]; exact h
  rw [((rail_diff x i (x i)).comp h').difZ, rail_self]

lemma diff_rail_zero (h : HolAt f x) {i} (k : ∀ t, f (rail x i t) = f x) :
    difZ f x (ev i) = 0 := by
  rw [diff_rail h, funext k, (HasDifZ.const _).difZ]

lemma axis_rail (h : HolAt f x) {w : K → A} (k : ∀ y : V, y 2 = 0 → f y = w (y 3))
    (hx : x 2 = 0) : difZ f x (ev 3) = difZ w (x 3) 1 := by
  have e : (fun t => f (rail x 3 t)) = w := by
    funext t
    rw [k _ (by simpa), rail_idx]
  rw [diff_rail h, e]

lemma axis_zero (h : HolAt f x) (k : ∀ y : V, y 2 = 0 → f y = f x)
    (hx : x 2 = 0) {i} (hi : i ≠ 2) : difZ f x (ev i) = 0 :=
  diff_rail_zero h fun _ => k _ (by simpa [Ne.symm hi])

end

def spanN (r : K) : Set V := {y | |y 2| < r}

section

variable [ArcTheory] {r : K}

lemma spanN_open (h : x ∈ spanN r) : ∀ᶠ y in nhdsZ x, y ∈ spanN r :=
  (((HolAt.id (x := x)).apply 2).contAtZ.tendsto.eventually (persist_abs h) : _)

lemma spanN_const [IntegrationTheory] {f : V → K} (l : LiftsOn f (spanN r))
    (h : ∀ y ∈ spanN r, HolAt f y)
    (k : ∀ y ∈ spanN r, difZ f y (ev 2) = 0)
    (hx : x ∈ spanN r) : f x = f (rail x 2 0) := by
  have hm : MapsTo (rail x 2) (Set.uIcc 0 (x 2)) (spanN r) := by
    intro t ht
    change |rail x 2 t 2| < r
    rw [rail_idx]
    change |x 2| < r at hx
    rcases mem_uIcc.mp ht with h1|h1 <;> ksolve [h1,hx]
  have e := eq_of_hasDifZ_zero (l.comp (rail_lifts ..) hm) (fun t ht =>
    correct ((rail_diff x 2 t).comp (h _ (hm (uIoo_subset_uIcc_self ht))))
      (k _ (hm (uIoo_subset_uIcc_self ht))))
  simpa only [rail_self] using e

end
end Front

/-! ## Gaussian gauge -/

structure NormalAt (g : MetricK) (x : V) : Prop extends Mesh g x where
  gauge : ∀ᶠ y in nhdsZ x, g y 2 = ev 2

/-- Normal geodesics and initial orthogonality imply Gaussian gauge. -/
lemma normal_gauge [ArcTheory] [IntegrationTheory] {r : K}
    (l : LiftsOn g (spanN r))
    (m : ∀ y ∈ spanN r, Mesh g y)
    (geo : ∀ y ∈ spanN r, connection g y (ev 2) = 0)
    (foot : ∀ y : V, y 2 = 0 → g y 2 = ev 2) :
    ∀ y ∈ spanN r, NormalAt g y := by
  have eqn (y) (hy : y ∈ spanN r) (i) :
      2 * difZ (fun y => g y 2 i) y (ev 2) = difZ (fun y => g y 2 2) y (ev i) := by
    have h := m y hy
    rw [h.entry, h.entry]
    have k := h.koszul (ev i) (ev 2) (ev 2)
    rw [h.diagonal, geo _ hy, pair_zero_right] at k
    simp only [pair_ev_left, ev_col] at k
    linear_combination -k
  have fill (i) (z : ∀ y ∈ spanN r, difZ (fun y => g y 2 i) y (ev 2) = 0)
      (y) (hy : y ∈ spanN r) : g y 2 i = ev 2 i :=
    (spanN_const ((l.apply 2).apply i)
      (fun _ h => ((m _ h).hol.apply 2).apply i) z hy).trans
      (congrFun (foot _ (rail_idx ..)) i)
  have nn := fill 2 (fun _ h => by linear_combination eqn _ h 2)
  intro x hx
  refine ⟨m x hx, (spanN_open hx).mono fun y hy => funext fun i => fill i ?_ y hy⟩
  intro z hz
  have e := eqn z hz i
  have c : (fun y => g y 2 2) =ᶠ[nhdsZ z] fun _ => ev 2 2 :=
    (spanN_open hz).mono nn
  rw [difZ_congr c, (HasDifZ.const _).difZ] at e
  exact (mul_eq_zero.mp e).resolve_left two_ne_zero

namespace NormalAt

lemma row (h : NormalAt g x) : g x 2 = ev 2 := (centerZ h.gauge : _)

lemma evaluate (h : NormalAt g x) (v) : pair (g x) (ev 2) v = v 2 := by
  rw [pair_ev_left]
  change g x 2 ⬝ᵥ v = _
  rw [h.row, ev, single_dotProduct, one_mul]

variable [ArcTheory]

lemma entry_zero (h : NormalAt g x) (u i) : difZ g x u 2 i = 0 := by
  rw [← h.entry]
  have c : (fun y => g y 2 i) =ᶠ[nhdsZ x] fun _ => ev 2 i :=
    h.gauge.mono fun _ e => congrFun e i
  rw [difZ_congr c, (HasDifZ.const _).difZ]

lemma dt_zero (h : NormalAt g x) (u v) : pair (difZ g x u) (ev 2) v = 0 := by
  rw [pair_ev_left]
  change difZ g x u 2 ⬝ᵥ v = _
  rw [show difZ g x u 2 = 0 from funext (h.entry_zero u), zero_dotProduct]

lemma bend (h : NormalAt g x) (u v) :
    -2 * Γ g x u v 2 = pair (difZ g x (ev 2)) u v := by
  have k := h.koszul (ev 2) u v
  rw [h.evaluate, pair_swap (h.diff_sym u), h.dt_zero,
    pair_swap (h.diff_sym v), h.dt_zero] at k
  linear_combination -k

lemma normal_flow (h : NormalAt g x) {v : V → V}
    (geo : difZ v x (v x) + connection g x (v x) = 0) :
    2 * difZ v x (v x) 2 = pair (difZ g x (ev 2)) (v x) (v x) := by
  rw [← h.bend, h.diagonal, eq_neg_of_add_eq_zero_left geo, Pi.neg_apply]
  ring

end NormalAt

/-! ## Vacuum reduced on the axis

Use `EE` for the lowered curvature; in Ricci-ss only two
sectional curvature entries contribute.
-/

namespace Axis

section Algebra

variable {m : M} {d : Fin 4 → M} {D : Fin 4 → Fin 4 → M} {a r b : K}

structure Seat (m : M) (d : Fin 4 → M) (D : Fin 4 → Fin 4 → M) (a r b : K) : Prop where
  jet : EE.IsMetricJet m d D
  ne : a ≠ 0
  yy : m 0 0 = a ^ 2
  n : m 2 = ev 2
  s : m 3 = ev 1
  dn (i j) : d i 2 j = 0
  ddn (k i j) : D k i 2 j = 0
  dy (i j) : d 0 i j = 0
  ddy (k i j) : D k 0 i j = 0
  ds (i) : d 3 3 i = 0
  ss (i) : d i 3 3 = 0
  slope : d 3 0 0 = 2 * a * r
  cross : d 2 0 3 = b

namespace Seat

variable (h : Seat m d D a r b)
include h

lemma product_row (i j k) (e : m i = ev j) : m⁻¹ j k = (1 : M) i k := by
  have p := Matrix.ext_iff.mpr (mul_iv h.jet.isUnit_det.ne_zero) i k
  change m i ⬝ᵥ _ = _ at p
  rw [e, ev, single_dotProduct, one_mul] at p
  exact p

lemma inv_n (i) : m⁻¹ 2 i = (1 : M) 2 i := h.product_row _ _ _ h.n
lemma inv_u (i) : m⁻¹ 1 i = (1 : M) 3 i := h.product_row _ _ _ h.s

lemma inv_y : m⁻¹ 0 0 = 1 / a^2 := by
  rw [eq_div_iff (pow_ne_zero 2 h.ne), mul_comm]
  have p := Matrix.ext_iff.mpr (mul_iv h.jet.isUnit_det.ne_zero) 0 0
  rw [Matrix.mul_apply, Fin.sum_univ_four, h.inv_n, h.inv_u, h.yy,
    h.jet.isSymm.apply 3 0, h.s] at p
  simpa [ev] using p

lemma trace (F : Fin 4 → Fin 4 → K) (l : ∀ i, F 3 i = 0) (r' : ∀ i, F i 3 = 0) :
    ∑ i, ∑ j, m⁻¹ i j * F i j = (1 / a^2) * F 0 0 + F 2 2 := by
  have s := h.jet.isSymm.inv
  simp [Fin.sum_univ_four, l, r', h.inv_n, h.inv_u, s.apply 1 0, s.apply 2 0, h.inv_y]

lemma christ_ss (k) : EE.christ m⁻¹ d k 3 3 = 0 := by
  simp [EE.christ_eq, EE.christLow, h.ds, h.ss]

lemma riemann (i) :
    EE.riemannLow m⁻¹ d D i 3 i 3 =
      (D i 3 i 3 - D i i 3 3 - D 3 3 i i + D 3 i 3 i) / 2 +
      ((1 / a^2) * EE.christLow d 0 i 3 ^ 2 + EE.christLow d 2 i 3 ^ 2) := by
  have sym (j) := EE.christLow_symm h.jet.d_symm j 3 i
  simp only [EE.riemannLow, half, sym, h.christ_ss, mul_zero, sub_zero]
  rw [one_div_mul_eq_div]
  congr 1
  simp only [EE.christ_eq, Finset.mul_sum]
  have z : EE.christLow d 3 i 3 = 0 := by
    rw [EE.christLow, h.ss]; ring
  have t := h.trace (fun j k => EE.christLow d j i 3 * EE.christLow d k i 3)
    (by simp [z]) (by simp [z])
  simpa only [mul_left_comm (EE.christLow ..) (m⁻¹ _ _), sq] using t

lemma ry :
    EE.riemannLow m⁻¹ d D 0 3 0 3 = -D 3 3 0 0 / 2 + r^2 + b^2/4 := by
  rw [h.riemann, h.jet.comm 0 3, h.ddy, h.ddy, h.ddy, EE.christLow, EE.christLow,
    h.dy, h.dy, h.slope, h.dy, h.cross, (h.jet.d_symm 3).apply 2 0, h.dn, half]
  field_simp [h.ne]
  ring

lemma rn :
    EE.riemannLow m⁻¹ d D 2 3 2 3 = -D 2 2 3 3 / 2 + b^2/(4*a^2) := by
  rw [h.riemann, h.ddn, h.ddn, (h.jet.dd_symm 3 2).apply 2 3, h.ddn,
    EE.christLow, EE.christLow, h.dn, h.dy, (h.jet.d_symm 2).apply 0 3, h.cross,
    (h.jet.d_symm 2).apply 2 3, h.dn, h.dn, half]
  ring

lemma ricci :
    EE.ricci m⁻¹ d D 3 3 = (1 / a^2) * (-D 3 3 0 0 / 2 + r^2 + b^2/4) +
      (-D 2 2 3 3 / 2 + b^2/(4*a^2)) := by
  have c := h.jet.riemannLow_isCurv h.jet.isSymm.inv
  rw [← h.ry, ← h.rn]
  simp only [EE.ricci, EE.contract, Matrix.of_apply, h.jet.riemannUp_eq]
  exact h.trace (fun i j => EE.riemannLow m⁻¹ d D j 3 i 3)
    (fun i => by linear_combination c.skew_right i 3 3 3 / 2)
    (fun i => by linear_combination c.skew_left 3 3 i 3 / 2)

end Seat
end Algebra

/-- Metric profile on the axis `n=0` needed for the Ricci calculation. -/
structure Crown (g : MetricK) (r : K) (P : J.Plane) : Prop where
  pos : 0 < r
  normal {y} : y ∈ spanN r → NormalAt g y
  dy {y} : y ∈ spanN r → difZ g y (ev 0) = 0
  A_hol (s) : HolAt P.A s
  A_ne (s) : P.A s ≠ 0
  yy {y : V} : y 2 = 0 → g y 0 0 = P.A (y 3) ^ 2
  s {y : V} : y 2 = 0 → g y 3 = ev 1
  dn_ys {y : V} : y 2 = 0 → difZ g y (ev 2) 0 3 = P.B (y 3)
  dn_ss {y : V} : y 2 = 0 → difZ g y (ev 2) 3 3 = 0

namespace Crown

open EE.Spot (dm ddm)

variable {r : K} {P : J.Plane} (c : Crown g r P)
include c

lemma mem (h : x 2 = 0) : x ∈ spanN r := by
  change |x 2| < r
  rw [h, abs_zero]; exact c.pos

variable [ArcTheory]

lemma slope (hx : x 2 = 0) :
    dm g x 3 0 0 = 2 * P.A (x 3) * difZ P.A (x 3) 1 := by
  have h := c.normal (c.mem hx)
  change difZ (fun y => g y 0 0) x (ev 3) = _
  rw [axis_rail ((h.hol.apply 0).apply 0) (w := fun s => P.A s ^ 2)
    (fun _ hy => c.yy hy) hx]
  rw [(c.A_hol _).difZ_pow]
  norm_num

lemma curve (hx : x 2 = 0) :
    ddm g x 3 3 0 0 = 2 * difZ P.A (x 3) 1 ^ 2 +
      2 * P.A (x 3) * difZ (fun s => difZ P.A s 1) (x 3) 1 := by
  have h := c.normal (c.mem hx)
  change difZ (fun y => dm g y 3 0 0) x (ev 3) = _
  have hy : HolAt (fun y => dm g y 3 0 0) x :=
    ((h.hol.apply 0).apply 0).holAt_difZ_const _
  have t := c.A_hol (x 3)
  rw [axis_rail hy (w := fun s => 2 * P.A s * difZ P.A s 1)
    (fun _ hy => c.slope hy) hx, ((HolAt.const _).mul t).difZ_mul (t.holAt_difZ_const _),
    (HolAt.const _).difZ_mul t, (HasDifZ.const _).difZ]
  ring

variable [Cal.ZoomTheory]

lemma seat (hx : x 2 = 0) :
    Seat (g x) (dm g x) (ddm g x) (P.A (x 3)) (difZ P.A (x 3) 1) (P.B (x 3)) := by
  have h := c.normal (c.mem hx)
  have s_zero (i j) (hi : i ≠ 2) : dm g x i 3 j = 0 :=
    axis_zero ((h.hol.apply 3).apply j)
      (fun _ hy => by rw [c.s hy, c.s hx]) hx hi
  have dn {x} (hx : x ∈ spanN r) (i j) : dm g x i 2 j = 0 := by
    rw [(c.normal hx).dm]
    exact (c.normal hx).entry_zero _ _
  have dy {x} (hx : x ∈ spanN r) (i j) : dm g x 0 i j = 0 := by
    rw [(c.normal hx).dm, c.dy hx]
    rfl
  have zz {k i j} (z : ∀ y ∈ spanN r, dm g y k i j = 0) (l) :
      ddm g x l k i j = 0 := by
    have e : (fun y => dm g y k i j) =ᶠ[nhdsZ x] fun _ => 0 :=
      (spanN_open (c.mem hx)).mono z
    exact (difZ_congr e (ev l)).trans (HasDifZ.const _).difZ
  refine
    { jet := h.spot.jet
      ne := c.A_ne _
      yy := c.yy hx
      n := h.row
      s := c.s hx
      dn := dn (c.mem hx)
      ddn := fun _ _ _ => zz (fun _ hy => dn hy _ _) _
      dy := dy (c.mem hx)
      ddy := fun _ _ _ => zz (fun _ hy => dy hy _ _) _
      ds := fun i => s_zero 3 i (by decide)
      ss := ?_
      slope := c.slope hx
      cross := by rw [h.dm, c.dn_ys hx] }
  intro i
  by_cases hi : i = 2
  · rw [hi, h.dm, c.dn_ss hx]
  exact s_zero i 3 hi

lemma vacuum (hx : x 2 = 0)
    (contact : difZ (fun y => difZ (fun z => g z 3 3) y (ev 2)) x (ev 2) =
      2 * P.C (x 3))
    {lam : K} (ric : EE.Spot.ricci g x = lam • g x) :
    P.C (x 3) =
      -difZ (fun s => difZ P.A s 1) (x 3) 1 / P.A (x 3) +
        P.B (x 3) ^ 2 / (2 * P.A (x 3) ^ 2) := by
  have z : EE.Spot.ricci g x 3 3 = 0 := by
    rw [ric, Matrix.smul_apply, c.s hx, show ev 1 3 = 0 from rfl, smul_zero]
  rw [EE.Spot.ricci, (c.seat hx).ricci, c.curve hx, show ddm g x 2 2 3 3 = _ from contact] at z
  have ne := c.A_ne (x 3)
  linear_combination (norm := (field_simp; ring)) -z

end Crown
end Axis

end

/-!
## Axis jets of metric and glider velocity

A local calculation in moving coordinates, to apply in proving `Wing.Theory`.
The coordinates are `(Y,U,n,s)`; the “axis” is the whole slice `n=0`.

Differentiate the transported pitch, nullity, a fiber momentum, and
the normal component of the geodesic equation. This gives the profile
and jets wanted in the junction calculation (before Penrose scaling).
Then we can read a plane vacuum law from Ricci on the axis.

The metric and affine velocity are in the glider units. In particular
calculations in this file do not incur a large coefficient from the boost.
-/

namespace Axis

/-- Kinematic hypotheses. `R` is the pitch difference “base minus
variable”; its product with a period-factor ratio `E` gives the
`Y` momentum. -/
structure Helm (g : MetricK) (v : V → V) (r : K) (P : J.Plane) (R E : V → K) : Prop where
  pos : 0 < r
  normal {y} : y ∈ spanN r → NormalAt g y
  dy {y} : y ∈ spanN r → difZ g y (ev 0) = 0
  hol {y} : y ∈ spanN r → HolAt v y
  null {y} : y ∈ spanN r → pair (g y) (v y) (v y) = 0
  geo {y} : y ∈ spanN r → difZ v y (v y) + connection g y (v y) = 0

  R_hol {y} : y ∈ spanN r → HolAt R y
  E_hol {y} : y ∈ spanN r → HolAt E y
  pitch {y} : y ∈ spanN r → difZ R y (v y) = 0
  mom {y} : y ∈ spanN r → pair (g y) (ev 0) (v y) = E y * R y

  vel {y : V} : y 2 = 0 → v y = ev 3
  yy {y : V} : y 2 = 0 → g y 0 0 = P.A (y 3) ^ 2
  us {y : V} : y 2 = 0 → g y 1 3 = 1
  foot {y : V} : y 2 = 0 → R y = 0
  factor {y : V} : y 2 = 0 → E y = 1
  normal_pitch {y : V} : y 2 = 0 → difZ R y (ev 2) = (P.ξ (y 3))⁻¹
  bend {y : V} : y 2 = 0 → difZ g y (ev 2) 0 3 = P.B (y 3)
  A_hol (s) : HolAt P.A s
  ξ_hol (s) : HolAt P.ξ s
  A_ne (s) : P.A s ≠ 0
  ξ_ne (s) : P.ξ s ≠ 0
  W_diff (s) : HasDifZ P.W s 1 (1 / P.A s ^ 2 - P.f s * P.ξ s)
  center (s) : difZ (fun t => difZ P.ξ t 1) s 1 + P.k s * P.ξ s = P.f s

end Axis

variable [ArcTheory]

namespace Front

section

variable {A B : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

lemma chain_two {X : Type} [Add X] [SMul K X] {x e : X} {F v : X → A}
    {df dv} (hf : HasDifZ F x e df) (hv : HasDifZ v x e dv)
    {g : A → B} (h : HolAt g (F x)) :
    HasDifZ (fun y => difZ g (F y) (v y)) x e
      (difZ (fun z => difZ g z (v x)) (F x) df + difZ g (F x) dv) := by
  let J (p : A × A) := difZ g p.1 p.2
  have hj : HolAt J (F x,v x) := h.holAt_difZ _
  apply correct ((hf.pair hv).comp hj)
  change difZ J (F x,v x) (df,dv) = _
  rw [show (df,dv) = (df,(0:A))+((0:A),dv) by simp, hj.difZ_dir_add]
  congr 1
  · have a : HasDifZ (fun z : A => z) (F x) df df := .id
    have d := ((a.pair (.const (v x))).comp hj).difZ
    exact d.symm
  · have a : HasDifZ (fun z : A => z) (v x) dv dv := .id
    have d := (((HasDifZ.const (F x)).pair a).comp hj).difZ
    exact d.symm.trans (a.linear h.difZLinear).difZ

end

end Front

namespace Axis.Helm

variable {g : MetricK} {v : V → V} {r : K} {P : J.Plane} {R E : V → K}
    (h : Helm g v r P R E) {x : V}

include h

omit [ArcTheory] in
lemma mem (hx : x 2 = 0) : x ∈ spanN r := by
  change |x 2| < r
  rw [hx, abs_zero]
  exact h.pos

/-- Differentiating a transport at the axis. Take a scalar constant
there, whose normal derivative there is `w(s)`. -/
lemma trans (hx : x 2 = 0) {f : V → K} (hf : HolAt f x)
    (axis : ∀ y : V, y 2 = 0 → f y = f x)
    {w : K → K} (normal : ∀ y : V, y 2 = 0 → difZ f y (ev 2) = w (y 3)) :
    HasDifZ (fun y => difZ f y (v y)) x (ev 2)
      (difZ w (x 3) 1 + difZ v x (ev 2) 2 * w (x 3)) := by
  have d (u) : difZ f x u = u 2 * w (x 3) := by
    induction u using by_basis with
    | add _ _ ha hb => rw [hf.difZ_dir_add, ha, hb, Pi.add_apply, add_mul]
    | smul _ _ ha =>
      rw [hf.difZ_dir_smul, ha, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc]
    | basis i =>
      by_cases hi : i = 2
      · subst i; rw [normal _ hx, ev, Pi.single_eq_same, one_mul]
      · rw [axis_zero hf axis hx hi, ev, Pi.single_eq_of_ne (Ne.symm hi), zero_mul]
  refine correct (chain_two .id ((h.hol (h.mem hx)).hasDifZ _) hf) ?_
  rw [d, h.vel hx, hf.difZ_comm, axis_rail (hf.holAt_difZ_const _) normal hx]

lemma dn_n (hx : x 2 = 0) :
    difZ v x (ev 2) 2 = difZ P.ξ (x 3) 1 / P.ξ (x 3) := by
  have hz : (fun y => difZ R y (v y)) =ᶠ[nhdsZ x] fun _ => 0 :=
    (spanN_open (h.mem hx)).mono fun _ hy => h.pitch hy
  have d := (h.trans hx (h.R_hol (h.mem hx))
    (fun _ hy => by rw [h.foot hy, h.foot hx])
    (w := fun s => (P.ξ s)⁻¹) (fun _ hy => h.normal_pitch hy)).difZ
  have ne := h.ξ_ne (x 3)
  rw [difZ_congr hz, (HasDifZ.const _).difZ, (h.ξ_hol _).difZ_inv ne] at d
  linear_combination (norm := (field_simp; ring)) -(P.ξ (x 3)) * d

lemma force_axis (hx : x 2 = 0) : difZ v x (v x) 2 = 0 := by
  rw [h.vel hx, axis_zero (h.hol (h.mem hx)) (fun _ hy => by rw [h.vel hy, h.vel hx])
    hx (show (3 : Fin 4) ≠ 2 from by decide)]
  rfl

/-- Differentiated normal force = `ξ''/ξ`. -/
lemma force_mag (hx : x 2 = 0) :
    HasDifZ (fun y => difZ v y (v y) 2) x (ev 2)
      (difZ (fun t => difZ P.ξ t 1) (x 3) 1 / P.ξ (x 3)) := by
  let f (y) := v y 2
  have d {y} (hy : y ∈ spanN r) (w) : difZ f y w = difZ v y w 2 :=
    (h.hol hy).difZ_apply 2 w
  have hf : HolAt f x := (h.hol (h.mem hx)).apply 2
  have g := h.trans hx hf
    (fun _ hy => congrFun ((h.vel hy).trans (h.vel hx).symm) 2)
    (w := fun s => difZ P.ξ s 1 / P.ξ s)
    (fun _ hy => (d (h.mem hy) _).trans (h.dn_n hy))
  refine correct (g.congr ((spanN_open (h.mem hx)).mono fun _ hy => d hy _)) ?_
  have ne := h.ξ_ne (x 3)
  rw [((h.ξ_hol _).holAt_difZ_const _).difZ_div (h.ξ_hol _) ne, h.dn_n hx]
  field_simp
  ring

lemma crown : Crown g r P where
  pos := h.pos
  normal := h.normal
  dy := h.dy
  A_hol := h.A_hol
  A_ne := h.A_ne
  yy := h.yy
  s := by
    intro y hy
    have hm := h.mem hy
    have a := h.mom hm
    have b := h.null hm
    rw [h.vel hy, pair_ev_left, ev_col, h.foot hy, mul_zero] at a
    rw [h.vel hy, pair_ev_left, ev_col] at b
    have hs := (h.normal hm).sym
    exact ext4 ((hs.apply _ _).trans a) ((hs.apply _ _).trans (h.us hy))
      ((hs.apply _ _).trans (congrFun (h.normal hm).row 3)) b
  dn_ys := h.bend
  dn_ss := by
    intro y hy
    have hm := h.mem hy
    have e := (h.normal hm).normal_flow (h.geo hm)
    rw [h.force_axis hy, mul_zero, h.vel hy, pair_ev_left, ev_col] at e
    exact e.symm

lemma pair_s (hx : x 2 = 0) (z) : pair (g x) z (ev 3) = z 1 := by
  rw [pair_swap (h.normal (h.mem hx)).sym, pair_ev_left]
  change _ ⬝ᵥ _ = _
  rw [h.crown.s hx, ev, single_dotProduct, one_mul]

/-- Normal velocity derivative paired with velocity, on the whole strip.
By nullity it equals `-gₙ(v,v)/2`. -/
lemma pair_n (hx : x ∈ spanN r) :
    pair (g x) (difZ v x (ev 2)) (v x) = -difZ v x (v x) 2 := by
  have m := h.normal hx
  have e := m.normal_flow (h.geo hx)
  have d := (h.hol hx).hasDifZ (ev 2)
  have k := (diff_pair (m.hol.hasDifZ _) d d).difZ
  have z : (fun y => pair (g y) (v y) (v y)) =ᶠ[nhdsZ x] fun _ => 0 :=
    (spanN_open hx).mono fun _ hy => h.null hy
  rw [difZ_congr z, (HasDifZ.const _).difZ, pair_swap m.sym (v x), ← e] at k
  linear_combination -k / 2

lemma dn_u (hx : x 2 = 0) : difZ v x (ev 2) 1 = 0 := by
  have e := h.pair_n (h.mem hx)
  rw [h.force_axis hx, neg_zero, h.vel hx, h.pair_s hx] at e
  exact e

lemma y_momentum (hx : x 2 = 0) :
    P.B (x 3) + pair (g x) (ev 0) (difZ v x (ev 2)) = (P.ξ (x 3))⁻¹ := by
  have hm := h.mem hx
  have d : (fun y => pair (g y) (ev 0) (v y)) =ᶠ[nhdsZ x] fun y => E y * R y :=
    (spanN_open hm).mono fun _ hy => h.mom hy
  have e := (diff_pair ((h.normal hm).hol.hasDifZ (ev 2)) (.const (ev 0))
    ((h.hol hm).hasDifZ _)).difZ
  rw [difZ_congr d, (h.E_hol hm).difZ_mul (h.R_hol hm), h.foot hx, h.factor hx,
    h.normal_pitch hx, mul_zero, one_mul, zero_add, pair_zero_left, zero_add, h.vel hx,
    pair_ev_left, ev_col, h.bend hx] at e
  exact e.symm

lemma pair_y (hx : x 2 = 0) (z : V) (k : z 1 = 0) :
    pair (g x) (ev 0) z = P.A (x 3) ^ 2 * z 0 := by
  have m := h.normal (h.mem hx)
  rw [pair_ev_left]
  change _ ⬝ᵥ _ = _
  rw [dotProduct, Fin.sum_univ_four, h.yy hx, k, m.sym.apply 2 0, m.sym.apply 3 0,
    m.row, h.crown.s hx]
  simp [ev]

lemma dn_y (hx : x 2 = 0) :
    difZ v x (ev 2) 0 = difZ P.W (x 3) 1 / P.ξ (x 3) := by
  have e := h.y_momentum hx
  rw [h.pair_y hx _ (h.dn_u hx)] at e
  rw [(h.W_diff _).difZ, J.Plane.f]
  have ne := h.ξ_ne (x 3)
  have na := h.A_ne (x 3)
  linear_combination (norm := (field_simp; ring)) e / P.A (x 3)^2

lemma pair_n_s (hx : x 2 = 0) (z : V) (k : z 1 = 0) :
    pair (difZ g x (ev 2)) z (ev 3) = P.B (x 3) * z 0 := by
  rw [pair, dotProduct, Fin.sum_univ_four, ev_col, ev_col, ev_col, ev_col, k,
    h.bend hx, (h.normal (h.mem hx)).entry_zero, h.crown.dn_ss hx]
  ring

lemma pair_self (hx : x 2 = 0) (z : V) (k : z 1 = 0) :
    pair (g x) z z = z 0 * pair (g x) (ev 0) z + z 2 ^ 2 := by
  have m := h.normal (h.mem hx)
  have s : (g x *ᵥ z) 3 = 0 := by
    change _ ⬝ᵥ _ = _
    rw [h.crown.s hx, ev, single_dotProduct, k, mul_zero]
  have n : (g x *ᵥ z) 2 = z 2 := by
    change _ ⬝ᵥ _ = _
    rw [m.row, ev, single_dotProduct, one_mul]
  rw [pair, dotProduct, Fin.sum_univ_four, pair_ev_left, s, k, n]
  ring

lemma d2_u (hx : x 2 = 0) :
    difZ (fun y => difZ v y (ev 2)) x (ev 2) 1 =
      -difZ (fun s => difZ P.ξ s 1 * P.ξ s + P.W s) (x 3) 1 / P.ξ (x 3) ^ 2 := by
  have hm := h.mem hx
  have m := h.normal hm
  have d : (fun y => pair (g y) (difZ v y (ev 2)) (v y)) =ᶠ[nhdsZ x]
      fun y => -difZ v y (v y) 2 :=
    (spanN_open hm).mono fun _ hy => h.pair_n hy
  have t := h.hol hm
  have e := (diff_pair (m.hol.hasDifZ (ev 2)) ((t.holAt_difZ_const (ev 2)).hasDifZ _)
    (t.hasDifZ _)).difZ
  rw [difZ_congr d, (h.force_mag hx).neg.difZ, h.vel hx, h.pair_s hx,
    h.pair_n_s hx _ (h.dn_u hx), h.pair_self hx _ (h.dn_u hx),
    eq_sub_of_add_eq' (h.y_momentum hx), h.dn_y hx, h.dn_n hx] at e
  have z := h.ξ_hol (x 3)
  have W : HasDifZ P.W (x 3) 1 (difZ P.W (x 3) 1) := by
    rw [(h.W_diff _).difZ]
    exact h.W_diff _
  rw [((((z.holAt_difZ_const _).hasDifZ _).mul (z.hasDifZ _)).add W).difZ]
  have ne := h.ξ_ne (x 3)
  linear_combination (norm := (field_simp; ring)) -e

lemma d2_ss (hx : x 2 = 0) :
    difZ (fun y => difZ g y (ev 2)) x (ev 2) 3 3 = 2 * P.C (x 3) := by
  have hm := h.mem hx
  have m := h.normal hm
  have d : (fun y => pair (difZ g y (ev 2)) (v y) (v y)) =ᶠ[nhdsZ x]
      fun y => 2 * difZ v y (v y) 2 :=
    (spanN_open hm).mono fun _ hy => ((h.normal hy).normal_flow (h.geo hy)).symm
  have t := (h.hol hm).hasDifZ (ev 2)
  have e := (diff_pair ((m.hol.holAt_difZ_const (ev 2)).hasDifZ _) t t).difZ
  rw [difZ_congr d, ((HasDifZ.const _).mul (h.force_mag hx)).difZ, zero_mul, zero_add,
    h.vel hx, h.pair_n_s hx _ (h.dn_u hx), pair_ev_left, ev_col,
    pair_swap (m.diff_sym _), h.pair_n_s hx _ (h.dn_u hx), h.dn_y hx,
    (h.W_diff _).difZ] at e
  have c := h.center (x 3)
  unfold J.Plane.f at e c
  unfold J.Plane.k at c
  have ne := h.ξ_ne (x 3)
  have na := h.A_ne (x 3)
  linear_combination (norm := (field_simp; ring)) -e + 2 * c / P.ξ (x 3)

lemma u_component (hx : x 2 = 0) :
    difZ (fun y => difZ (fun z => v z 1) y (ev 2)) x (ev 2) =
      -difZ (fun s => difZ P.ξ s 1 * P.ξ s + P.W s) (x 3) 1 / P.ξ (x 3) ^ 2 := by
  have k := h.hol (h.mem hx)
  have e : (fun y => difZ (fun z => v z 1) y (ev 2)) =ᶠ[nhdsZ x] fun y => difZ v y (ev 2) 1 :=
    k.eventually.mono fun _ hy => hy.difZ_apply _ _
  rw [difZ_congr e, (k.holAt_difZ_const _).difZ_apply, h.d2_u hx]

lemma contact (hx : x 2 = 0) :
    difZ (fun y => difZ (fun z => g z 3 3) y (ev 2)) x (ev 2) =
      2 * P.C (x 3) := by
  have k := (h.normal (h.mem hx)).hol.holAt_difZ_const (ev 2)
  have e : (fun y => difZ (fun z => g z 3 3) y (ev 2)) =ᶠ[nhdsZ x]
      fun y => difZ g y (ev 2) 3 3 :=
    (spanN_open (h.mem hx)).mono fun _ hy => (h.normal hy).entry ..
  rw [difZ_congr e, (k.apply 3).difZ_apply, k.difZ_apply]
  exact h.d2_ss hx

end Axis.Helm

namespace Axis.Helm

variable {b : Spine K} {p r : K} {R E : V → K}
    (h : Helm (b.gMoving p) (b.vMoving p) r (b.plane p) R E) {x : V}

include h

lemma axis (hx : x 2 = 0) : b.Axis p x := by
  have m := h.normal (h.mem hx)
  exact
    { yy := h.yy hx
      ys := (m.sym.apply 3 0).trans (congrFun (h.crown.s hx) 0)
      us := h.us hx
      ss := congrFun (h.crown.s hx) 3
      dn_ys := (m.entry (ev 2) 0 3).trans (h.bend hx)
      dn_ss := (m.entry (ev 2) 3 3).trans (h.crown.dn_ss hx)
      d2_ss := h.contact hx }

lemma along (hx : x 2 = 0) : b.Along p x := by
  have k := h.hol (h.mem hx)
  exact
    { vel := h.vel hx
      dn_y := (k.difZ_apply 0 (ev 2)).trans (h.dn_y hx)
      dn_n := (k.difZ_apply 2 (ev 2)).trans (h.dn_n hx)
      dn_u := (k.difZ_apply 1 (ev 2)).trans (h.dn_u hx)
      d2_u := h.u_component hx }

end Axis.Helm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Wing
