module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.MultiBlock
public import OAI.NumberTheory.BirchSwinnertonDyer.Norm

/-!
# Maxwell wire rotations

Technicalities for Maxwell; internal API. `size` is the Euclidean norm on real wires,
`op` the corresponding operator norm; `scale` the size of the all-ones vector.

`Allowed q` for the rotation groups in minimax. `query q` is the direct
sum Q of one copy of q per wire block. Its i-th output is q applied
to the i-th input block.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

namespace Maxwell

open _root_.Matrix Matrix
variable {I α β γ : Type*} [Fintype I] [Fintype α] [Fintype β] [Fintype γ]

def scale (α : Type*) [Fintype α] : ℝ := √(Fintype.card α)

lemma scale_nonneg (α : Type*) [Fintype α] : 0 ≤ scale α := Real.sqrt_nonneg _
lemma scale_pos (α : Type*) [Fintype α] [Nonempty α] : 0 < scale α := by
  unfold scale; exact Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos)
lemma one_le_scale (α : Type*) [Fintype α] [Nonempty α] : 1 ≤ scale α := by
  unfold scale
  rw [Real.one_le_sqrt]
  exact_mod_cast Fintype.card_pos

@[simp] lemma scale_sq : scale α ^ 2 = Fintype.card α := Real.sq_sqrt (by positivity)

lemma scale_prod : scale (I × α) = scale I * scale α := by
  simp [scale, Real.sqrt_mul]

open WithLp

def size (x : α → ℝ) := ‖toLp 2 x‖

lemma size_sq (x : α → ℝ) : size x ^ 2 = ∑ i, (x i)^2 := by
  simpa [size] using EuclideanSpace.norm_sq_eq (toLp 2 x)

lemma size_nonneg (x : α → ℝ) : 0 ≤ size x := norm_nonneg _

lemma size_le_of_sq {x : α → ℝ} {r : ℝ} (hr : 0 ≤ r) (h : ∑ i, (x i)^2 ≤ r^2) :
    size x ≤ r :=
  (sq_le_sq₀ (size_nonneg _) hr).mp ((size_sq x).le.trans h)

lemma apply_le_size (x : α → ℝ) (i : α) : |x i| ≤ size x :=
  PiLp.norm_apply_le (toLp 2 x) i

lemma norm_le_size (x : α → ℝ) : ‖x‖ ≤ size x :=
  (pi_norm_le_iff_of_nonneg (size_nonneg x)).mpr (apply_le_size x)

lemma size_le_scale_mul {x : α → ℝ} {r : ℝ} (hr : 0 ≤ r) (h : ∀ i, |x i| ≤ r) :
    size x ≤ r * scale α := by
  apply size_le_of_sq (mul_nonneg hr (scale_nonneg _))
  rw [mul_pow,scale_sq,mul_comm]
  simpa using Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦
    (sq_le_sq.mpr ((h i).trans (le_abs_self _))))

lemma size_le_scale {x : α → ℝ} (h : ∀ i, |x i| ≤ 1) : size x ≤ scale α :=
  (size_le_scale_mul zero_le_one h).trans (by rw [_root_.one_mul])

lemma size_mono {x y : α → ℝ} (h : ∀ i, |x i| ≤ |y i|) : size x ≤ size y := by
  apply size_le_of_sq (size_nonneg _)
  rw [size_sq]
  exact Finset.sum_le_sum fun _ _ ↦ sq_le_sq.mpr (h _)

lemma size_add (x y : α → ℝ) : size (x+y) ≤ size x + size y := norm_add_le ..
lemma size_sub (x y : α → ℝ) : size (x-y) ≤ size x + size y := norm_sub_le ..

@[simp] lemma size_neg (x : α → ℝ) : size (-x) = size x := norm_neg _
@[simp] lemma size_smul (r : ℝ) (x : α → ℝ) : size (r • x) = |r| * size x :=
  norm_smul r _
@[simp] lemma size_zero : size (0 : α → ℝ) = 0 := by simp [size]

@[fun_prop] lemma continuous_size : Continuous (size : (α → ℝ) → ℝ) := by
  unfold size
  fun_prop

lemma size_block (x : I × α → ℝ) :
    size x ^ 2 = ∑ i, size (x ∘ Prod.mk i) ^ 2 := by
  simp [size_sq,Fintype.sum_prod_type]

lemma size_dot (x : α → ℝ) : size x ^ 2 = x ⬝ᵥ x := by
  simp [size_sq,dotProduct,← sq]

lemma sum_abs_le (x : α → ℝ) : ∑ i, |x i| ≤ size x * scale α := by
  simpa [scale, ← size_sq, Real.sqrt_sq (size_nonneg x)] using
    Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i ↦ |x i|) (fun _ ↦ (1 : ℝ))

lemma sum_abs_le_of_size {x : α → ℝ} {B : ℝ} (h : size x ≤ B * scale α) :
    ∑ i, |x i| ≤ B * Fintype.card α := by
  refine (sum_abs_le x).trans ?_
  rw [← scale_sq,sq,← _root_.mul_assoc]
  exact mul_le_mul_of_nonneg_right h (scale_nonneg _)

section

open scoped Matrix.Norms.L2Operator
variable [DecidableEq β]

def op (g : Matrix α β ℝ) : ℝ := ‖g‖

@[fun_prop] lemma continuous_op : Continuous (op : Matrix α β ℝ → ℝ) :=
  continuous_norm

lemma op_nonneg (g : Matrix α β ℝ) : 0 ≤ op g := norm_nonneg _
@[simp] lemma op_zero : op (0 : Matrix α β ℝ) = 0 := norm_zero

lemma op_le {g : Matrix α β ℝ} {r : ℝ} (hr : 0 ≤ r) :
    op g ≤ r ↔ ∀ x, size (g *ᵥ x) ≤ r * size x := by
  rw [op, l2_opNorm_def, ContinuousLinearMap.opNorm_le_iff hr]
  exact (WithLp.equiv 2 (β → ℝ)).forall_congr_left

lemma size_mulVec (g : Matrix α β ℝ) (x : β → ℝ) :
    size (g *ᵥ x) ≤ op g * size x := (op_le (op_nonneg _)).mp le_rfl x

lemma op_mul [DecidableEq γ] (g : Matrix α β ℝ) (h : Matrix β γ ℝ) :
    op (g*h) ≤ op g * op h := l2_opNorm_mul ..

lemma op_multi [DecidableEq I] {g : I → Matrix α β ℝ} {r : ℝ}
    (hr : 0 ≤ r) (h : ∀ i, op (g i) ≤ r) :
    op (multiBlock g) ≤ r := by
  apply (op_le hr).mpr
  intro x
  rw [← sq_le_sq₀ (size_nonneg _) (mul_nonneg hr (size_nonneg _)), mul_pow,
    size_block,size_block x,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← mul_pow]

  apply pow_le_pow_left₀ (size_nonneg _)
  have e : ((multiBlock g *ᵥ x) ∘ Prod.mk i) = g i *ᵥ (x ∘ Prod.mk i) :=
    funext fun a ↦ multiBlock_mulVec g x (i,a)
  rw [e]
  exact (op_le hr).mp (h i) _

lemma size_ortho {g : Matrix β β ℝ} (h : gᵀ * g = 1) (x : β → ℝ) :
    size (g *ᵥ x) = size x := by
  rw [← sq_eq_sq₀ (size_nonneg _) (size_nonneg _), size_dot,size_dot,
    dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, h, one_mulVec]

lemma op_ortho {g : Matrix β β ℝ} (h : gᵀ * g = 1) : op g ≤ 1 :=
  (op_le zero_le_one).mpr (fun x ↦ by rw [size_ortho h, _root_.one_mul])

lemma op_one : op (1 : Matrix β β ℝ) ≤ 1 := op_ortho (by simp)

end

section

variable (q : (α → ℝ) →ₗ[ℝ] ℂ)

def queryConst := ‖q.toContinuousLinearMap‖

lemma queryConst_nonneg : 0 ≤ queryConst q := norm_nonneg _

lemma query_le (x : α → ℝ) : ‖q x‖ ≤ queryConst q * ‖x‖ :=
  q.toContinuousLinearMap.le_opNorm x

lemma query_size (x : α → ℝ) : ‖q x‖ ≤ queryConst q * size x :=
  (query_le q x).trans (mul_le_mul_of_nonneg_left (norm_le_size x) (queryConst_nonneg q))

def query : (I × α → ℝ) →ₗ[ℝ] I → ℂ where
  toFun x i := q (x ∘ Prod.mk i)
  map_add' x y := funext fun i ↦ map_add q (x ∘ Prod.mk i) (y ∘ Prod.mk i)
  map_smul' r x := funext fun i ↦ q.map_smul r (x ∘ Prod.mk i)

omit [Fintype α] [Fintype I] in
lemma query_apply (x : I × α → ℝ) (i) :
    query q x i = q (x ∘ Prod.mk i) := rfl

lemma l2_query (x : I × α → ℝ) : l2 (query q x) ≤ queryConst q * size x := by
  rw [← sq_le_sq₀ (l2_nonneg _) (mul_nonneg (queryConst_nonneg _) (size_nonneg _)),
    mul_pow,l2_sq,size_block,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← mul_pow,query_apply]
  exact pow_le_pow_left₀ (norm_nonneg _) (query_size ..) _

end

variable {J : Type*} [Fintype J]
variable [DecidableEq α] [DecidableEq I] [DecidableEq J]

/-- Admissible rotations of many copies for the given query. -/
structure Allowed (q : (α → ℝ) →ₗ[ℝ] ℂ) (g : Matrix (I × α) (I × α) ℝ) : Prop where
  ortho : gᵀ * g = 1
  compatible : ∃ G : Matrix I I ℂ, Gᴴ*G = 1 ∧
    ∀ x, query q (g *ᵥ x) = G *ᵥ query q x

namespace Allowed

variable {q : (α → ℝ) →ₗ[ℝ] ℂ}
variable {g g' : Matrix (I × α) (I × α) ℝ}

lemma abs_det (h : Allowed q g) : |g.det| = 1 := by
  have e := congrArg Matrix.det h.ortho
  rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs, sq, sq]
  simpa using e

lemma det (h : Allowed q g) : g.det ≠ 0 := abs_ne_zero.mp (h.abs_det ▸ one_ne_zero)

lemma one : Allowed q (1 : Matrix (I × α) (I × α) ℝ) :=
  ⟨by simp, 1, by simp, by simp⟩

lemma mul (h : Allowed q g) (h' : Allowed q g') : Allowed q (g*g') := by
  obtain ⟨G,hG,e⟩ := h.compatible
  obtain ⟨G',hG',e'⟩ := h'.compatible
  refine ⟨?_, G*G', ?_, ?_⟩
  · rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc gᵀ, h.ortho, Matrix.one_mul,
      h'.ortho]
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Gᴴ, hG, Matrix.one_mul, hG']
  · intro x; rw [← mulVec_mulVec, e,e', mulVec_mulVec]

lemma inv (h : Allowed q g) : Allowed q g⁻¹ := by
  obtain ⟨G,hG,e⟩ := h.compatible
  have hg := mul_eq_one_comm.mp h.ortho
  rw [Matrix.inv_eq_left_inv h.ortho]
  refine ⟨by simpa, Gᴴ, by simpa using mul_eq_one_comm.mp hG, ?_⟩
  intro x
  have h' := congrArg (fun y ↦ Gᴴ *ᵥ y) (e (gᵀ *ᵥ x))
  simpa [mulVec_mulVec,hg,hG] using h'.symm

lemma rewire (h : Allowed q g) (e : I ≃ J) :
    Allowed q (reindex (e.prodCongr (Equiv.refl _)) (e.prodCongr (Equiv.refl _)) g) := by
  obtain ⟨G,hG,r⟩ := h.compatible
  rw [reindex_apply]
  refine ⟨?_, G.submatrix e.symm e.symm, ?_, ?_⟩
  · rw [transpose_submatrix,submatrix_mul_equiv,h.ortho]
    exact submatrix_one _ (Equiv.injective _)
  · rw [conjTranspose_submatrix,submatrix_mul_equiv,hG]
    exact submatrix_one _ (Equiv.injective _)
  · intro x
    rw [submatrix_mulVec_equiv,submatrix_mulVec_equiv]
    exact funext fun j ↦ congrFun (r (x ∘ e.prodCongr (Equiv.refl _))) (e.symm j)

lemma many {g : J → Matrix (I × α) (I × α) ℝ} (h : ∀ j, Allowed q (g j)) :
    Allowed q (reindex (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm
      (multiBlock g)) := by
  choose G hG r using (fun j ↦ (h j).compatible)
  rw [reindex_apply]
  refine ⟨?_, multiBlock G, ?_, ?_⟩
  · rw [transpose_submatrix,submatrix_mul_equiv,transpose_multiBlock,multiBlock_mul]
    simp only [(h _).ortho,multiBlock_one]
    exact submatrix_one _ (Equiv.injective _)
  · rw [conjTranspose_multiBlock,multiBlock_mul]
    simp only [hG,multiBlock_one]
  · intro x
    rw [submatrix_mulVec_equiv]
    funext ⟨j,i⟩
    rw [multiBlock_mulVec,query_apply]
    let y := x ∘ (Equiv.prodAssoc ..).symm ∘ Prod.mk j
    refine Eq.trans ?_ (congrFun (r j y) i)
    rw [query_apply]
    exact congrArg q (funext fun a ↦ multiBlock_mulVec g (x ∘ (Equiv.prodAssoc ..).symm) (j,i,a))

lemma phase {g : I → Matrix α α ℝ} {ζ : I → ℂ} (hg : ∀ i, (g i)ᵀ * g i = 1)
    (hz : ∀ i, ‖ζ i‖ = 1) (r : ∀ i x, q (g i *ᵥ x) = ζ i * q x) :
    Allowed q (multiBlock g) := by
  refine ⟨?_, diagonal ζ, ?_, ?_⟩
  · rw [transpose_multiBlock,multiBlock_mul]
    simp only [hg,multiBlock_one]
  · rw [diagonal_conjTranspose,diagonal_mul_diagonal]
    simp [Complex.conj_mul', hz]
  · intro x
    funext i
    rw [mulVec_diagonal,query_apply,query_apply,← r]
    exact congrArg q (funext fun a ↦ multiBlock_mulVec g x (i,a))

open scoped Kronecker

lemma mix (q : (α → ℝ) →ₗ[ℝ] ℂ) {g : Matrix I I ℝ} (hg : gᵀ * g = 1) :
    Allowed q (g ⊗ₖ (1 : Matrix α α ℝ)) := by
  refine ⟨?_, g.map Complex.ofRealHom, ?_, ?_⟩
  · change gᵀ ⊗ₖ (1 : Matrix α α ℝ)ᵀ * (g ⊗ₖ 1) = 1
    rw [← mul_kronecker_mul,hg,transpose_one,Matrix.mul_one,one_kronecker_one]
  · have he : (g.map Complex.ofRealHom)ᴴ = gᵀ.map Complex.ofRealHom := by ext; simp
    rw [he,← Matrix.map_mul,hg]
    simp
  · intro x
    funext i
    rw [query_apply]
    have e : ((g ⊗ₖ (1 : Matrix α α ℝ)) *ᵥ x) ∘ Prod.mk i =
        ∑ j, g i j • (x ∘ Prod.mk j) := by
      funext a
      simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,kroneckerMap_apply,one_apply]
    rw [e,map_sum]
    simp [Matrix.mulVec,dotProduct,query_apply,Complex.real_smul]

end Allowed
end Maxwell
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
