module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Twin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.OrbitCost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.MultiBlock
import Mathlib.Tactic.LinearCombination

/-! Elementary rotations and generation of block unitaries. -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Ad

public section
noncomputable section

open Matrix

variable {K : Type*} [RCLike K] {ι : Type*} [Fintype ι] [DecidableEq ι]

variable (K) in
/-- Rotation with block `[c,-s;s,c]` on indices `i,j`. -/
@[expose] def givens (i j : ι) (c s : ℝ) : Matrix ι ι K :=
  1 + single i i ((c:K)-1) + single j j ((c:K)-1) +
    single i j (-(s:K)) + single j i (s:K)

section
variable {i j : ι} (h : i ≠ j) (c s : ℝ)
include h

theorem givens_mul_l (A : Matrix ι ι K) (k : ι) :
    (givens K i j c s * A) i k = (c:K)*A i k - (s:K)*A j k := by
  simp only [givens, add_mul, one_mul, Matrix.add_apply, single_mul_apply_same,
    single_mul_apply_of_ne _ _ _ _ _ h]
  ring

theorem givens_mul_r (A : Matrix ι ι K) (k : ι) :
    (givens K i j c s * A) j k = (s:K)*A i k + (c:K)*A j k := by
  simp only [givens, add_mul, one_mul, Matrix.add_apply, single_mul_apply_same,
    single_mul_apply_of_ne _ _ _ _ _ h.symm]
  ring

omit h in
theorem givens_mul_o (A : Matrix ι ι K) (k : ι) {l : ι} (hi : l ≠ i) (hj : l ≠ j) :
    (givens K i j c s * A) l k = A l k := by
  simp only [givens, add_mul, one_mul, Matrix.add_apply, single_mul_apply_of_ne _ _ _ _ _ hi,
    single_mul_apply_of_ne _ _ _ _ _ hj, add_zero]

omit h [Fintype ι] in
theorem givens_conjTranspose :
    (givens K i j c s)ᴴ = givens K i j c (-s) := by
  simp [givens, RCLike.star_def]
  abel

theorem givens_unitary (hp : c^2+s^2=1) :
    (givens K i j c s)ᴴ * givens K i j c s = 1 := by
  have hK : (c:K)^2+(s:K)^2=1 := by exact_mod_cast hp
  rw [givens_conjTranspose, ← mul_one (givens K i j c s)]
  ext l k
  rcases eq_or_ne l i with rfl | hi
  · rw [givens_mul_l h, givens_mul_l h, givens_mul_r h, RCLike.ofReal_neg]
    linear_combination ((1:Matrix ι ι K) l k)*hK
  rcases eq_or_ne l j with rfl | hj
  · rw [givens_mul_r h, givens_mul_l h, givens_mul_r h, RCLike.ofReal_neg]
    linear_combination ((1:Matrix ι ι K) l k)*hK
  rw [givens_mul_o _ _ _ _ hi hj, givens_mul_o _ _ _ _ hi hj]

end

private theorem unitary_mul {A B : Matrix ι ι K} (ha : Aᴴ * A = 1) (hb : Bᴴ * B = 1) :
    (A*B)ᴴ * (A*B) = 1 := by
  rw [conjTranspose_mul, mul_assoc, ← mul_assoc Aᴴ, ha, one_mul, hb]

private theorem unitary_diag (p : ι → K) (hp : ∀ i, ‖p i‖=1) :
    (diagonal p)ᴴ * diagonal p = 1 := by
  rw [diagonal_conjTranspose, diagonal_mul_diagonal]
  ext i j
  simp [one_apply, diagonal_apply, RCLike.star_def, RCLike.conj_mul, hp]

private theorem clean_col (A : Matrix ι ι K) (ha : Aᴴ * A = 1)
    (i : ι) (hi : ∀ j, j ≠ i → A j i = 0) :
    ‖A i i‖=1 ∧ ∀ j, j ≠ i → A i j = 0 := by
  have hh j : star (A i i) * A i j = if i=j then 1 else 0 := by
    have : (Aᴴ * A) i j = _ := (Matrix.ext_iff.mpr ha) i j
    rw [Matrix.mul_apply, Finset.sum_eq_single i, conjTranspose_apply, one_apply] at this
    · exact this
    · intro k _ h; simp [hi k h]
    · simp
  have hx := hh i
  rw [_root_.ite_eq_left rfl] at hx
  constructor
  · replace hx := congrArg Norm.norm hx
    simp only [norm_mul, norm_star, norm_one] at hx
    nlinarith [norm_nonneg (A i i)]
  · intro j hj
    have hn : star (A i i) ≠ 0 := by intro e; simp [e] at hx
    have hz := hh j
    rw [_root_.ite_eq_right (Ne.symm hj), mul_eq_zero] at hz
    exact hz.resolve_left hn

private theorem make_phase (z : K) :
    ∃ w : K, ‖w‖=1 ∧ w*z=(‖z‖:K) := by
  by_cases hz : z=0
  · exact ⟨1, norm_one, by simp [hz]⟩
  refine ⟨(‖z‖:K)/z, ?_, div_mul_cancel₀ _ hz⟩
  rw [norm_div, RCLike.norm_ofReal, abs_norm, div_self (norm_ne_zero_iff.mpr hz)]

private theorem make_rot (x y : ℝ) (hy : 0<y) :
    ∃ c s : ℝ, c^2+s^2=1 ∧ s*x+c*y=0 := by
  have hd : 0 < x^2+y^2 := by positivity
  refine ⟨x/√(x^2+y^2), -y/√(x^2+y^2), ?_, by ring⟩
  rw [div_pow, div_pow, neg_sq, ← add_div, Real.sq_sqrt hd.le, div_self hd.ne']

variable {κ : Type*}

/-- To prove `P` for all block unitaries where blocks are indexed by `key`,
it suffices to treat diagonal phases, Givens rotations within a block,
and multiplication. -/
theorem givens_induction (key : ι → κ) (P : Matrix ι ι K → Prop)
    (phase : ∀ p : ι → K, (∀ i, ‖p i‖=1) → P (diagonal p))
    (rotate : ∀ i j : ι, i ≠ j → key i = key j →
      ∀ c s : ℝ, c^2+s^2=1 → P (givens K i j c s))
    (mul : ∀ A B, P A → P B → P (A*B))
    (A : Matrix ι ι K) (hunit : Aᴴ * A = 1)
    (hblock : ∀ i j, key i ≠ key j → A i j = 0) :
    P A := by
  suffices ∀ S : Finset ι, (∀ i, i ∉ S → ∀ j, j ≠ i → A j i = 0) → P A from
    this Finset.univ (by simp)
  intro S hS
  induction S using Finset.induction_on generalizing A with
  | empty =>
    have hc i := hS i (Finset.notMem_empty _)
    have e : diagonal (fun i => A i i) = A := by
      ext i j
      rcases eq_or_ne i j with rfl | h
      · rw [diagonal_apply_eq]
      · rw [diagonal_apply_ne _ h, hc j i h]
    exact e ▸ phase _ fun i => (clean_col A hunit i (hc i)).1
  | @insert i S hi IH =>

    suffices ∀ T : Finset ι, (∀ j, j ∉ T → j ≠ i → A j i = 0) → P A from
      this Finset.univ (by simp)
    intro T hT
    induction T using Finset.induction_on generalizing A with
    | empty =>
      refine IH A hunit hblock fun k hk => ?_
      rcases eq_or_ne k i with rfl | h
      · exact fun j => hT j (by simp)
      · exact hS k (by simp [h,hk])
    | @insert j T hj ih =>
      have t_old k (hk : k ∉ T) (hkj : k ≠ j) := hT k (by simp [hk,hkj])
      by_cases h : j=i ∨ A j i=0
      · refine ih A hunit hblock hS fun k hk hki => ?_
        rcases eq_or_ne k j with rfl | hkj
        · exact h.resolve_left hki
        · exact t_old k hk hkj hki
      push Not at h
      have hij : i ≠ j := Ne.symm h.1
      have je : j ∈ insert i S := by
        by_contra e
        exact h.2 ((clean_col A hunit j (hS j e)).2 i hij)
      have eq : key i = key j := by
        by_contra ne; exact h.2 (hblock j i (Ne.symm ne))

      -- phase all rows, then rotate rows i and j
      choose p hp hz using fun k => make_phase (A k i)
      obtain ⟨c,s,hu,hzero⟩ :=
        make_rot ‖A i i‖ ‖A j i‖ (norm_pos_iff.mpr h.2)
      have hv := unitary_diag p hp
      have hw := givens_unitary (K:=K) hij c s hu

      suffices P (givens K i j c s * (diagonal p * A)) by
        have R : P ((givens K i j c s)ᴴ) := by
          rw [givens_conjTranspose]
          exact rotate i j hij eq _ _ (by rw [neg_sq, hu])
        have D : P (diagonal p)ᴴ := by
          rw [diagonal_conjTranspose]
          exact phase _ fun l => (norm_star _).trans (hp l)
        replace this := mul _ _ R this
        rw [← mul_assoc, hw, one_mul] at this
        replace this := mul _ _ D this
        rwa [← mul_assoc, hv, one_mul] at this

      refine ih _ (unitary_mul hw (unitary_mul hv hunit)) ?_ ?_ ?_
      · intro k l hkl
        obtain rfl | hki := eq_or_ne i k
        · rw [givens_mul_l hij, diagonal_mul, diagonal_mul, hblock i l hkl,
            hblock j l (by rwa [← eq])]
          ring
        obtain rfl | hkj := eq_or_ne j k
        · rw [givens_mul_r hij, diagonal_mul, diagonal_mul, hblock j l hkl,
            hblock i l (by rwa [eq])]
          ring
        rw [givens_mul_o _ _ _ _ hki.symm hkj.symm, diagonal_mul, hblock k l hkl, mul_zero]

      · intro l hl k hkl
        have xi := hS l hl i (ne_of_mem_of_not_mem (Finset.mem_insert_self _ _) hl)
        have xj := hS l hl j (ne_of_mem_of_not_mem je hl)
        obtain rfl | hi' := eq_or_ne k i
        · rw [givens_mul_l hij, diagonal_mul, diagonal_mul, xi, xj]
          ring
        obtain rfl | hj' := eq_or_ne k j
        · rw [givens_mul_r hij, diagonal_mul, diagonal_mul, xi, xj]
          ring
        rw [givens_mul_o _ _ _ _ hi' hj', diagonal_mul, hS l hl k hkl, mul_zero]
      · intro k hk hki
        obtain rfl | hkj := eq_or_ne k j
        · rw [givens_mul_r hij, diagonal_mul, diagonal_mul, hz, hz]
          exact_mod_cast hzero
        rw [givens_mul_o _ _ _ _ hki hkj, diagonal_mul, t_old k hk hkj hki, mul_zero]

end
end
end BSD.Ad

/-! Embedding a pair action in a tuple, and infinitesimal pair generators. -/

public section
noncomputable section

namespace BSD.Ad

open Matrix
open scoped ComplexConjugate Matrix.Norms.Operator

variable {α β : Type*}

theorem labels_reindex [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (g : Matrix α α ℂ) :
    labels (reindex e e g) =
      reindex (e.prodCongr (Equiv.refl _)) (e.prodCongr (Equiv.refl _)) (labels g) :=
  labels_submatrix g e.symm e.symm

theorem labels_diagonal [Fintype α] [DecidableEq α] {d : α → ℂ} (h : ∀ i, d i ≠ 0) :
    labels (diagonal d) = multiBlock (fun i => rMul (d i)⁻¹) := by
  rw [labels,SqMat.diag_inv h,diagonal_transpose]
  ext ⟨i,a⟩ ⟨j,b⟩
  by_cases hij : i=j <;> simp [rMat_apply,multiBlock_apply,hij]

namespace Twin

variable (e : Fin 2 ⊕ β ≃ α)

universe u in
theorem pick {ι : Type u} [Finite ι] {i j : ι} (h : i ≠ j) :
    ∃ (κ : Type u) (_ : Fintype κ) (e : Fin 2 ⊕ κ ≃ ι),
      e (.inl 0)=i ∧ e (.inl 1)=j := by
  classical
  have hinj : Function.Injective ![i,j] := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [h,h.symm]
  refine ⟨{x : ι // x ∉ Set.range ![i,j]}, Fintype.ofFinite _,
    (Equiv.sumCongr (Equiv.ofInjective _ hinj) (Equiv.refl _)).trans
      (Equiv.sumCompl (· ∈ Set.range ![i,j])), rfl,rfl⟩

@[expose] def lace : P ⊕ β × Fin 2 ≃ α × Fin 2 :=
  (Equiv.sumCongr (row _) (Equiv.refl _)).trans (Multi.weave e _)

section
variable [DecidableEq β]

@[expose] def place (g : Two) : Matrix α α ℂ :=
  reindex e e (blockSum g 1)

variable [DecidableEq α]

@[simp] theorem place_one : place e 1 = 1 := by simp [place,reindex_apply]

theorem place_add_single (g : Two) (i j : Fin 2) (z : ℂ) :
    place e (g + single i j z) = place e g + single (e (.inl i)) (e (.inl j)) z := by
  have b : blockSum (g + single i j z) (1 : Matrix β β ℂ) =
      blockSum g 1 + single (.inl i) (.inl j) z := by
    ext (k|k) (l|l) : 2 <;> simp [blockSum,single_apply]
  simp [place,b,reindex_apply,submatrix_add,submatrix_single_equiv]

theorem place_U (z : ℂ) :
    place e (U z) = 1 + single (e (.inl 0)) (e (.inl 1)) z := by
  rw [U_eq,place_add_single,place_one]

theorem place_givens (c s : ℝ) :
    place e (givens ℂ 0 1 c s) = givens ℂ (e (.inl 0)) (e (.inl 1)) c s := by
  simp only [givens,place_add_single,place_one]

variable [Fintype α] [Fintype β]

theorem place_unit {g : Two} (h : IsUnit g) : IsUnit (place e g) := by
  simpa [place,SqMat.unit_iff,det_reindex_self] using SqMat.det h

theorem labels_place {g : Two} (h : IsUnit g) :
    labels (place e g) = reindex (lace e) (lace e) (blockSum (lab g) 1) := by
  rw [place,labels_reindex,blockSum,labels_fromBlocks h isUnit_one,labels_one]
  ext i j
  obtain ⟨x,rfl⟩ := (lace e).surjective i
  obtain ⟨y,rfl⟩ := (lace e).surjective j
  simp only [reindex_apply,submatrix_apply,Equiv.symm_apply_apply]
  cases x <;> cases y <;>
    simp [lace,blockSum,lab,reindex_apply]

end

theorem lab_givens (c s : ℝ) (h : c^2+s^2=1) :
    lab (givens ℂ 0 1 c s) =
      fromBlocks (c • 1) ((-s) • 1) (s • 1) (c • 1) := by
  rw [lab,labels_unitary (givens_unitary zero_ne_one c s h),← mat,mat_blocks]
  simp [givens,rMul_ofReal,rMul_neg]

variable [DecidableEq α]

theorem diag_single (i : α) (z : ℂ) :
    1 + single i i z = diagonal (fun k => if i=k then 1+z else 1) := by
  ext k l : 2
  simp [single_apply,diagonal_apply,one_apply]
  split_ifs <;> simp_all; grind

/-- Infinitesimal pair action. -/
def bloom (i j : α) (z : ℂ) : ℂ →L[ℝ] Matrix α α ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => single i j (v*z) + single j i (conj (v*z))
      map_add' := by intro v w; simp [add_mul,single_add]; abel
      map_smul' := by intro r v; simp [smul_add,smul_single,mul_assoc] }

theorem bloom_apply (i j : α) (z v : ℂ) :
    bloom i j z v = single i j (v*z) + single j i (conj (v*z)) := by
  unfold bloom; simp

@[simp] theorem bloom_zero (i j : α) : bloom i j 0 = 0 := by
  ext v : 1
  simp [bloom_apply]

theorem place_bloom [DecidableEq β] (z v : ℂ) :
    place e (1 + bloom 0 1 z v) = 1 + bloom (e (.inl 0)) (e (.inl 1)) z v := by
  rw [bloom_apply, ← add_assoc, place_add_single,place_add_single,place_one,
    bloom_apply, add_assoc]

variable [Fintype α]

theorem bloom_norm (i j : α) (z x : ℂ) :
    ‖bloom i j z x‖ ≤ 2 * ‖z‖ * ‖x‖ := by
  rw [bloom_apply]
  refine (norm_add_le ..).trans_eq ?_
  rw [op_single,op_single,Complex.norm_conj,norm_mul]
  ring

@[expose] def rise (R : Matrix α α ℂ) := ∑ i, ∑ j, bloom i j (R i j)

theorem rise_apply (R : Matrix α α ℂ) (v : ℂ) :
    rise R v = v • R + conj v • Rᴴ := by
  conv_rhs => rw [R.matrix_eq_sum_single]
  simp [rise,bloom_apply,conjTranspose_sum,Finset.sum_add_distrib,Finset.smul_sum,smul_single]

theorem rise_norm (R : Matrix α α ℂ) (v : ℂ) :
    ‖rise R v‖ ≤ (2 * (Fintype.card α : ℝ)^2 * ‖R‖) * ‖v‖ := by
  simp only [rise,_root_.sum_apply]
  calc
    _ ≤ ∑ _i : α, ∑ _j : α, 2 * ‖R‖ * ‖v‖ := by
      refine norm_sum_le_of_le _ (fun i _ => norm_sum_le_of_le _ fun j _ => ?_)
      refine (bloom_norm ..).trans ?_
      gcongr
      exact entry_le_op ..
    _ = _ := by simp; ring

end Twin
end BSD.Ad

end
end
end OAI.NumberTheory.BirchSwinnertonDyer
