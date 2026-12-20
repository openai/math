module
public import OAI.NumberTheory.BSD.C09.Spread.Defs
public import OAI.NumberTheory.BSD.C09.Quaternion.Push
import OAI.NumberTheory.BSD.C09.Spread.Properties
import OAI.NumberTheory.BSD.C09.Spread.Test
import OAI.NumberTheory.BSD.C09.Quaternion.Det

@[expose] public noncomputable section
set_option autoImplicit false

open Sum Function Filter Topology
open scoped Matrix Matrix.Norms.Frobenius Quaternion

namespace OAI.NumberTheory.BSD.C10.Decoupling

open QHerm C09

variable {i j k : Type}

/-- The usual fan to copies. -/
def fan (i : Type) (n : ℕ) : Matrix (i × Fin n) i ℍ :=
  (1 / Real.sqrt n) • (qpush Prod.fst)ᴴ

theorem mul_fanH [Fintype i] (A : Matrix j i ℍ) (n : ℕ) :
    A * (fan i n)ᴴ = (1 / Real.sqrt n) • A.submatrix id Prod.fst := by
  rw [fan, Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_smul, mul_qpush]

theorem fan_mul [Fintype i] (n : ℕ) (A : Matrix i j ℍ) :
    fan i n * A = (1 / Real.sqrt n) • A.submatrix Prod.fst id := by
  rw [fan, Matrix.smul_mul, qpushH_mul]

/-- Zero ordinary rows. -/
def bare (H : QHerm i) : QHerm (Empty ⊕ i) :=
  H.submatrix (Sum.elim Empty.elim id)

/-- Ordinary individuals from spread rows. -/
def pool (a n : ℕ) (H : QHerm i) : QHerm (i × Fin n) :=
  ((bare H).expand a n).submatrix inr

theorem pool_apply [DecidableEq i] (a n : ℕ) (H : QHerm i) (x y : i × Fin n) :
    pool a n H x y =
      (n : ℝ)⁻¹ • (H x.1 y.1 - if x.1 = y.1 then 1 else 0) +
      if x = y then (((a:ℝ)⁻¹:ℝ):ℍ) else 0 :=
  expand_rr (bare H) ..

theorem pool_diag (a n : ℕ) (H : QHerm i) (x : i × Fin n) :
    (pool a n H).diag x = (H.diag x.1 - 1) / n + (a:ℝ)⁻¹ :=
  expand_diag_r (bare H) ..

theorem pool_eq [DecidableEq i] [Fintype i] (a n : ℕ) (H : QHerm i) :
    pool a n H = (H - 1).cong (fan i n) + (a:ℝ)⁻¹ • 1 := by
  apply QHerm.ext
  rw [add_m, cong_m, fan_mul, Matrix.smul_mul, mul_fanH, smul_smul, ← sq,
    one_div, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  refine Matrix.ext fun x y => ?_
  rw [pool_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.submatrix_apply,
    Matrix.submatrix_apply, sub_m, one_m, id_eq, id_eq, Matrix.sub_apply,
    Matrix.one_apply, smul_m, Matrix.smul_apply, one_m, Matrix.one_apply]
  congr 1
  split
  · rw [Algebra.smul_def, mul_one]; rfl
  · rw [smul_zero]

theorem pool_submatrix (a n : ℕ) (H : QHerm i) {f : j → i} (hf : Injective f) :
    (pool a n H).submatrix (Prod.map f id) = pool a n (H.submatrix f) := by
  classical
  have hg := hf.prodMap (injective_id (α := Fin n))
  refine QHerm.ext (Matrix.ext (fun x y => ?_))
  rw [submatrix_m, Matrix.submatrix_apply, pool_apply, pool_apply]
  simp only [hg.eq_iff, Prod.map_fst, hf.eq_iff]
  rfl

section
variable [Fintype i] [DecidableEq i]

def pair (a n : ℕ) (H : QHerm i) (ε : ℝ) : QHerm ((i × Fin n) ⊕ i) :=
  (pool a n (H + ε • 1)).block (fan i n * H.m) H

theorem pair_lr (a n : ℕ) (H : QHerm i) (ε : ℝ) (x y) :
    pair a n H ε (inl x) (inr y) = (1 / Real.sqrt n) • H x.1 y := by
  rw [pair, fan_mul]
  rfl

theorem pair_rl (a n : ℕ) (H : QHerm i) (ε : ℝ) (x y) :
    pair a n H ε (inr x) (inl y) = (1 / Real.sqrt n) • H x y.1 := by
  rw [← star_apply, pair_lr, star_smul, star_trivial, star_apply]

theorem pair_ll (a n : ℕ) (H : QHerm i) (ε : ℝ) (x y) :
    pair a n H ε (inl x) (inl y) = pool a n (H + ε • 1) x y := rfl

theorem pair_rr (a n : ℕ) (H : QHerm i) (ε : ℝ) (x y) :
    pair a n H ε (inr x) (inr y) = H x y := rfl

/-- Retain all ordinary individuals; some auxiliaries. -/
def pairWith (a n : ℕ) (H : QHerm i) (ε : ℝ) (f : j → i) :
    QHerm ((i × Fin n) ⊕ j) :=
  (pair a n H ε).submatrix (Sum.map id f)
end

private def paired [DecidableEq i] (H : QHerm i) (ε : ℝ) (f : j → i) : QHerm (i ⊕ j) :=
  (H + ε • 1).block (H.off id f) (H.submatrix f)

open scoped RealInnerProductSpace in
private theorem not_pd [Fintype k] {M : QHerm k} {x y : k} (hxy : x ≠ y)
    (h : (M x x).re - (M x y).re - ((M x y).re - (M y y).re) = 0) :
    ¬ M.PD := by
  classical
  have hinner (u v : k) : ⟪QCol.e u, M.m * QCol.e v⟫ = (M u v).re := by
    rw [Matrix.inner_eq_qtr', Matrix.qtr_sum_diag, Fintype.sum_unique, Matrix.mul_apply]
    simp [apply_ite star]
  have hn : QCol.e x - QCol.e y ≠ 0 := by
    intro hz
    have := congrArg (fun z : QCol k => z x ()) hz
    simp [hxy] at this
  intro hp
  apply (hp _ hn).ne'
  rw [QHerm.eval, Matrix.mul_sub, inner_sub_left, inner_sub_right, inner_sub_right,
      M.inner_symm (QCol.e y) (QCol.e x), hinner, hinner, hinner, h]

private theorem paired_test [DecidableEq i] [Fintype i] [Fintype j]
    (H : QHerm i) (ε : ℝ) (f : j → i) (b : j) :
    ¬ (paired H ε f - spike (inr b) ε).PD := by
  classical
  refine not_pd (x := inl (f b)) (y := inr b) (by simp) ?_
  simp [paired, spike_apply]

section Expand
variable (D : QHerm (k ⊕ (i ⊕ j))) (a n : ℕ)

private theorem copy_copy [DecidableEq i] (x y : i × Fin n) :
    D.expandMixed a n inl inr (inl (inr x)) (inl (inr y)) =
      (n:ℝ)⁻¹ • (D (inr (inl x.1)) (inr (inl y.1)) - if x.1 = y.1 then 1 else 0) +
      if x = y then (((a:ℝ)⁻¹:ℝ):ℍ) else 0 := by
  classical
  simp only [expandMixed, transferMixed, submatrix_m, Matrix.submatrix_apply,
    Equiv.sumAssoc_apply_inl_inr, transfer_rr, Sum.elim_inl, comp_apply, inl.injEq]
  rw [← sq, one_div, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

private theorem copy_old (x : i × Fin n) (y : k) :
    D.expandMixed a n inl inr (inl (inr x)) (inl (inl y)) =
      (1 / Real.sqrt n) • D (inr (inl x.1)) (inl y) := by
  rw [expandMixed, transferMixed, submatrix_m, Matrix.submatrix_apply,
    Equiv.sumAssoc_apply_inl_inr, Equiv.sumAssoc_apply_inl_inl, transfer_rl]
  rfl

private theorem copy_keep (x : i × Fin n) (y : j) :
    D.expandMixed a n inl inr (inl (inr x)) (inr y) =
      (1 / Real.sqrt n) • D (inr (inl x.1)) (inr (inr y)) := by
  classical
  simp [expandMixed, transferMixed, transfer_rr]

private theorem tail_matrix :
    (D.expandMixed a n inl inr).submatrix (Sum.map inl id) =
      D.submatrix (Sum.map id inr) := by
  classical
  ext (x|x) (y|y) : 2 <;>
    simp [expandMixed, transferMixed, transfer_ll, transfer_lr, transfer_rl, transfer_rr]

end Expand

section Test

/-- Put copies after, not before, the new component from the exit test. -/
private def reorder : i ⊕ Unit → (Empty ⊕ Unit) ⊕ i :=
  Sum.elim inr (fun u => inl (inr u))

private theorem reorder_bij : Bijective (reorder (i := i)) := by
  let f : (Empty ⊕ Unit) ⊕ i → i ⊕ Unit :=
    Sum.elim (Sum.elim Empty.elim inr) inl
  exact bijective_iff_has_inverse.mpr ⟨f, by rintro (_|_) <;> rfl, by
    rintro ((x|x)|x)
    · exact x.elim
    all_goals rfl⟩

private def tails : (Empty ⊕ Unit) ⊕ j → (i ⊕ Unit) ⊕ j :=
  Sum.map (Sum.map Empty.elim id) id

private theorem ext_tails {M N : QHerm ((i ⊕ Unit) ⊕ j)}
    (h : M.submatrix tails = N.submatrix tails)
    (hc : ∀ (x : i) y, M (inl (inl x)) y = N (inl (inl x)) y) :
    M = N := by
  have cases' (x : (i ⊕ Unit) ⊕ j) :
      (∃ z, x = inl (inl z)) ∨ (∃ z, x = tails z) := by
    rcases x with (x|x)|x
    · exact .inl ⟨_,rfl⟩
    · exact .inr ⟨inl (inr x),rfl⟩
    · exact .inr ⟨inr x,rfl⟩
  ext x y : 2
  rcases cases' x with ⟨x,rfl⟩|⟨x,rfl⟩
  · exact hc ..
  rcases cases' y with ⟨y,rfl⟩|⟨y,rfl⟩
  · rw [← star_apply, hc, star_apply]
  · exact congrArg (fun A => A.m x y) h

private theorem cut_tail (M : QHerm (((Empty ⊕ Unit) ⊕ i) ⊕ j)) :
    (M.submatrix (Sum.map reorder id)).submatrix tails =
      M.submatrix (Sum.map inl id) := by
  have hh (x : (Empty ⊕ Unit) ⊕ j) :
      Sum.map (reorder (i := i)) id (tails x) = Sum.map inl id x := by
    rcases x with (x|x)|x
    · exact x.elim
    all_goals rfl
  ext x y : 2
  simp only [submatrix_m, Matrix.submatrix_apply, hh]

private theorem tails_test (D : QHerm (i ⊕ j)) (b : j) (r t : ℝ) :
    (D.exitTest b r t).submatrix tails =
      (D.submatrix (Sum.map Empty.elim id)).exitTest b r t :=
  (exitTest_submatrix D _ injective_id b r t).symm

private theorem tails_test' (D : QHerm (Empty ⊕ (i ⊕ j))) (b : j) (r t : ℝ) :
    (D.exitTest (inr b) r t).submatrix (Sum.map id inr) =
      (D.submatrix (Sum.map id inr)).exitTest b r t := by
  rw [exitTest_submatrix D id inr_injective, Sum.map_id_id]

private theorem test_row (D : QHerm (i ⊕ j)) (b : j) (r t : ℝ)
    (x : (i ⊕ Unit) ⊕ j)
    (hx : dupIndex b x ≠ inr b)
    (y : (i ⊕ Unit) ⊕ j) :
    D.exitTest b r t x y =
      dupWeight b (Real.sqrt r)⁻¹ (Real.sqrt t / Real.sqrt r) y •
        D (dupIndex b x) (dupIndex b y) := by
  classical
  have hn : x ≠ inr b := by rintro rfl; exact hx rfl
  have hw (s t) : dupWeight b s t x = 1 := by
    rcases x with (x|x)|x
    · rfl
    · exact (hx rfl).elim
    · have hxb : x ≠ b := fun h => hn (congrArg _ h)
      simp [dupWeight, hxb]
  simp [exitTest, hw, spike_apply, hn, hx]

variable [Fintype i] [DecidableEq i]
variable (H : QHerm i) (ε : ℝ) (f : j → i)

private theorem pair_tail (a n : ℕ) :
    (pairWith a n H ε f).submatrix (Sum.map Empty.elim id) =
      (bare (paired H ε f)).submatrix (Sum.map id inr) := by
  ext (x|x) (y|y) : 2
  · exact x.elim
  · exact x.elim
  · exact y.elim
  · rfl

omit [Fintype i] in
private theorem paired_test_ll (b : j) (r t : ℝ) (x y : i) :
    (bare (paired H ε f)).exitTest (inr b) r t (inr (inl x)) (inr (inl y)) =
      (H + ε • 1) x y := by
  rw [test_row _ _ _ _ _ (by simp [dupIndex]),
    show dupWeight (inr b) (Real.sqrt r)⁻¹ (Real.sqrt t / Real.sqrt r)
      (ι := Empty) (inr (inl y)) = 1 by simp [dupWeight], one_smul]
  rfl

private theorem commute (a n : ℕ) (b : j) (r t : ℝ) :
    (pairWith a n H ε f).exitTest b r t =
      (((bare (paired H ε f)).exitTest (inr b) r t).expandMixed a n inl inr).submatrix
        (Sum.map reorder id) := by
  apply ext_tails
  · rw [tails_test, cut_tail, tail_matrix, tails_test', pair_tail]
  intro x y
  rw [test_row _ _ _ _ _ (by simp [dupIndex]), pairWith, submatrix_m,
    Matrix.submatrix_apply, submatrix_m, Matrix.submatrix_apply]
  rcases y with (y|y)|y
  all_goals simp only [dupIndex, reorder, Sum.elim_inl, Sum.elim_inr,
    Sum.map_inl, Sum.map_inr, id_eq]
  · rw [pair_ll, copy_copy, paired_test_ll, pool_apply]
    exact one_smul ℝ _
  · rw [pair_lr, copy_old, test_row _ _ _ _ _ (by simp [dupIndex]), smul_comm]
    rfl
  · rw [pair_lr, copy_keep, test_row _ _ _ _ _ (by simp [dupIndex]), smul_comm]
    classical
    simp only [dupWeight, Sum.elim_inr, inr.injEq]
    rfl

end Test

section Vanishing
variable [Fintype i] [DecidableEq i] [Fintype j]
variable (N : Numerics) [N.CenterBasic] [N.SpreadBase]
variable (H : QHerm i) {ε : ℝ}

private theorem exit_joint (hε : 0 < ε) (f : j → i) (b : j) (x : ℝ) :
    Tendsto (fun z => N.exitBound 0 (pairWith N.a z.1 H ε f) b ε z.2)
      (atTop ×ˢ 𝓝 x) (𝓝 0) := by
  let D := bare (paired H ε f)
  have hzero : N.exitBound 0 D (inr b) ε x = 0 := by
    refine N.exitBound_eq_zero' 0 (inr b) hε ?_ x
    rw [show D.submatrix inr = paired H ε f from rfl]
    exact paired_test H ε f b
  have ht : Tendsto (fun z : ℕ × ℝ => D.exitTest (inr b) ε z.2)
      (atTop ×ˢ 𝓝 x) (𝓝 (D.exitTest (inr b) ε x)) :=
    tendsto_exitTest _ tendsto_const_nhds hε tendsto_const_nhds tendsto_snd
  have bij : Bijective (Sum.elim inl inr : i ⊕ j → i ⊕ j) := by
    rw [Sum.elim_inl_inr]
    exact bijective_id
  rw [← hzero]
  rw [Numerics.exitBound, Edges.join_zero_zero]
  have hl := N.mixedV_tendsto_expandMixed 0 bij ht tendsto_fst
  refine (hl.const_mul _).congr fun z => ?_
  rw [Numerics.exitBound, commute, Edges.join_zero_zero, Edges.join_zero_zero]
  apply congrArg (_ * ·)
  exact (N.mixedV_bijective 0 ((D.exitTest (inr b) ε z.2).expandMixed N.a z.1 inl inr)
    reorder_bij bijective_id).symm

theorem phase_pair (hε : 0 < ε) (f : j → i) (b : j)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ t ∈ Set.Icc (0:ℝ) 1,
      N.exitBound 0 (pairWith N.a n H ε f) b ε t ≤ η := by
  have h : ∀ᶠ z in atTop ×ˢ 𝓝ˢ (Set.Icc (0:ℝ) 1),
      N.exitBound 0 (pairWith N.a z.1 H ε f) b ε z.2 ≤ η := by
    rw [isCompact_Icc.prod_nhdsSet_eq_biSup]
    exact mem_iSup.mpr fun x => mem_iSup.mpr fun _ =>
      (exit_joint N H hε f b x).eventually (ge_mem_nhds hη)
  obtain ⟨_,hs,_,ht,hst⟩ := mem_prod_iff.1 h
  exact mem_of_superset hs fun n hn t ht' =>
    @hst (n,t) ⟨hn,subset_of_mem_nhdsSet ht ht'⟩

end Vanishing

theorem bare_inr (H : QHerm i) : (bare H).submatrix inr = H := rfl

theorem det_iso [Fintype i] [DecidableEq i] (a : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (r • (1 : QHerm i)).det ^ a = r ^ (a * Fintype.card i) := by
  rw [det_smul, det_one, mul_one, abs_of_nonneg hr, ← pow_mul, Nat.mul_comm]

theorem V_pool (N : Numerics) [N.CenterBasic] [N.SpreadBase]
    (i : Type) [Fintype i] [DecidableEq i] {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n => N.V 0 (pool N.a n (r • (1 : QHerm i))))
      atTop (𝓝 (r ^ (N.a * Fintype.card i))) := by
  let H := r • (1 : QHerm i)
  have hp : ((bare H).submatrix inr).PD := by
    rw [bare_inr]
    exact pd_one.smul hr
  have h := N.V_tendsto_expand 0 (tendsto_const_nhds (x := bare H)) tendsto_id
  rw [N.mixedV_allSpread 0 hp, bare_inr, det_iso _ hr.le] at h
  refine h.congr fun n => ?_
  rw [Edges.join_zero_zero]
  exact (N.V_reindex 0 ((bare H).expand N.a n) (Equiv.emptySum Empty _).symm).symm

end OAI.NumberTheory.BSD.C10.Decoupling
