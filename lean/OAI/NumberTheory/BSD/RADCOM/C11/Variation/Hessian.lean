module
public import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Bounds
public import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Residual

namespace OAI.NumberTheory.BSD.RADCOM.Variation.PairData
open scoped Quaternion RealInnerProductSpace
open ContinuousLinearMap
noncomputable section

variable {I : Type}

/-! ### Polarization of rank-one tests -/

def polar : QCol I →ₗ[ℝ] QCol I →ₗ[ℝ] HMat I where
  toFun x :=
    { toFun := fun y => (x * y.adj).herm
      map_add' := by
        intro y z
        apply HMat.ext
        simp only [QMat.adj_add, QMat.mul_add, HMat.mat_add, HMat.mat_herm, smul_add]
        exact add_add_add_comm ..
      map_smul' := by
        intro r y
        apply HMat.ext
        simp only [QMat.adj_smul, QMat.mul_smul, HMat.mat_herm, HMat.mat_smul,
          RingHom.id_apply, ← smul_add]
        exact smul_comm .. }
  map_add' x y := by
    refine LinearMap.ext fun z => HMat.ext ?_
    simp only [LinearMap.coe_mk, AddHom.coe_mk, QMat.add_mul, HMat.mat_herm, QMat.adj_add,
      LinearMap.add_apply, HMat.mat_add, smul_add]
    exact add_add_add_comm ..
  map_smul' r x := by
    refine LinearMap.ext fun z => HMat.ext ?_
    simp only [LinearMap.coe_mk, AddHom.coe_mk, QMat.smul_mul, HMat.mat_herm, QMat.adj_smul,
      LinearMap.smul_apply, HMat.mat_smul, RingHom.id_apply, ← smul_add]
    exact smul_comm ..

lemma polar_mat (x y : QCol I) :
    (polar x y).mat = (2⁻¹ : ℝ) • (x * y.adj + y * x.adj) := by
  change (x * y.adj).herm.mat = _
  simp

lemma polar_symm (x y : QCol I) : polar x y = polar y x :=
  HMat.ext (by rw [polar_mat, polar_mat, add_comm])

lemma polar_self (x : QCol I) : polar x x = x.cov := by
  apply HMat.ext
  rw [polar_mat, HMat.mat_cov, ← two_smul ℝ, inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]

lemma polar_push {J : Type} (A : QMat J I) (x y : QCol I) :
    (polar x y).push A = polar (A * x) (A * y) := by
  apply HMat.ext
  simp [polar_mat, QMat.mul_add, QMat.add_mul, QMat.mul_assoc]

lemma cov_add (x y : QCol I) :
    (x + y).cov = x.cov + y.cov + (2 : ℝ) • polar x y := by
  rw [← polar_self, map_add polar, LinearMap.add_apply, map_add, map_add,
    polar_self, polar_self, polar_symm y, two_smul]
  abel

lemma cov_sub (x y : QCol I) :
    (x - y).cov = x.cov + y.cov - (2 : ℝ) • polar x y := by
  rw [← polar_self, map_sub polar, LinearMap.sub_apply, map_sub, map_sub,
    polar_self, polar_self, polar_symm y, two_smul]
  abel

lemma polar_zero (e : QEuler I) (x z y : QCol I)
    (h : e z.cov y.cov = 0) (hb : ∃ C, ∀ t : ℝ, e (x + t • z).cov y.cov ≤ C) :
    e (polar x z) y.cov = 0 := by
  obtain ⟨C,hC⟩ := hb
  by_contra hn
  let t := (C - e x.cov y.cov + 1) / (2 * e (polar x z) y.cov)
  have ht : t * (2 * e (polar x z) y.cov) = _ :=
    div_mul_cancel₀ _ (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hn)
  specialize hC t
  rw [cov_add, map_smul, ← polar_self (t • z), map_smul, map_smul, LinearMap.smul_apply,
    polar_self] at hC
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, h] at hC
  linarith only [ht, hC]

lemma polar_abs_aux {e : QEuler I} {X Y A B : HMat I} {ε : ℝ} (hε : 0 ≤ ε)
    (hd : -(4 * ε) ≤ e X Y)
    (h₁ : e (X + (2 : ℝ) • A) (Y + (2 : ℝ) • B) ≤ 16 * ε)
    (h₂ : e (X + (2 : ℝ) • A) (Y - (2 : ℝ) • B) ≤ 16 * ε)
    (h₃ : e (X - (2 : ℝ) • A) (Y + (2 : ℝ) • B) ≤ 16 * ε)
    (h₄ : e (X - (2 : ℝ) • A) (Y - (2 : ℝ) • B) ≤ 16 * ε) :
    |e A B| ≤ 16 * ε := by
  simp only [map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply, smul_eq_mul]
    at h₁ h₂ h₃ h₄
  rw [abs_le]
  constructor
  · linarith only [hε, hd, h₂, h₃]
  · linarith only [hε, hd, h₁, h₄]

/-! ### Coordinate probes -/

def z (i : I) (a : Side) : QCol (I × Bool) :=
  QMat.single (i, a.1) () (qb a.2)

lemma norm_z (i : I) (a : Side) : ‖z i a‖ = 1 := by rw [z, QMat.norm_single, qb.norm_eq_one]

lemma cov_z (i : I) (a : Side) :
    (z i a).cov = (QMat.unitCol (i,a.1)).cov := by
  classical
  refine HMat.ext (QMat.ext fun p q => ?_)
  simp only [z, HMat.mat_cov, QMat.mul_apply_fintype, Fintype.sum_unique,
    QMat.adj_apply, QMat.single_apply, and_true, QMat.unitCol_apply]
  split <;> split <;>
    simp only [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, qb.norm_eq_one,
      one_mul, Quaternion.coe_one, star_one, star_zero, mul_zero, zero_mul]

lemma slot_z {i j : I} (h : i ≠ j) (a : Side) :
    QMat.slot Bool i * z j a = 0 := by
  classical
  exact QMat.ext fun _ _ => by simp [QMat.slot, z, QMat.single_apply, h]

variable [Fintype I]

lemma reindex_z (e : Equiv.Perm I) (i : I) (a : Side) :
    QMat.select (e.prodCongr (Equiv.refl Bool)) * z (e i) a = z i a := by
  classical
  apply QMat.ext
  rintro ⟨k,b⟩ ⟨⟩
  simp [z, QMat.single_apply]

lemma decompose (x : QCol (I × Bool)) :
    (∑ a, ∑ i, comp x a i • z i a) = x := by
  classical
  apply QMat.ext
  rintro ⟨i,b⟩ ⟨⟩
  simp only [QMat.sum_apply, QMat.smul_apply, z, QMat.single_apply, Prod.mk.injEq, and_true,
    ite_and, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Fintype.sum_prod_type_right]
  simpa [comp, QMat.coord_apply, qb.repr_apply_apply] using qb.sum_repr (x (i,b) ())

lemma cov_expansion (x : QCol (I × Bool)) :
    x.cov = ∑ a, ∑ i, ∑ b, ∑ j, (comp x a i * comp x b j) • polar (z i a) (z j b) := by
  conv_lhs => rw [← decompose x, ← polar_self]
  simp only [map_sum polar, LinearMap.sum_apply]
  simp only [map_sum, map_smul, LinearMap.smul_apply, smul_smul]
  simp only [mul_comm]

variable [Nonempty I] {β : ℝ} {P : PairData β}

def coeff (P : PairData β) (a b c d : Side) (i j k l : I) : ℝ :=
  P.diff I (polar (z i a) (z j b)) (polar (z k c) (z l d))

lemma expansion (x y : QCol (I × Bool)) :
    P.diff I x.cov y.cov = ∑ a, ∑ i, ∑ b, ∑ j, ∑ c, ∑ k, ∑ d, ∑ l,
      comp x a i * comp x b j * comp y c k * comp y d l * P.coeff a b c d i j k l := by
  rw [cov_expansion, cov_expansion]
  simp only [map_sum (P.diff I), sum_apply]
  simp only [map_sum, map_smul, smul_apply, smul_eq_mul]
  iterate 8 refine Finset.sum_congr rfl fun _ _ => ?_
  rw [mul_left_comm, ← mul_assoc, ← mul_assoc (_ * _) _ _]
  rfl

/-! ### Size -/

variable (hp : P.Laws) (hc : P.Control)
include hp

lemma z_lower (a b : Side) (i j : I) :
    -P.err ≤ P.diff I (z i a).cov (z j b).cov := by
  rw [cov_z, cov_z]
  by_cases h : i = j
  · rw [h]
    exact (abs_le.mp (hp.diagonal ..)).1
  · rw [hp.disjoint h]
    exact neg_nonpos_of_nonneg hp.err_nonneg

include hc

lemma test_upper {x y : QCol (I × Bool)} (hx : ‖x‖ ≤ 2) (hy : ‖y‖ ≤ 2) :
    P.diff I x.cov y.cov ≤ 16 * P.err := by
  have := hp.err_nonneg
  refine (hc.small x y).trans ?_
  rw [show 16 * P.err = P.err * 2 ^ 2 * 2 ^ 2 by ring]
  gcongr

lemma coeff_upper (a b c d : Side) (i j k l : I) :
    |P.coeff a b c d i j k l| ≤ 16 * P.err := by
  refine polar_abs_aux (X := (z i a).cov + (z j b).cov)
    (Y := (z k c).cov + (z l d).cov) hp.err_nonneg ?_ ?_ ?_ ?_ ?_
  · simp only [map_add, add_apply]
    linarith only [z_lower hp a c i k, z_lower hp a d i l, z_lower hp b c j k, z_lower hp b d j l]
  all_goals
    simp only [← cov_add, ← cov_sub]
    apply test_upper hp hc
  all_goals
    refine (norm_add_le _ _).trans ?_
    norm_num [norm_z]

/-! ### Support -/

omit hc

lemma symm_diff : (P.diff I).IsSymm :=
  (hp.symm I).sub (QEuler.corr_isSymm _ _)

lemma disjoint_z {i k : I} (h : i ≠ k) (a c : Side) :
    P.diff I (z i a).cov (z k c).cov = 0 := by rw [cov_z, cov_z, hp.disjoint h]

include hc

omit hp in
lemma polar_zero_z (i : I) (a : Side) (x y : QCol (I × Bool))
    (hy : QMat.slot Bool i * y = 0) (h : P.diff I (z i a).cov y.cov = 0) :
    P.diff I (polar (z i a) x) y.cov = 0 := by
  rw [polar_symm]
  exact polar_zero _ _ _ _ h (hc.stable i _ _ _ hy fun _ hj => slot_z hj _)

lemma disjoint_polar {i k : I} (h : i ≠ k) (a : Side) (x : QCol (I × Bool)) (c : Side) :
    P.diff I (polar (z i a) x) (z k c).cov = 0 :=
  polar_zero_z hc i a x _ (slot_z h _) (disjoint_z hp h _ _)

lemma support_one {i k l : I} {a c d : Side} {x : QCol (I × Bool)}
    (h : P.diff I (polar (z i a) x) (polar (z k c) (z l d)) ≠ 0) :
    i = k ∨ i = l := by
  by_contra! hn
  obtain ⟨hk,hl⟩ := hn
  have hy : QMat.slot Bool i * (z k c + z l d) = 0 := by
    rw [QMat.mul_add, slot_z hk, slot_z hl, zero_add]
  have hz : P.diff I (z i a).cov (z k c + z l d).cov = 0 := by
    rw [cov_add, map_add, map_add, map_smul, disjoint_z hp hk, disjoint_z hp hl,
      symm_diff hp, disjoint_polar hp hc hk.symm]
    simp
  have hx := polar_zero_z hc i a x _ hy hz
  rw [cov_add, map_add, map_add, map_smul, disjoint_polar hp hc hk,
    disjoint_polar hp hc hl] at hx
  exact h (by simpa using hx)

lemma support_pair {i j k l : I} {a b c d : Side}
    (h : P.diff I (polar (z i a) (z j b)) (polar (z k c) (z l d)) ≠ 0) :
    (i = k ∨ i = l) ∧ (j = k ∨ j = l) := by
  refine ⟨support_one hp hc h, ?_⟩
  rw [polar_symm] at h
  exact support_one hp hc h

lemma support (a b c d : Side) (i j k l : I)
    (h : P.coeff a b c d i j k l ≠ 0) :
    (l = j ∧ k = i) ∨ (l = i ∧ k = j) := by
  unfold coeff at h
  have h' := support_pair hp hc h
  rw [symm_diff hp] at h
  have h'' := support_pair hp hc h
  clear h
  grind

/-! ### Reindexing -/

omit hc
variable {J : Type} [Fintype J]

omit hp [Nonempty I] in
lemma select_eq_adj (e : I ≃ J) : QMat.select e = (QMat.select e.symm).adj := by
  classical
  apply QMat.ext
  intro i j
  simp only [QMat.adj_apply, QMat.select_apply, Equiv.symm_apply_eq]
  split
  · next h => simp [h]
  · next h => simp [Ne.symm h]

omit hp [Nonempty I] in
lemma diag_reindex (e : I ≃ J) :
    (P.diag I).pull (QMat.select (e.prodCongr (Equiv.refl Bool))) = P.diag J := by
  classical
  rw [select_eq_adj]
  refine HMat.ext (QMat.ext fun p q => ?_)
  simp [diag, QMat.blockDiag_apply]

public lemma diff_reindex [Nonempty J] (e : I ≃ J) :
    QEuler.pull (QMat.select (e.prodCongr (Equiv.refl Bool))) (P.diff I) = P.diff J := by
  unfold diff
  refine (map_sub (QEuler.pull _) _ _).trans ?_
  rw [hp.reindex, QEuler.pull_corr, diag_reindex]

lemma coeff_reindex (a b c d : Side) (e : Equiv.Perm I) (i j k l : I) :
    P.coeff a b c d (e i) (e j) (e k) (e l) = P.coeff a b c d i j k l := by
  unfold coeff
  conv_lhs => rw [← diff_reindex hp e]
  simp only [QEuler.pull_apply, polar_push, reindex_z]

include hc

/-- Tensor estimate (A2). -/
public theorem diff_bound (x y : QCol (I × Bool)) :
    |P.diff I x.cov y.cov| ≤ 2^18 * P.err * (mass x y + charge x y) := by
  rw [expansion]
  exact tensor_bound _ _ hp.err_nonneg _ (coeff_upper hp hc) (support hp hc) (coeff_reindex hp)

end
end OAI.NumberTheory.BSD.RADCOM.Variation.PairData
