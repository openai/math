module
public import OAI.NumberTheory.BSD.RADCOM.C09.Matrix.Repeat
public import OAI.NumberTheory.BSD.RADCOM.C09.Matrix.Leaves
import OAI.NumberTheory.BSD.RADCOM.HMat.Tactic

/-!
# Simultaneous spread limit

Pass from one pivot to many by induction. Expand all the other groups
first; both the leaf operation and its limiting Schur update are compatible
with this. Uniform bounds for cost (log budget) and coupling norms let us
iterate the estimate, first for a fixed small matrix. For local uniformity
then use equicontinuity: the trace paid to perturb the expanded argument is
controlled in the *small* dimension.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C09

open Filter
open scoped Quaternion Topology Classical


variable {J K L : Type}
variable [Finite J] [Finite K] [Finite L]
variable {G : QGroup} {a : ℕ}

namespace Foam

/-! ## Expansion and perturbation -/

def transfer (K : Type) [Finite K] (f : L → J) :
    QMat (L ⊕ K) (J ⊕ K) :=
  QMat.block (sprMap f) 0 0 1

theorem expand_sub (f : L → J) (D D' : HMat (J ⊕ K)) :
    expandMat a f D - expandMat a f D' = (D - D').push (transfer K f) := by
  unfold expandMat sprBlock transfer
  hmat

theorem expand_mono (f : L → J) :
    Monotone (expandMat (K := K) a f) := by
  intro D D' h
  rw [← sub_nonneg, expand_sub]
  exact HMat.push_nonneg (sub_nonneg.mpr h) _

theorem expand_sub_cov (f : L → J) (D : HMat (J ⊕ K))
    (x : QCol (J ⊕ K)) (t : ℝ) :
    expandMat a f (D - t • x.cov) =
      expandMat a f D - t • (transfer K f * x).cov := by
  rw [eq_sub_iff_add_eq, ← eq_sub_iff_add_eq', expand_sub, sub_sub_cancel]
  symm
  rw [HMat.smul_push]
  congr 1
  apply HMat.ext
  simp [QMat.mul_assoc]

theorem norm_sq_sprMap (f : L → J) :
    ‖sprMap f‖ ^ 2 ≤ (Nat.card J : ℝ) := by
  let := Fintype.ofFinite J
  let := Fintype.ofFinite L
  have row (l : L) : (∑ j, ‖sprMap f l j‖ ^ 2) = amplitude f (f l) ^ 2 := by
    simp [sprMap_apply, apply_ite]
  calc
    _ = ∑ l, amplitude f (f l) ^ 2 := by
      rw [QMat.norm_sq_eq_sum (QMat.rows_univ _) (QMat.cols_univ _)]
      simp_rw [row]
    _ ≤ ∑ _j : J, (1 : ℝ) := by
      rw [← Fintype.sum_fiberwise f]
      refine Finset.sum_le_sum fun j _ => ?_
      simp_rw [show ∀ l : {l // f l = j}, f l.val = j from fun l => l.2]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
      change (fiberSize f j : ℝ) * amplitude f j ^ 2 ≤ 1
      rw [amplitude, inv_pow, Real.sq_sqrt (by positivity)]
      exact mul_inv_le_one
    _ = _ := by simp [Nat.card_eq_fintype_card]

theorem norm_sq_transfer (f : L → J) :
    ‖transfer K f‖ ^ 2 ≤ (Nat.card (J ⊕ K) : ℝ) := by
  simpa [transfer, QMat.block, QMat.norm_sq_vcat, QMat.norm_sq_hcat,
    QMat.norm_sq_one, Nat.card_sum] using norm_sq_sprMap f

theorem norm_sq_transfer_mul (f : L → J) (x : QCol (J ⊕ K)) :
    ‖transfer K f * x‖ ^ 2 ≤ (Nat.card (J ⊕ K) : ℝ) * ‖x‖ ^ 2 := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (QMat.norm_mul_le ..) 2).trans
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (norm_sq_transfer f) (sq_nonneg _)

theorem tr_expand_diff (f : L → J) (D D' : HMat (J ⊕ K)) :
    (expandMat a f D - expandMat a f D').tr ≤
      ‖D - D'‖ * (Nat.card (J ⊕ K) : ℝ) := by
  rw [expand_sub]
  apply (HMat.tr_mono (HMat.push_mono _ (D-D').le_norm_smul_one)).trans
  dsimp only
  rw [HMat.smul_push, HMat.one_push, HMat.tr_smul, HMat.tr_cov]
  exact mul_le_mul_of_nonneg_left (norm_sq_transfer f) (norm_nonneg _)

def allowance (a : ℕ) (D : HMat (J ⊕ K)) : ℝ :=
  cap a (1 : HMat K) + a * (‖D - 1‖ * (Nat.card (J ⊕ K) : ℝ))

theorem cap_expand (ha : a ≠ 0) (f : L → J) (D : HMat (J ⊕ K)) :
    cap a (expandMat a f D) ≤ allowance a D := by
  have h : cap a (expandMat a f (1 : HMat (J ⊕ K))) = cap a (1 : HMat K) := by
    rw [expandMat, cap_block,
      show (1 : HMat (J ⊕ K)) = (1 : HMat J).block 0 1 by hmat]
    simp [sprBlock, cap, mul_inv_cancel_left₀ (show (a:ℝ) ≠ 0 by exact_mod_cast ha)]
  rw [allowance, ← h, cap, cap]
  have ht := tr_expand_diff (a := a) f D 1
  rw [HMat.tr_sub] at ht
  linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) a)]

/-! ## Split a group -/

def pivot (D : HMat (J ⊕ K)) (j : J) : ℝ :=
  (D.select (oneEquiv K j)).ul.diagonal ()

def wire (D : HMat (J ⊕ K)) (j : J) : QCol ({i // i ≠ j} ⊕ K) :=
  (D.select (oneEquiv K j)).ur.adj

def tailMat (D : HMat (J ⊕ K)) (j : J) : HMat ({i // i ≠ j} ⊕ K) :=
  (D.select (oneEquiv K j)).lr

def rest (D : HMat (J ⊕ K)) (j : J) : HMat ({i // i ≠ j} ⊕ K) :=
  tailMat D j - (pivot D j)⁻¹ • (wire D j).cov

theorem wire_apply (D : HMat (J ⊕ K)) (j : J) (i) :
    wire D j i () = D (oneEquiv K j (.inr i)) (.inl j) := by
  simp [wire, HMat.star_apply, oneEquiv]

theorem tailMat_apply (D : HMat (J ⊕ K)) (j : J) (i i') :
    tailMat D j i i' = D (oneEquiv K j (.inr i)) (oneEquiv K j (.inr i')) := by
  simp [tailMat]

theorem pivot_apply (D : HMat (J ⊕ K)) (j : J) :
    D (.inl j) (.inl j) = (pivot D j : ℍ) := by
  simp [pivot, oneEquiv]

theorem pivot_idle (D : HMat (J ⊕ K)) (j : J)
    (h : ∀ i, (D-1) (.inl j) i = 0) :
    pivot D j = 1 ∧ wire D j = 0 := by
  have h' (i) : D (.inl j) i = (1 : QMat (J ⊕ K) (J ⊕ K)) (.inl j) i :=
    sub_eq_zero.mp (h i)
  constructor
  · have := h' (.inl j)
    rw [pivot_apply] at this
    simpa [QMat.one_apply] using congrArg (fun q : ℍ => q.re) this
  apply QMat.ext
  intro i u
  rw [wire_apply, ← HMat.star_apply, h', QMat.one_apply, ite_eq_right]
  · simp
  rcases i with i | i <;> simp [oneEquiv]
  exact Ne.symm i.property

theorem rest_idle (D : HMat (J ⊕ K)) (j : J) (i : {i // i ≠ j})
    (h : ∀ p, (D-1) (.inl i.val) p = 0) (q) :
    (rest D j - 1) (.inl i) q = 0 := by
  have h' (p) : D (.inl i.val) p = (1 : QMat (J ⊕ K) (J ⊕ K)) (.inl i.val) p :=
    sub_eq_zero.mp (h p)
  rcases q with q|q <;>
    simp [rest, QMat.col_mul_row_apply, wire_apply, tailMat_apply, oneEquiv, h',
      QMat.one_apply, i.property, Subtype.ext_iff]

theorem transfer_mul (f : L → J) (x : QCol (J ⊕ K)) :
    transfer K f * x = (sprMap f * x.top).vcat x.bot := by
  unfold transfer; hmat

omit [Finite J] [Finite L] in
theorem amp_cut (f : L → J) (j : J) (i) :
    amplitude (cutFiber f j) i = amplitude f i.val := by
  simp [amplitude]

omit [Finite J] in
theorem leaf_fiber (f : L → J) (j : J) (l) :
    leaf {l // f l = j} (fiberSize f j : ℝ)⁻¹ l () = (amplitude f j : ℍ) := by
  simp [leaf, amplitude, Real.sqrt_inv, ← Quaternion.coe_mul_eq_smul]

private theorem split_lr (f : L → J) (D : HMat (J ⊕ K)) (j : J) :
    ((expandMat a f D).select (fiberEquiv K f j)).lr =
      expandMat a (cutFiber f j) (tailMat D j) := by
  apply HMat.ext_apply
  rintro (_|_) (_|_) <;>
    simp [fiberEquiv, expandMat_inl_inl, expandMat_inl_inr, expandMat_inr_inl,
      expandMat_inr_inr, QMat.one_apply, tailMat_apply, oneEquiv, amp_cut, Subtype.ext_iff]

private theorem split_ur (f : L → J) (D : HMat (J ⊕ K)) (j : J) :
    ((expandMat a f D).select (fiberEquiv K f j)).ur.adj =
      (transfer K (cutFiber f j) * wire D j) *
        (leaf {l // f l = j} (fiberSize f j : ℝ)⁻¹).adj := by
  apply QMat.ext
  rintro (i|k) l
  · have h : l.val ≠ i.val := fun e => i.property (e ▸ l.property)
    simp [fiberEquiv, HMat.star_apply, expandMat_inl_inl, l.property, transfer_mul,
      QMat.col_mul_row_apply, sprMap_mul_apply, leaf_fiber, wire_apply, oneEquiv,
      amp_cut, QMat.one_apply, Ne.symm i.property, h]
    rw [Quaternion.mul_coe_eq_smul, smul_smul, mul_comm]
  · simp [fiberEquiv, HMat.star_apply, expandMat_inr_inl, l.property, transfer_mul,
      QMat.col_mul_row_apply, leaf_fiber, wire_apply, oneEquiv]
    rw [Quaternion.mul_coe_eq_smul]

private theorem split_ul (f : L → J) (D : HMat (J ⊕ K)) (j : J) :
    ((expandMat a f D).select (fiberEquiv K f j)).ul =
      (a : ℝ)⁻¹ • 1 + (pivot D j - 1) •
        (leaf {l // f l = j} (fiberSize f j : ℝ)⁻¹).cov := by
  apply HMat.ext_apply
  intro l l'
  simp [fiberEquiv, expandMat_inl_inl, l.property, l'.property, QMat.one_apply,
    Subtype.ext_iff, pivot_apply, QMat.col_mul_row_apply, leaf_fiber]
  rw [← Quaternion.coe_mul_eq_smul, ← Quaternion.mul_coe_eq_smul]
  simp

theorem split (f : L → J) (D : HMat (J ⊕ K)) (j : J) :
    ((expandMat a f D).select (fiberEquiv K f j)).select (Equiv.sumComm ..) =
      foam a (expandMat a (cutFiber f j) (tailMat D j))
        (transfer K (cutFiber f j) * wire D j)
        (leaf {l // f l = j} (fiberSize f j : ℝ)⁻¹) (pivot D j - 1) := by
  rw [← HMat.block_parts ((expandMat a f D).select _), HMat.select_sumComm_block,
    split_lr, split_ul, split_ur]
  rfl

end Foam

namespace Sky

open Foam

variable (S : Sky G a) [S.CenterLaw]

private theorem spread_rest (B : Edges K Packet) (D : HMat (J ⊕ K)) (j : J) :
    S.spreadVol B D =
      max (pivot D j) 0 ^ a * S.spreadVol B (rest D j) := by
  have e : (D.select (oneEquiv K j)).ul = .scalar (pivot D j) :=
    (HMat.scalar_diagonal _ _).symm
  rw [S.spreadVol_one B D j, e, HMat.detP_scalar]
  by_cases h : pivot D j = 0
  · simp [h, zero_pow (Basic.pos' S).ne']
  rw [HMat.reduce, HMat.schur, e, HMat.inv_scalar_of_ne_zero h, HMat.scalar_pull,
    rest, wire, QMat.cov_adj, tailMat]

private theorem expand_rest (D : HMat (J ⊕ K)) (j : J)
    {ε : ℝ} (he : 0 < ε) :
    ∃ m, ∀ (B : Edges K Packet) {L : Type} [Finite L] (f : L → J),
      ((∀ i, (D-1) (.inl j) i = 0) ∨ m ≤ fiberSize f j) →
      dist (S.center (Edges.block 0 B 0) (expandMat a f D))
        (max (pivot D j) 0 ^ a *
          S.center (Edges.block 0 B 0) (expandMat a (cutFiber f j) (rest D j))) < ε := by
  obtain ⟨m, hm⟩ := S.leaves (allowance a (tailMat D j))
    (Nat.card ({i // i ≠ j} ⊕ K) * ‖wire D j‖ ^ 2) (pivot D j) he
  refine ⟨m, ?_⟩
  intro B L _ f h
  rw [S.center_fiber _ _ f j]
  have e := S.center_congr (B := Edges.block 0 (Edges.block 0 B 0) 0)
    (B' := (Edges.block 0 B 0).block 0 0)
    (Equiv.sumComm ..) (by
      apply Edges.ext; rintro (_|_) (_|_) <;> simp)
    (Foam.split (a := a) f D j)
  rw [e, rest, expand_sub_cov]
  refine hm _ _ _ ?_ (cap_expand (Basic.pos' S).ne' _ _) (norm_sq_transfer_mul _ _)
  rcases h with h | h
  · obtain ⟨h1, h0⟩ := pivot_idle D j h
    exact .inl ⟨h1, by rw [h0]; simp⟩
  exact .inr h

private theorem pointwise_expand (D : HMat (J ⊕ K)) {ε : ℝ} (he : 0 < ε) :
    ∃ m, ∀ (B : Edges K Packet) {L : Type} [Finite L] (f : L → J),
      (∀ j, (∀ i, (D-1) (.inl j) i = 0) ∨ m ≤ fiberSize f j) →
      dist (S.center (Edges.block 0 B 0) (expandMat a f D))
        (S.spreadVol B D) < ε := by
  induction hcard : Nat.card J generalizing J ε with
  | zero =>
    have : IsEmpty J := Finite.card_eq_zero_iff.mp hcard
    refine ⟨0, ?_⟩
    intro B L _ f _
    have : IsEmpty L := Function.isEmpty f
    rwa [S.center_split_empty, lr_expandMat, S.spreadVol_empty, dist_self]
  | succ n ih =>
    obtain ⟨j⟩ : Nonempty J := Finite.card_pos_iff.mp (by omega)
    have hc : Nat.card {i // i ≠ j} = n := by have := card_cut j; omega
    let c := max (pivot D j) 0 ^ a
    have hc0 : 0 ≤ c := pow_nonneg (le_max_right ..) _
    obtain ⟨m1, h1⟩ := S.expand_rest D j (half_pos he)
    obtain ⟨m2, h2⟩ := ih (rest D j) (show 0 < ε/2/(c+1) by positivity) hc
    refine ⟨max m1 m2, ?_⟩
    intro B L _ f hf
    specialize h1 B f ((hf j).imp_right ((le_max_left ..).trans))
    specialize h2 B (cutFiber f j) (fun i => (hf i.val).imp (rest_idle D j i)
      (by rw [fiberSize_cutFiber]; exact (le_max_right ..).trans))
    rw [S.spread_rest B D j]
    apply lt_of_le_of_lt (dist_triangle _ _ _)
    rw [← add_halves ε]
    refine add_lt_add h1 ?_
    rw [Real.dist_eq, ← mul_sub, abs_mul, ← Real.dist_eq, abs_of_nonneg hc0]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (show c ≤ c+1 from le_add_of_nonneg_right zero_le_one) dist_nonneg) ?_
    exact (lt_div_iff₀' (by positivity)).mp h2

private def expandCost (a : ℕ) (D : HMat (J ⊕ K)) : ℝ :=
  Real.exp 1 * a * Nat.card (J ⊕ K) * Real.exp (allowance a D)

private theorem diff_expand (D D' : HMat (J ⊕ K))
    (f : L → J) (B : Edges (L ⊕ K) Packet) :
    S.center B (expandMat a f D) - S.center B (expandMat a f D') ≤
      expandCost a D * ‖D - D'‖ := by
  let X := ‖D - D'‖ • (1 : HMat (J ⊕ K))
  have h : D - X ≤ D' := sub_le_iff_le_add.mpr (D.le_add_norm D')
  have h' : D - X ≤ D := sub_le_self _ (smul_nonneg (norm_nonneg _) zero_le_one)
  apply (sub_le_sub_left (S.center_mono B (expand_mono f h)) _).trans
  apply (S.center_sub_le B (expand_mono f h')).trans
  rw [expand_sub, sub_sub_cancel]
  unfold X
  rw [HMat.smul_push, HMat.one_push, HMat.tr_smul, HMat.tr_cov]
  apply (mul_le_mul_of_nonneg_left
    (budget_le (cap_expand (Basic.pos' S).ne' f D)) (by positivity)).trans
  calc
    _ ≤ Real.exp 1 * a * (‖D - D'‖ * Nat.card (J ⊕ K)) *
        Real.exp (allowance a D) := by gcongr; exact norm_sq_transfer f
    _ = _ := by unfold expandCost; ring

theorem locally_expand (D : HMat (J ⊕ K)) {ε : ℝ} (he : 0 < ε) :
    ∃ m, ∀ᶠ D' in 𝓝 D, ∀ (B : Edges K Packet) {L : Type} [Finite L] (f : L → J),
      (∀ j, (∀ i, (D-1) (.inl j) i = 0) ∨ m ≤ fiberSize f j) →
      dist (S.center (Edges.block 0 B 0) (expandMat a f D')) (S.spreadVol B D) < ε := by
  obtain ⟨m, hm⟩ := S.pointwise_expand D (half_pos he)
  have h1 : Continuous (fun X => expandCost a X * ‖X - D‖) := by
    unfold expandCost allowance; fun_prop
  have h2 : Continuous (fun X => expandCost a D * ‖D - X‖) := by fun_prop
  have h0 : expandCost a D * ‖D - D‖ < ε/2 := by simpa using half_pos he
  refine ⟨m, ?_⟩
  filter_upwards [h1.continuousAt.eventually (gt_mem_nhds h0),
    h2.continuousAt.eventually (gt_mem_nhds h0)] with D' h h'
  intro B L _ f hf
  apply lt_of_le_of_lt (dist_triangle _ _ _)
  rw [← add_halves ε]
  refine add_lt_add ?_ (hm B f hf)
  rw [Real.dist_eq, abs_sub_lt_iff]
  exact ⟨(S.diff_expand D' D f _).trans_lt h, (S.diff_expand D D' f _).trans_lt h'⟩

end Sky

end OAI.NumberTheory.BSD.RADCOM.C09
