module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth

/-!
# Orthonormal frames and normals

Elementarily, extend a unit vector to an orthonormal frame: restrict
to the perpendicular hyperplane, then use the positive definite case
inductively. In the Lorentzian case we start with a unit timelike
vector, also respecting the time orientation when given.

Includes constructing a frame adapted to a given null vector. Nothing
here addresses *smooth* choice of frames.

For a spacelike hypersurface tangent map `A`, `c.normal A` is the unique
future unit normal. Projecting any timelike vector gives an explicit local
formula, so the normal varies smoothly with the data. This file also
collects naturality properties.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Filter _root_.Set _root_.Matrix
open scoped Topology

variable {m n : ℕ}

/-! ## Orthonormal frames -/

section Frame

lemma exists_columns_ker {p : V (m+1)} (hp : p ≠ 0) :
    ∃ A : Mat (m+1) m, Function.Injective A.mulVec ∧ Aᵀ *ᵥ p = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hp
  change p i ≠ 0 at hi
  let v (j : Fin m) : V (m+1) :=
    Pi.single (i.succAbove j) 1 - (p (i.succAbove j) / p i) • Pi.single i 1
  let A : Mat (m+1) m := of fun k j => v j k
  have hrow (k : Fin m) : A (i.succAbove k) = Pi.single k 1 := by
    funext j
    simp only [A, of_apply, v, Pi.sub_apply, Pi.smul_apply,
      Pi.single_eq_of_ne (Fin.succAbove_ne _ _), smul_zero, sub_zero]
    simp only [Pi.single_apply, Fin.succAbove_right_injective.eq_iff, eq_comm (a := k)]
  refine ⟨A, mulVec_injective_iff.mpr ?_, ?_⟩
  · intro x hx
    funext k
    have : A (i.succAbove k) ⬝ᵥ x = 0 := congrFun hx (i.succAbove k)
    rwa [hrow, single_one_dotProduct] at this
  · funext j
    change v j ⬝ᵥ p = 0
    dsimp only [v]
    rw [sub_dotProduct, smul_dotProduct, single_one_dotProduct,
        single_one_dotProduct, smul_eq_mul, div_mul_cancel₀ _ hi, sub_self]

variable {g : Mat (m+1) (m+1)} {u : V (m+1)} {A : Mat (m+1) m}

lemma exists_perp_columns (hu : bil g u u ≠ 0) :
    ∃ A : Mat (m+1) m, Function.Injective A.mulVec ∧ ∀ v, bil g u (A *ᵥ v) = 0 := by
  rw [← bil_transpose] at hu
  have hp : gᵀ *ᵥ u ≠ 0 := fun h => hu (by rw [bil, h, dotProduct_zero])
  obtain ⟨A, ha, he⟩ := exists_columns_ker hp
  exact ⟨A, ha, fun v => by rw [← bil_transpose]; exact perp_iff_zero.mpr he v⟩

private lemma prepend_block (hg : g.IsSymm) {b : Mat (m+1) (m+1)} (hb : b.IsSymm)
    (hb' : ∀ i : Fin m, b 0 i.succ = 0)
    (hu : bil g u u = b 0 0) (he : ∀ v, bil g u (A *ᵥ v) = 0)
    (ha : pull g A = sliceMetric b) :
    pull g (prependCol u A) = b := by
  have hrow (i : Fin m) : pull g (prependCol u A) 0 i.succ = b 0 i.succ := by
    rw [pull_apply, prependCol_col_zero, prependCol_col_succ, ← mulVec_single_one, he, hb']
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · rw [pull_apply, prependCol_col_zero, hu]
  · exact hrow _
  · rw [(hg.pull _).apply, hrow, hb.apply]
  · rw [pull_apply, prependCol_col_succ, prependCol_col_succ, ← pull_apply, ha, sliceMetric_apply]

lemma pull_prepend_one (hg : g.IsSymm)
    (hu : bil g u u = 1) (he : ∀ v, bil g u (A *ᵥ v) = 0) (ha : pull g A = 1) :
    pull g (prependCol u A) = 1 := by
  refine prepend_block hg (isSymm_one) (fun i => one_apply_ne (Ne.symm i.succ_ne_zero))
    (by rw [hu, one_apply_eq]) he ?_
  rw [ha]
  ext i j
  simp only [sliceMetric_apply, one_apply, Fin.succ_inj]

lemma pull_prepend_eta (hg : g.IsSymm)
    (hu : bil g u u = -1) (he : ∀ v, bil g u (A *ᵥ v) = 0) (ha : pull g A = 1) :
    pull g (prependCol u A) = eta (m+1) :=
  prepend_block hg (isSymm_eta _)
    (fun i => by rw [eta_apply, ite_eq_right (Ne.symm i.succ_ne_zero)])
    (by rw [hu, eta_zero]) he (by rw [ha, sliceMetric_eta])

protected lemma Extensions.Matrix.PosDef.exists_bil_unit [NeZero n] {g : Mat n n} (hg : g.PosDef) :
    ∃ v, bil g v v = 1 := by
  let w : V n := Pi.single 0 1
  have hw : w ≠ 0 := fun e =>
    one_ne_zero (by simpa only [w, Pi.single_eq_same, Pi.zero_apply] using congrFun e 0)
  have hp := hg.bil_pos hw
  refine ⟨(√(bil g w w))⁻¹ • w, ?_⟩
  rw [bil_smul_smul, inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']

private lemma frame_step (hg : g.PosDef) (hu : bil g u u = 1)
    (ih : ∀ g : Mat m m, g.PosDef → ∃ B : Mat m m, pull g B = 1) :
    ∃ B : Mat (m+1) (m+1), pull g B = 1 ∧ B.col 0 = u := by
  obtain ⟨A, ha, he⟩ := exists_perp_columns (hu.symm ▸ one_ne_zero)
  obtain ⟨B, hb⟩ := ih _ (hg.pull ha)
  refine ⟨prependCol u (A * B), pull_prepend_one hg.isSymm hu ?_ ?_, prependCol_col_zero ..⟩
  · intro v
    rw [← mulVec_mulVec, he]
  · rw [pull_mul, hb]

protected lemma Extensions.Matrix.PosDef.exists_frame {g : Mat n n} (hg : g.PosDef) :
    ∃ B : Mat n n, pull g B = 1 := by
  induction n with
  | zero =>
    refine ⟨1, ?_⟩
    ext i
    exact i.elim0
  | succ m ih =>
    obtain ⟨u, hu⟩ := hg.exists_bil_unit
    obtain ⟨B, hb, _⟩ := frame_step hg hu fun _ => ih
    exact ⟨B, hb⟩

protected lemma Extensions.Matrix.PosDef.exists_frame_unit [NeZero n] {g : Mat n n} (hg : g.PosDef)
    {u : V n} (hu : bil g u u = 1) :
    ∃ B : Mat n n, pull g B = 1 ∧ B.col 0 = u := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m => exact frame_step hg hu fun _ h => h.exists_frame

lemma det_ne_of_pull_one {g B : Mat n n} (hb : pull g B = 1) : B.det ≠ 0 :=
  (pull_det_ne_iff.mp (by rw [hb, det_one]; exact one_ne_zero)).2

lemma posDef_iff_exists_frame {g : Mat n n} : g.PosDef ↔ ∃ B : Mat n n, pull g B = 1 := by
  refine ⟨Matrix.PosDef.exists_frame, ?_⟩
  rintro ⟨B, hb⟩
  exact (pull_posDef_iff.mp (by rw [hb]; exact PosDef.one)).1

lemma Lorentz.exists_posDef_pull_neg (hg : Lorentz g) (hu : bil g u u < 0) :
    ∃ A : Mat (m+1) m, (pull g A).PosDef ∧ ∀ v, bil g u (A *ᵥ v) = 0 := by
  obtain ⟨A, ha, he⟩ := exists_perp_columns hu.ne
  exact ⟨A, hg.posDef_pull ha hu he, he⟩

lemma Lorentz.exists_posDef_pull (hg : Lorentz g) :
    ∃ A : Mat (m+1) m, (pull g A).PosDef :=
  let ⟨_, hu⟩ := hg.exists_neg
  let ⟨A, ha, _⟩ := hg.exists_posDef_pull_neg hu
  ⟨A, ha⟩

lemma Lorentz.exists_eta_unit [NeZero n] {g : Mat n n} (hg : Lorentz g)
    {u : V n} (hu : bil g u u = -1) :
    ∃ B : Mat n n, pull g B = eta n ∧ B.col 0 = u := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m =>
    obtain ⟨A, ha, he⟩ := hg.exists_posDef_pull_neg (hu.trans_lt (neg_lt_zero.mpr one_pos))
    obtain ⟨B, hb⟩ := ha.exists_frame
    refine ⟨prependCol u (A * B), pull_prepend_eta hg.isSymm hu ?_ ?_, prependCol_col_zero ..⟩
    · intro v
      rw [← mulVec_mulVec, he]
    · rw [pull_mul, hb]

lemma Lorentz.exists_eta {g : Mat n n} (hg : Lorentz g) :
    ∃ B : Mat n n, pull g B = eta n := by
  have := hg.neZero
  obtain ⟨_, hu⟩ := hg.exists_unit
  obtain ⟨B, hb, _⟩ := hg.exists_eta_unit hu
  exact ⟨B, hb⟩

lemma det_eta (n : ℕ) [NeZero n] : (eta n).det = -1 := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    rw [eta, det_diagonal, Fin.prod_univ_succ]
    simp only [Fin.val_eq_zero_iff, Fin.succ_ne_zero, ↓reduceIte, Finset.prod_const_one, mul_one]

lemma Lorentz.det_neg {g : Mat n n} (hg : Lorentz g) : g.det < 0 := by
  have := hg.neZero
  obtain ⟨B, hb⟩ := hg.exists_eta
  refine lt_of_not_ge fun hn => ?_
  have : 0 ≤ (pull g B).det := by rw [det_pull]; exact mul_nonneg (sq_nonneg _) hn
  rw [hb, det_eta] at this
  exact (neg_lt_zero.mpr one_pos).not_ge this

lemma lorentz_iff_exists_eta [NeZero n] {g : Mat n n} :
    Lorentz g ↔ ∃ B : Mat n n, pull g B = eta n := by
  refine ⟨Lorentz.exists_eta, ?_⟩
  rintro ⟨B, hb⟩
  exact (lorentz_pull_iff.mp (hb.symm ▸ lorentz_eta n)).1

lemma det_ne_of_pull_eta [NeZero n] {g B : Mat n n} (hb : pull g B = eta n) : B.det ≠ 0 :=
  (lorentz_pull_iff.mp (hb.symm ▸ lorentz_eta n)).2

lemma Lorentz.exists_eta_pair {g : Mat (m+2) (m+2)} (hg : Lorentz g)
    {u v : V (m+2)} (hu : bil g u u = -1) (hv : bil g v v = 1) (he : bil g u v = 0) :
    ∃ B : Mat (m+2) (m+2), pull g B = eta (m+2) ∧ B.col 0 = u ∧ B.col 1 = v := by
  obtain ⟨A, ha, hp⟩ := hg.exists_posDef_pull_neg (hu.trans_lt (neg_lt_zero.mpr one_pos))
  have hn : IsUnitNormal g A u := ⟨hg.isSymm, ha.det_ne, hu, hp⟩
  obtain ⟨w, rfl⟩ := hn.mem_range_iff.mpr he
  rw [← bil_pull] at hv
  obtain ⟨B, hb, hw⟩ := ha.exists_frame_unit hv
  refine ⟨prependCol u (A * B), pull_prepend_eta hg.isSymm hu ?_ ?_, prependCol_col_zero .., ?_⟩
  · intro z
    rw [← mulVec_mulVec, hp]
  · rw [pull_mul, hb]
  · rw [← Fin.succ_zero_eq_one, prependCol_col_succ, mat_prod_col, hw]

namespace Cone.Good

section Frames

variable [NeZero n] {c : Cone n} {u : V n}

lemma pull_minkowski (h : c.Good) {B : Mat n n}
    (hb : SmoothBranching.pull c.g B = eta n) (ht : c.time (B.col 0)) :
    c.pull B = minkowski n := by
  refine (h.pull (det_ne_of_pull_eta hb)).eq_of_time (good_minkowski n) hb ?_
    (minkowski_time_single_zero n)
  rwa [pull_time, mulVec_single_one]

lemma exists_minkowski_unit (h : c.Good) (ht : c.time u) (hu : bil c.g u u = -1) :
    ∃ B : Mat n n, B.det ≠ 0 ∧ c.pull B = minkowski n ∧ B.col 0 = u := by
  obtain ⟨B, hb, e⟩ := h.exists_eta_unit hu
  exact ⟨B, det_ne_of_pull_eta hb, h.pull_minkowski hb (e.symm ▸ ht), e⟩

lemma exists_minkowski (h : c.Good) :
    ∃ B : Mat n n, B.det ≠ 0 ∧ c.pull B = minkowski n :=
  let ⟨_, ht, hu⟩ := h.exists_time_unit
  let ⟨B, hd, hb, _⟩ := h.exists_minkowski_unit ht hu
  ⟨B, hd, hb⟩

end Frames

lemma exists_minkowski_pair {c : Cone (m+2)} (h : c.Good)
    {u v : V (m+2)} (ht : c.time u) (hu : bil c.g u u = -1)
    (hv : bil c.g v v = 1) (he : bil c.g u v = 0) :
    ∃ B : Mat (m+2) (m+2), B.det ≠ 0 ∧ c.pull B = minkowski (m+2) ∧
      B.col 0 = u ∧ B.col 1 = v := by
  obtain ⟨B, hb, eu, ev⟩ := h.exists_eta_pair hu hv he
  exact ⟨B, det_ne_of_pull_eta hb, h.pull_minkowski hb (eu.symm ▸ ht), eu, ev⟩

/-- For a nonzero future null `k`, adjusting the `k` component changes norm
affinely if `bil k v ≠ 0`. -/
lemma exists_bil_null {c : Cone n} (h : c.Good) {k : V n}
    (hk : c.causal k) (hk0 : k ≠ 0) (hn : bil c.g k k = 0) (s : ℝ) :
    ∃ u, bil c.g u u = s ∧ bil c.g k u = -1 := by
  obtain ⟨u, hu⟩ := h.exists_time
  obtain ⟨v, hv⟩ : ∃ v, bil c.g k v = -1 := by
    refine ⟨(-(bil c.g k u)⁻¹) • u, ?_⟩
    rw [bil_smul_right, neg_mul, inv_mul_cancel₀ (h.bil_causal_time hk hu hk0).ne]
  refine ⟨v + ((bil c.g v v - s) / 2) • k, ?_, ?_⟩
  · rw [bil_add_self h.isSymm, bil_smul_smul, hn, mul_zero, add_zero, bil_smul_right,
        h.bil_comm v k, hv, ← mul_assoc, mul_div_cancel₀ _ two_ne_zero, mul_neg_one,
        neg_sub, add_sub_cancel]
  · rw [bil_add_right, bil_smul_right, hn, mul_zero, hv, add_zero]

lemma exists_unit_null {c : Cone n} (h : c.Good) {k : V n}
    (hk : c.causal k) (hk0 : k ≠ 0) (hn : bil c.g k k = 0) :
    ∃ u, c.time u ∧ bil c.g u u = -1 ∧ bil c.g k u = -1 := by
  obtain ⟨u, hu, he⟩ := h.exists_bil_null hk hk0 hn (-1)
  have hs : (-1 : ℝ) < 0 := neg_lt_zero.mpr one_pos
  exact ⟨u, (h.time_iff_of_causal hk hk0).mpr ⟨hu.trans_lt hs, he.trans_lt hs⟩, hu, he⟩

variable {c : Cone (m+2)} {k : V (m+2)}

lemma exists_minkowski_null_cols (h : c.Good)
    (hk : c.causal k) (hk0 : k ≠ 0) (hn : bil c.g k k = 0) :
    ∃ B : Mat (m+2) (m+2), B.det ≠ 0 ∧ c.pull B = minkowski (m+2) ∧
      B.col 0 - B.col 1 = k := by
  obtain ⟨u, ht, hu, he⟩ := h.exists_unit_null hk hk0 hn
  rw [h.bil_comm] at he
  have hv : bil c.g (u - k) (u - k) = 1 := by
    rw [bil_sub_self h.isSymm, hu, he, hn, add_zero, mul_neg_one, sub_neg_eq_add,
        ← one_add_one_eq_two, neg_add_cancel_left]
  obtain ⟨B, hd, hb, eu, ev⟩ :=
    h.exists_minkowski_pair ht hu hv (by rw [bil_sub_right, hu, he, sub_self])
  exact ⟨B, hd, hb, by rw [eu, ev, sub_sub_cancel]⟩

lemma exists_minkowski_null (h : c.Good)
    (hk : c.causal k) (hk0 : k ≠ 0) (hn : bil c.g k k = 0) :
    ∃ B : Mat (m+2) (m+2), B.det ≠ 0 ∧ c.pull B = minkowski (m+2) ∧
      Bᵀ *ᵥ (-(c.g *ᵥ k)) = Pi.single 0 1 + Pi.single 1 1 := by
  obtain ⟨B, hd, hb, he⟩ := h.exists_minkowski_null_cols hk hk0 hn
  have hg : SmoothBranching.pull c.g B = eta (m+2) := congrArg Cone.g hb
  have hcol : (eta (m+2)).col 1 = Pi.single 1 1 := by
    funext i
    simp only [col_apply, eta_apply, Pi.single_apply]
    split
    · subst i
      rw [ite_eq_right (show (1 : Fin (m+2)) ≠ 0 from one_ne_zero)]
    · rfl
  refine ⟨B, hd, hb, ?_⟩
  rw [mulVec_neg, ← he, ← mulVec_single_one, ← mulVec_single_one, ← mulVec_sub,
      ← pull_mulVec, hg, mulVec_sub, mulVec_single_one, mulVec_single_one,
      eta_col_zero, hcol, sub_eq_add_neg, neg_add, neg_neg, neg_neg]

end Cone.Good
end Frame

/-! ## Future unit normal -/

open scoped Matrix.Norms.Elementwise _root_.ContDiff
sb_fix_matrix

namespace Cone.Good

section Projection

variable {c : Cone n} {A : Mat n m} {u v : V n}
variable (h : c.Good) (ha : (SmoothBranching.pull c.g A).PosDef)
include h ha

lemma time_projPerp (hu : c.time u) : c.time (projPerp c.g A *ᵥ u) := by
  have he := bil_projPerp_neg h.isSymm ha (h.neg hu)
  exact (h.time_iff hu).mpr ⟨he, (bil_projPerp ha.det_ne u u).symm.trans_lt he⟩

lemma causal_projPerp (hv : c.causal v) : c.causal (projPerp c.g A *ᵥ v) := by
  obtain ⟨u, hu⟩ := h.exists_time
  have hp := h.time_projPerp ha hu
  refine (h.causal_iff hp).mpr ⟨(bil_projPerp_le h.isSymm ha _).trans hv.1, ?_⟩
  rw [h.bil_comm, bil_projPerp ha.det_ne, h.bil_comm]
  exact hv.2 _ hp

lemma exists_time_perp_mat :
    ∃ u, c.time u ∧ ∀ v, bil c.g u (A *ᵥ v) = 0 :=
  let ⟨_, hu⟩ := h.exists_time
  ⟨_, h.time_projPerp ha hu, fun _ => by rw [h.bil_comm, bil_projPerp_zero ha.det_ne]⟩

end Projection

section Normal

variable {c : Cone (m+1)} {A : Mat (m+1) m} {u v p : V (m+1)}
variable (h : c.Good) (ha : (SmoothBranching.pull c.g A).PosDef)
include h ha

lemma normal_spec :
    c.time (c.normal A) ∧ bil c.g (c.normal A) (c.normal A) = -1 ∧
    Aᵀ *ᵥ (c.g *ᵥ c.normal A) = 0 := by
  apply Classical.epsilon_spec (p := fun u => c.time u ∧ bil c.g u u = -1 ∧ Aᵀ *ᵥ (c.g *ᵥ u) = 0)
  obtain ⟨u, hu⟩ := h.exists_time
  have hn := isUnitNormal_proj h.isSymm ha (h.neg hu)
  exact ⟨_, h.time_timeUnit (h.time_projPerp ha hu), hn.unit, hn.perp_zero⟩

lemma normal_time : c.time (c.normal A) := (h.normal_spec ha).1

lemma normal_unit : bil c.g (c.normal A) (c.normal A) = -1 := (h.normal_spec ha).2.1

lemma normal_perp : ∀ v, bil c.g (c.normal A) (A *ᵥ v) = 0 :=
  (perp_iff_zero' h.isSymm).mpr (h.normal_spec ha).2.2

lemma normal_isUnitNormal : IsUnitNormal c.g A (c.normal A) :=
  ⟨h.isSymm, ha.det_ne, h.normal_unit ha, h.normal_perp ha⟩

lemma normal_perp' : ∀ v, bil c.g (A *ᵥ v) (c.normal A) = 0 :=
  (h.normal_isUnitNormal ha).perp'

lemma normal_perp_col : ∀ i, bil c.g (c.normal A) (A.col i) = 0 :=
  (h.normal_isUnitNormal ha).perp_col

lemma normal_unique' (ht : c.time u) (hu : IsUnitNormal c.g A u) :
    u = c.normal A := by
  rcases (h.normal_isUnitNormal ha).eq_or_neg hu with e | rfl
  · exact e
  · exact (h.not_time_neg (h.causal_of_time (h.normal_time ha)) ht).elim

lemma normal_unique (ht : c.time u) (hu : bil c.g u u = -1)
    (hp : ∀ v, bil c.g u (A *ᵥ v) = 0) : u = c.normal A :=
  h.normal_unique' ha ht ⟨h.isSymm, ha.det_ne, hu, hp⟩

lemma normal_eq (hu : c.time u) :
    c.normal A = timeUnit c.g (projPerp c.g A *ᵥ u) :=
  (h.normal_unique' ha (h.time_timeUnit (h.time_projPerp ha hu))
    (isUnitNormal_proj h.isSymm ha (h.neg hu))).symm

lemma normal_eq_temporal (hp : c.temporal p) (he : Aᵀ *ᵥ p = 0) :
    c.normal A = timeUnit c.g (-(c.g⁻¹ *ᵥ p)) := by
  have hu := h.temporal_iff.mp hp
  refine (h.normal_unique ha (h.time_timeUnit hu) (bil_timeUnit (h.neg hu)) (fun w => ?_)).symm
  rw [timeUnit, bil_smul_left]
  apply mul_eq_zero_of_right
  rw [bil_neg_left, h.bil_raise_left, ← transpose_mulVec_dot, he, zero_dotProduct, neg_zero]

lemma projPerp_normal (v : V (m+1)) :
    projPerp c.g A *ᵥ v = -bil c.g (c.normal A) v • c.normal A :=
  (h.normal_isUnitNormal ha).projPerp_eq v

lemma normal_reverse : c.reverse.normal A = -c.normal A := by
  refine (h.reverse.normal_unique' ha ?_ (h.normal_isUnitNormal ha).neg).symm
  rw [reverse_time, neg_neg]
  exact h.normal_time ha

lemma normal_precomp {B : Mat m m} (hB : B.det ≠ 0) :
    c.normal (A * B) = c.normal A := by
  have hab : (SmoothBranching.pull c.g (A * B)).PosDef := by
    rw [SmoothBranching.pull_mul]
    exact ha.pull_of_det_ne hB
  exact (h.normal_unique' hab (h.normal_time ha) ((h.normal_isUnitNormal ha).precomp hB)).symm

omit ha in
lemma normal_pull {B : Mat (m+1) (m+1)} (hB : B.det ≠ 0)
    (ha : (SmoothBranching.pull c.g (B * A)).PosDef) :
    B *ᵥ (c.pull B).normal A = c.normal (B * A) := by
  have hb := h.pull hB
  have hab : (SmoothBranching.pull (c.pull B).g A).PosDef := by rwa [pull_g, ← SmoothBranching.pull_mul]
  exact h.normal_unique' ha (hb.normal_time hab)
    ((isUnitNormal_pull_iff hB).mp (hb.normal_isUnitNormal hab))

lemma normal_scale {r : ℝ} (hr : 0 < r) :
    (c.scale r).normal A = (√r)⁻¹ • c.normal A := by
  have ha' : (SmoothBranching.pull (c.scale r).g A).PosDef := by
    rw [scale_g, smul_pull]
    exact ha.smul hr
  refine ((h.scale hr).normal_unique ha'
    (h.time_smul (inv_pos.mpr (Real.sqrt_pos.mpr hr)) (h.normal_time ha)) ?_ (fun v => ?_)).symm
  · rw [scale_g, smul_bil, bil_smul_smul, h.normal_unit ha, inv_pow, Real.sq_sqrt hr.le,
        mul_inv_cancel_left₀ hr.ne']
  · rw [scale_g, smul_bil, bil_smul_left, h.normal_perp ha, mul_zero, mul_zero]

lemma normal_eq_of_range {B : Mat (m+1) m} (hb : (SmoothBranching.pull c.g B).PosDef)
    (he : range B.mulVec ⊆ range A.mulVec) : c.normal A = c.normal B := by
  refine h.normal_unique hb (h.normal_time ha) (h.normal_unit ha) (fun w => ?_)
  obtain ⟨v, e⟩ := he (show B *ᵥ w ∈ range B.mulVec from ⟨w, rfl⟩)
  rw [← e, h.normal_perp ha]

end Normal
end Cone.Good

lemma Sliced.normal_sliceIncl {g : Mat (m+1) (m+1)} (h : Sliced g) :
    (Cone.ofSlice g).normal (sliceIncl m) = sliceNormal g :=
  (h.good.normal_unique' h.sliceIncl_posDef h.sliceNormal_time h.isUnitNormal).symm

namespace Cone

section Adapted

variable {c : Cone (m+1)} {A : Mat (m+1) m} {u : V (m+1)}
variable (h : c.Good) (ha : (SmoothBranching.pull c.g A).PosDef) (hu : c.time u)
include h ha hu

lemma Good.prepend_det_ne : (prependCol u A).det ≠ 0 :=
  transversality_of_spacelike ha (h.neg hu).le (h.ne_zero hu)

lemma Good.sliced_prepend :
    Sliced (SmoothBranching.pull c.g (prependCol u A)) := by
  rw [sliced_iff_sliceMetric, sliceMetric_pull, prependCol_mul_sliceIncl]
  exact ⟨h.toLorentz.pull (h.prepend_det_ne ha hu), ha⟩

lemma Good.pull_prepend :
    c.pull (prependCol u A) = ofSlice (SmoothBranching.pull c.g (prependCol u A)) := by
  have hb := h.pull (h.prepend_det_ne ha hu)
  have ht : (c.pull (prependCol u A)).time (Pi.single 0 1) := by
    rwa [pull_time, mulVec_single_one, prependCol_col_zero]
  exact hb.eq_of_time (h.sliced_prepend ha hu).good rfl ht
    ⟨hb.neg ht, by rw [Pi.single_eq_same]; exact one_pos⟩

lemma Good.normal_prepend :
    prependCol u A *ᵥ sliceNormal (SmoothBranching.pull c.g (prependCol u A)) = c.normal A := by
  rw [← (h.sliced_prepend ha hu).normal_sliceIncl, ← h.pull_prepend ha hu,
      h.normal_pull (h.prepend_det_ne ha hu), prependCol_mul_sliceIncl]
  rwa [prependCol_mul_sliceIncl]

end Adapted

section Continuity
open Cone.Extensions

variable {X : Type*} {l : Filter X}
variable {C : X → Cone n} {A : X → Mat n m} {c : Cone n} {a : Mat n m}

lemma eventually_spacelike (h : Tendsto C l (𝓝 c)) (hA : Tendsto A l (𝓝 a))
    (hc : c.Good) (ha : (SmoothBranching.pull c.g a).PosDef) :
    ∀ᶠ x in l, (SmoothBranching.pull (C x).g (A x)).PosDef :=
  (h.cone_g.pull hA).eventually_posDef ha ((h.eventually_good hc).mono fun _ hx => hx.isSymm.pull _)

lemma isOpen_spacelike :
    IsOpen {z : Cone n × Mat n m | z.1.Good ∧ (SmoothBranching.pull z.1.g z.2).PosDef} := by
  refine isOpen_iff_mem_nhds.mpr fun z ⟨hc, ha⟩ => ?_
  have h := continuous_fst.tendsto z
  exact (h.eventually_good hc).and (eventually_spacelike h (continuous_snd.tendsto _) hc ha)

variable {C : X → Cone (m+1)} {A : X → Mat (m+1) m} {c : Cone (m+1)} {a : Mat (m+1) m}

lemma normal_eventually_eq (h : Tendsto C l (𝓝 c)) (hA : Tendsto A l (𝓝 a))
    (hc : c.Good) (ha : (SmoothBranching.pull c.g a).PosDef) {u : V (m+1)} (hu : c.time u) :
    (fun x => (C x).normal (A x)) =ᶠ[l]
      (fun x => timeUnit (C x).g (projPerp (C x).g (A x) *ᵥ u)) := by
  filter_upwards [h.eventually_good hc, eventually_spacelike h hA hc ha,
    h.eventually_time_const hu] with _ h ha hu
  exact h.normal_eq ha hu

protected lemma Extensions.Filter.Tendsto.cone_normal (h : Tendsto C l (𝓝 c)) (hA : Tendsto A l (𝓝 a))
    (hc : c.Good) (ha : (SmoothBranching.pull c.g a).PosDef) :
    Tendsto (fun x => (C x).normal (A x)) l (𝓝 (c.normal a)) := by
  obtain ⟨u, hu⟩ := hc.exists_time
  rw [hc.normal_eq ha hu]
  refine Tendsto.congr' (normal_eventually_eq h hA hc ha hu).symm ?_
  exact h.cone_g.timeUnit ((h.cone_g.projPerp hA ha.det_ne).matrix_mulVec tendsto_const_nhds)
    (hc.neg (hc.time_projPerp ha hu))

end Continuity

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} {x : E}
  {C : E → Cone (m+1)} {A : E → Mat (m+1) m} {k : ℕ∞ω}

lemma contDiffWithinAt_normal (h : ContinuousWithinAt C s x)
    (hg : ContDiffWithinAt ℝ k (fun x => (C x).g) s x)
    (hA : ContDiffWithinAt ℝ k A s x)
    (hc : (C x).Good) (ha : (SmoothBranching.pull (C x).g (A x)).PosDef) :
    ContDiffWithinAt ℝ k (fun x => (C x).normal (A x)) s x := by
  obtain ⟨u, hu⟩ := hc.exists_time
  refine ContDiffWithinAt.congr_of_eventuallyEq ?_
    (normal_eventually_eq h hA.continuousWithinAt hc ha hu) (hc.normal_eq ha hu)
  exact hg.timeUnit ((hg.projPerp hA ha.det_ne).matrix_mulVec contDiffWithinAt_const)
    (hc.neg (hc.time_projPerp ha hu))

lemma contDiffAt_normal (h : ContinuousAt C x)
    (hg : ContDiffAt ℝ k (fun x => (C x).g) x)
    (hA : ContDiffAt ℝ k A x)
    (hc : (C x).Good) (ha : (SmoothBranching.pull (C x).g (A x)).PosDef) :
    ContDiffAt ℝ k (fun x => (C x).normal (A x)) x :=
  contDiffWithinAt_normal h.continuousWithinAt hg hA hc ha

lemma contDiffOn_normal (h : ContinuousOn C s)
    (hg : ContDiffOn ℝ k (fun x => (C x).g) s)
    (hA : ContDiffOn ℝ k A s)
    (hc : ∀ x ∈ s, (C x).Good) (ha : ∀ x ∈ s, (SmoothBranching.pull (C x).g (A x)).PosDef) :
    ContDiffOn ℝ k (fun x => (C x).normal (A x)) s :=
  fun x hx => contDiffWithinAt_normal (h x hx) (hg x hx) (hA x hx) (hc x hx) (ha x hx)

end Smooth

end Cone

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
