module

public import OAI.MathematicalPhysics.NewtonianGravity.Triple.TripleSystem
import OAI.MathematicalPhysics.NewtonianGravity.JacobiBasic
import OAI.MathematicalPhysics.NewtonianGravity.NBodyNC
import OAI.MathematicalPhysics.NewtonianGravity.NBodyBasic
import OAI.MathematicalPhysics.NewtonianGravity.NC.Elementary
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector

/-!
# Remote triple: gaps and potentials

Exterior potential with the monopole term removed (dipole zero exactly);
formula at compactification parameter zero. This is useful for local analytic estimates
on the tide with size factors. See `RemoteSystem` for the dynamics.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity

open scoped FastNormed FastBox FastBoxCLM FastCoord

open NC
open scoped RealInnerProductSpace

variable {d d' : ℕ} {σ : ℝ} {x y : V d}

/-! ### Second remainder -/

lemma inv_norm_add_smul (hx : x ≠ 0) (hne : x + σ • y ≠ 0) :
    ‖x + σ • y‖⁻¹ = ‖x‖⁻¹ - σ * ⟪x, y⟫ / ‖x‖ ^ 3 + σ ^ 2 * invNormRem σ x y := by
  have hs : ‖x + σ • y‖ ^ 2 = ‖x‖ ^ 2 + σ * (2 * ⟪x, y⟫ + σ * ⟪y, y⟫) := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    vector
  have h1 := norm_pos_iff.mpr hx
  have h2 := norm_pos_iff.mpr hne
  unfold invNormRem
  vector [hs, h1, h2, add_pos h2 h1]

lemma invNormRem_zero (x y : V d) :
    invNormRem 0 x y = (3 * ⟪x, y⟫ ^ 2 / ‖x‖ ^ 2 - ‖y‖ ^ 2) / (2 * ‖x‖ ^ 3) := by
  simp only [invNormRem, zero_smul, add_zero, real_inner_self_eq_norm_sq]
  rw [← two_mul ‖x‖]
  vector

lemma invNormRem_map {R : V d →L[ℝ] V d'} (hR : ∀ v, ‖R v‖ = ‖v‖)
    (σ : ℝ) (x y : V d) :
    invNormRem σ (R x) (R y) = invNormRem σ x y := by
  have hi : ∀ x y, ⟪R x, R y⟫ = ⟪x, y⟫ :=
    LinearIsometry.inner_map_map ⟨R.toLinearMap, hR⟩
  simp only [invNormRem, ← map_smul, ← map_add, hR, hi]

lemma ncAt_invNormRem (hx : x ≠ 0) (hne : x + σ • y ≠ 0) :
    NCAt (fun p : ℝ × V d × V d => invNormRem p.1 p.2.1 p.2.2) (σ, x, y) := by
  have h₁ := norm_pos_iff.mpr hx
  have h₂ := norm_pos_iff.mpr hne
  have hs := add_pos h₂ h₁
  unfold invNormRem
  nc [(mul_pos (mul_pos (pow_pos h₁ 3) h₂) (pow_pos hs 2)).ne',
      (mul_pos (mul_pos h₁ h₂) hs).ne']

namespace Triple.Split

variable (s : Split)

section
variable (m : M)

/-! ### Elementary formulas -/

private lemma offset_eq_writeQ (y : V d) :
    s.offset m y = s.writeQ m (0, y) := by
  simp only [writeQ_apply, map_zero, zero_add]
  rfl

lemma mem_outerDom {q : Q d} :
    q ∈ s.outerDom m σ ↔ s.gap m σ q s.a ≠ 0 ∧ s.gap m σ q s.b ≠ 0 := Iff.rfl

lemma offset_a (y : V d) :
    s.offset m y s.a = (-Real.sqrt (s.yMode.red m) / m s.a) • y := by
  simp only [offset_eq_writeQ, writeQ_a, smul_zero, zero_add]

lemma offset_b (y : V d) :
    s.offset m y s.b = (Real.sqrt (s.yMode.red m) / m s.b) • y := by
  simp only [offset_eq_writeQ, writeQ_b, smul_zero, zero_add]

lemma offset_c (y : V d) : s.offset m y s.c = 0 := by
  simp only [offset_eq_writeQ, writeQ_c, smul_zero]

lemma norm_outerDelta (x : V d) :
    ‖s.outerDelta m x‖ = ‖x‖ / Real.sqrt (s.xMode.red m) := by
  rw [outerDelta, norm_smul, Real.norm_eq_abs, abs_div, abs_sign,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  vector

lemma gap_zero (q : Q d) (i : Fin 3) :
    s.gap m 0 q i = s.outerDelta m q.1 := by
  rw [gap, zero_smul, sub_zero]

lemma isOpen_outerDom (σ : ℝ) (d : ℕ) : IsOpen (s.outerDom m σ (d := d)) := by
  have h (i) : Continuous (fun q : Q d => s.gap m σ q i) := by
    simp only [gap, outerDelta, offset, Mode.write_apply]
    fun_prop
  exact (isOpen_ne_fun (h _) continuous_const).inter (isOpen_ne_fun (h _) continuous_const)

lemma remotePos_apply (σ : ℝ) (q : Q d) :
    s.remotePos m σ q = s.writeQ m (q.1, σ • q.2) := rfl

lemma remotePos_scaled (σ : ℝ) (q : Q d) :
    s.remotePos m σ (σ • q.1, q.2) = σ • s.writeQ m q := by
  rw [remotePos_apply, ← map_smul]
  rfl

variable {R : V d →L[ℝ] V d'}

lemma outerDelta_map (x : V d) :
    s.outerDelta m (R x) = R (s.outerDelta m x) := by
  simp only [outerDelta, map_smul]

lemma offset_map (y : V d) (i : Fin 3) :
    s.offset m (R y) i = R (s.offset m y i) := s.yMode.write_map m R y i

lemma gap_mapQ (σ : ℝ) (q : Q d) (i : Fin 3) :
    s.gap m σ (mapQ R q) i = R (s.gap m σ q i) := by
  simp only [gap, mapQ_apply, outerDelta_map, offset_map, map_sub, map_smul]

variable (hR : ∀ v, ‖R v‖ = ‖v‖)
include hR

lemma outerU_mapQ (σ : ℝ) (q : Q d) :
    s.outerU m σ (mapQ R q) = s.outerU m σ q := by
  simp only [outerU, gap_mapQ, hR]

lemma mapQ_mem_outerDom {q : Q d} :
    mapQ R q ∈ s.outerDom m σ ↔ q ∈ s.outerDom m σ := by
  have h (v) : R v ≠ 0 ↔ v ≠ 0 := by rw [← norm_ne_zero_iff, hR, norm_ne_zero_iff]
  simp only [mem_outerDom, gap_mapQ, h]

lemma outerRem_mapQ (σ : ℝ) (q : Q d) :
    s.outerRem m σ (mapQ R q) = s.outerRem m σ q := by
  simp only [outerRem, mapQ_apply, outerDelta_map, offset_map, ← map_neg, invNormRem_map hR]

end

/-! ### Gaps, domains and potential formulas -/

private abbrev OuterPair (t : Split) (i : Fin 3) : Prop :=
  (t.a = i ∧ t.b = s.c) ∨ (t.b = i ∧ t.a = s.c)

private lemma outerPairs :
    ∃ t u, s.OuterPair t s.a ∧ s.OuterPair u s.b ∧ t ≠ u ∧ Finset.univ.erase s = {t, u} := by
  revert s; decide

variable {m : M} (hm : m.Pos) {q : Q d}
include hm

lemma dipole (y : V d) :
    m s.a • s.offset m y s.a + m s.b • s.offset m y s.b = 0 := by
  rw [offset_a, offset_b]
  vector [hm s.a, hm s.b]

lemma gap_eq (σ : ℝ) (q : Q d) {i : Fin 3} (hi : i ≠ s.c) :
    s.gap m σ q i = s.remotePos m σ q s.c - s.remotePos m σ q i := by
  have hab := add_pos (hm s.a) (hm s.b)
  have hr := s.xMode_red_pos hm
  have hs : s.sign / Real.sqrt (s.xMode.red m) =
      s.sign * Real.sqrt (s.xMode.red m) / m s.c -
      -s.sign * Real.sqrt (s.xMode.red m) / (m s.a + m s.b) := by
    vector [Real.sq_sqrt hr.le, s.xMode_red m, s.total_eq m,
      hab, hm s.c, hm.total_pos]
  rw [gap, outerDelta, hs, remotePos_apply, writeQ_c]
  rcases (s.labels i) with rfl | rfl | rfl
  · rw [offset_a, writeQ_a]; vector
  · rw [offset_b, writeQ_b]; vector
  · exact (hi rfl).elim

lemma cm_remotePos (σ : ℝ) (q : Q d) :
    m.cm (s.remotePos m σ q) = 0 := s.cm_writeQ hm _

private lemma norm_gap {t : Split} {i : Fin 3} (ht : s.OuterPair t i) (hi : i ≠ s.c) :
    ‖(s.changeQ t m (q.1, σ • q.2)).2‖ =
      Real.sqrt (t.yMode.red m) * ‖s.gap m σ q i‖ := by
  rw [changeQ_apply, readQ_snd _ hm, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    s.gap_eq hm _ _ hi, remotePos_apply]
  rcases ht with ⟨ha, hb⟩ | ⟨hb, ha⟩
  · rw [ha, hb]
  · rw [ha, hb, norm_sub_rev]

lemma outerDelta_ne : s.outerDelta m x ≠ 0 ↔ x ≠ 0 := by
  have h := (Real.sqrt_pos_of_pos (s.xMode_red_pos hm)).ne'
  rw [← norm_ne_zero_iff, norm_outerDelta]
  simp [h]

lemma mem_outerDom_iff :
    q ∈ s.outerDom m σ ↔ ∀ t, t ≠ s → (s.changeQ t m (q.1, σ • q.2)).2 ≠ 0 := by
  have h {t : Split} {i : Fin 3} (ht : s.OuterPair t i) (hi : i ≠ s.c) :
      (s.changeQ t m (q.1, σ • q.2)).2 ≠ 0 ↔ s.gap m σ q i ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_gap _ hm ht hi, mul_ne_zero_iff, norm_ne_zero_iff,
      and_iff_right (Real.sqrt_pos_of_pos (t.yMode_red_pos hm)).ne']
  obtain ⟨t, u, ht, hu, -, he⟩ := s.outerPairs
  have hne (v) : v ≠ s ↔ v ∈ Finset.univ.erase s := by simp
  simp only [hne, he, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq,
    h ht s.a_ne_c, h hu s.b_ne_c, mem_outerDom]

lemma mem_outerDom_zero : q ∈ s.outerDom m 0 ↔ q.1 ≠ 0 := by
  simp only [mem_outerDom, gap_zero, outerDelta_ne _ hm, and_self]

lemma changeQ_snd_ne_zero {t : Split} (ht : t ≠ s) (hx : x ≠ 0) :
    (s.changeQ t m (x, 0)).2 ≠ 0 := by
  have h : (x, 0) ∈ s.outerDom m 0 := (s.mem_outerDom_zero hm).mpr hx
  simpa only [zero_smul] using (s.mem_outerDom_iff hm).mp h t ht

lemma scaled_mem_outerDom (hσ : σ ≠ 0) :
    (σ • q.1, q.2) ∈ s.outerDom m σ ↔ ∀ t, t ≠ s → (s.changeQ t m q).2 ≠ 0 := by
  have e : (σ • q.1, σ • q.2) = σ • q := rfl
  rw [s.mem_outerDom_iff hm]
  simp only [e, map_smul, Prod.smul_snd, smul_ne_zero_iff, and_iff_right hσ]

lemma outerU_eq (σ : ℝ) (q : Q d) :
    s.outerU m σ q =
      ∑ t ∈ Finset.univ.erase s, t.k m / ‖(s.changeQ t m (q.1, σ • q.2)).2‖ := by
  have h {t : Split} {i : Fin 3} (ht : s.OuterPair t i) (hi : i ≠ s.c) :
      t.k m / ‖(s.changeQ t m (q.1, σ • q.2)).2‖ =
        m i * m s.c / ‖s.gap m σ q i‖ := by
    have h₁ : m t.a * m t.b = m i * m s.c := by
      rcases ht with ⟨ha, hb⟩ | ⟨hb, ha⟩
      · rw [ha, hb]
      · rw [ha, hb, mul_comm]
    rw [norm_gap _ hm ht hi, k, h₁]
    vector [Real.sqrt_pos_of_pos (t.yMode_red_pos hm)]
  obtain ⟨t, u, ht, hu, hne, he⟩ := s.outerPairs
  rw [he, Finset.sum_pair hne, h ht s.a_ne_c, h hu s.b_ne_c, outerU]

lemma U_eq_outerU (hσ : 0 < σ) (q : Q d) :
    s.U m q = s.k m / ‖q.2‖ + σ * s.outerU m σ (σ • q.1, q.2) := by
  rw [U, ← Finset.add_sum_erase _ _ (Finset.mem_univ s),
    s.changeQ_self hm, outerU_eq _ hm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  change _ = σ * (t.k m / ‖(s.changeQ t m (σ • q)).2‖)
  rw [map_smul, Prod.smul_snd, norm_smul, Real.norm_of_nonneg hσ.le]
  vector [hσ]

set_option linter.unusedSectionVars false in
lemma outerU_zero (q : Q d) : s.outerU m 0 q = s.kappa m / ‖q.1‖ := by
  rw [outerU, gap_zero, gap_zero, norm_outerDelta, kappa]
  vector

/-! ### Tidal expansion -/

lemma outerU_expansion (hx : q.1 ≠ 0) (hq : q ∈ s.outerDom m σ) :
    s.outerU m σ q = s.kappa m / ‖q.1‖ + σ ^ 2 * s.outerRem m σ q := by
  rw [← s.outerU_zero hm]
  have hd := (s.outerDelta_ne hm).mpr hx
  have h₂ := congrArg (fun v => ⟪s.outerDelta m q.1, v⟫) (s.dipole hm q.2)
  rw [outerU, div_eq_mul_inv, div_eq_mul_inv (m s.b * _),
    outerU, gap_zero, gap_zero, outerRem]
  simp only [mem_outerDom, gap, sub_eq_add_neg, ← smul_neg] at hq ⊢
  rw [inv_norm_add_smul hd hq.1, inv_norm_add_smul hd hq.2]
  vector [h₂]

lemma tide_expansion (hσ : 0 < σ) (hx : q.1 ≠ 0) (hq : q ∈ s.outerDom m σ) :
    s.tide m (σ⁻¹ • q.1, q.2) = -(σ ^ 3 * s.outerRem m σ q) := by
  let z : Pt d := ((σ⁻¹ • q.1, q.2), 0)
  have h := s.H_eq hm z
  rw [H, s.U_eq_outerU hm hσ] at h
  simp only [z, smul_inv_smul₀ hσ.ne', norm_smul, norm_inv, Real.norm_of_nonneg hσ.le] at h
  rw [s.outerU_expansion hm hx hq] at h
  vector [h]

omit hm in
private lemma outerRem_smul (a : ℝ) (y : V d) :
    invNormRem 0 (s.outerDelta m x) (a • y) =
      Real.sqrt (s.xMode.red m) ^ 3 * a ^ 2 * invNormRem 0 x y := by
  rw [invNormRem_zero, invNormRem_zero, norm_outerDelta, outerDelta, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs]
  vector [s.sign_sq]

lemma outerRem_zero (q : Q d) :
    s.outerRem m 0 q =
      (m s.c * Real.sqrt (s.xMode.red m) ^ 3) *
      ((3 * ⟪q.1, q.2⟫ ^ 2 / ‖q.1‖ ^ 2 - ‖q.2‖ ^ 2) / (2 * ‖q.1‖ ^ 3)) := by
  rw [outerRem, offset_a, offset_b, ← neg_smul, ← neg_smul,
    s.outerRem_smul, s.outerRem_smul, ← invNormRem_zero]
  vector [Real.sq_sqrt (s.yMode_red_pos hm).le, s.yMode_red m,
    hm s.a, hm s.b, add_pos (hm s.a) (hm s.b)]

/-! ### Analyticity and NC -/

lemma ncAt_outerDelta (x : V d) :
    NCAt (fun p : M × V d => s.outerDelta p.1 p.2) (m, x) := by
  have hs : NCConst s.sign := by cases s <;> simp only [sign] <;> nc
  unfold outerDelta
  have h := s.xMode_red_pos hm
  nc [s.xMode.ncAt_red hm, h.ne', (Real.sqrt_pos_of_pos h).ne']

lemma ncAt_offset (y : V d) :
    NCAt (fun p : M × V d => s.offset p.1 p.2) (m, y) := by
  unfold offset
  nc [s.yMode.ncAt_write hm d]

private lemma ncAt_gap_left (σ : ℝ) (q : Q d) :
    NCAt (fun p : M × ℝ × Q d => s.outerDelta p.1 p.2.2.1) (m, σ, q) :=
  (s.ncAt_outerDelta hm q.1).fun_comp (x := (m, σ, q)) (f := fun p => (p.1, p.2.2.1)) (by nc)

private lemma ncAt_gap_right (σ : ℝ) (q : Q d) :
    NCAt (fun p : M × ℝ × Q d => s.offset p.1 p.2.2.2) (m, σ, q) :=
  (s.ncAt_offset hm q.2).fun_comp (x := (m, σ, q)) (f := fun p => (p.1, p.2.2.2)) (by nc)

lemma ncAt_gap (σ : ℝ) (q : Q d) :
    NCAt (fun p : M × ℝ × Q d => s.gap p.1 p.2.1 p.2.2) (m, σ, q) := by
  apply NCAt.pi; intro i
  unfold gap
  nc [s.ncAt_gap_left hm σ q, s.ncAt_gap_right hm σ q]

lemma ncAt_outerU (hq : q ∈ s.outerDom m σ) :
    NCAt (fun p : M × ℝ × Q d => s.outerU p.1 p.2.1 p.2.2) (m, σ, q) := by
  unfold outerU
  nc [s.ncAt_gap hm σ q, hq.1, hq.2,
      norm_ne_zero_iff.mpr hq.1, norm_ne_zero_iff.mpr hq.2]

lemma ncAt_outerRem (hx : q.1 ≠ 0) (hq : q ∈ s.outerDom m σ) :
    NCAt (fun p : M × ℝ × Q d => s.outerRem p.1 p.2.1 p.2.2) (m, σ, q) := by
  have h {i} (hi : s.gap m σ q i ≠ 0) := (ncAt_invNormRem ((s.outerDelta_ne hm).mpr hx)
    (by simpa only [gap, smul_neg, ← sub_eq_add_neg] using hi)).fun_comp
      (x := (m, σ, q)) (f := fun p => (p.2.1, s.outerDelta p.1 p.2.2.1, -s.offset p.1 p.2.2.2 i))
      (by nc [s.ncAt_gap_left hm σ q, s.ncAt_gap_right hm σ q])
  unfold outerRem
  nc [h hq.1, h hq.2]

lemma ncAt_remotePos (σ : ℝ) (d : ℕ) :
    NCAt (fun p : M × ℝ => s.remotePos p.1 p.2 (d := d)) (m, σ) := by
  unfold remotePos
  nc [s.ncAt_writeQ hm d]

omit hm

lemma isOpen_outerDom_joint (d : ℕ) :
    IsOpen {p : M × ℝ × Q d | p.1.Pos ∧ p.2.2 ∈ s.outerDom p.1 p.2.1} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨m, σ, q⟩ ⟨hm, hq⟩
  have h := continuousAt_pi.mp (s.ncAt_gap hm σ q).analyticAt.continuousAt
  exact (continuousAt_fst.eventually (Mass.isOpen_pos.eventually_mem hm)).and
    (((h s.a).eventually_ne hq.1).and ((h s.b).eventually_ne hq.2))

end Triple.Split
end OAI.MathematicalPhysics.NewtonianGravity
