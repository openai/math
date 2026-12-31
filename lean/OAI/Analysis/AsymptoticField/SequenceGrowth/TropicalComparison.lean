module

public import OAI.Analysis.AsymptoticField.Growth
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Realizing growth comparisons by tropical comparisons

This file is an implementation aid for inequalities. We turn statements
about orders of magnitude (with different conventions on allowed losses)
into ordinary inequalities. The encoding respects products, powers and
`max`. In the usual situation where constant factors are swallowed by
losses, the triangle inequality becomes the ultrametric inequality. All
relations between the encoded values hold eventually along the fixed
ultrafilter.

Construction: use log base `n`. Allowed additive losses form a negative cone
on the vector space of sequences, e.g., "at most infinitesimal". Quotient
out its intersection with the opposite cone, by a **linear** projection.
On the image of the projection, the cone agrees with ordinary nonpositivity
along the ultrafilter, by convexity (downward closure). Exponentiate
back (base e). Because the projection can be chosen to fix constant
sequences if they don't vanish in the quotient, our encoding sends
`scalePower a` to `exp a` in this case.
-/

namespace OAI.Analysis.AsymptoticField

public noncomputable section

namespace SequenceGrowth

/-- A cone specifying allowed losses on the log-to-base-n scale. -/
structure LossCone where
  /-- Allowed additive losses. Think of this as a negative cone, possibly
  containing some positive elements (e.g., infinitesimals). -/
  ok : RepresentativeSequence ℝ → Prop
  zero : ok 0
  mono : ∀ {x y}, (Ev i, x i ≤ y i) → ok y → ok x
  add : ∀ {x y}, ok x → ok y → ok (x + y)

namespace LossCone

variable (c : LossCone) {x y : RepresentativeSequence ℝ}

theorem of_nonpos (h : Ev i, x i ≤ 0) : c.ok x := c.mono h c.zero

private theorem smul {a : ℝ} (ha : 0 ≤ a) (hx : c.ok x) : c.ok (a • x) := by
  have hmul (n : ℕ) : c.ok (n • x) := by
    induction n with
    | zero => rw [zero_smul]; exact c.zero
    | succ n ih => rw [succ_nsmul]; exact c.add ih hx
  obtain ⟨n, hn⟩ := exists_nat_gt a
  rcases holds_em (fun i => 0 ≤ x i) with h | h
  · refine c.mono ?_ (hmul n)
    internal i
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hn.le h
  · exact c.of_nonpos (h.mono fun _ hi => mul_nonpos_of_nonneg_of_nonpos ha (le_of_not_ge hi))

private def negligible : Submodule ℝ (RepresentativeSequence ℝ) where
  carrier := {x | c.ok x ∧ c.ok (-x)}
  zero_mem' := by simp only [Set.mem_ofPred_eq, neg_zero]; exact ⟨c.zero, c.zero⟩
  add_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    exact ⟨c.add hx hy, by rw [neg_add]; exact c.add hx' hy'⟩
  smul_mem' := by
    rintro a x ⟨hx, hx'⟩
    change c.ok (a • x) ∧ c.ok (-(a • x))
    rcases le_total 0 a with h | h
    · exact ⟨c.smul h hx, by rw [← smul_neg]; exact c.smul h hx'⟩
    · have h' := neg_nonneg.mpr h
      exact ⟨by simpa only [neg_smul_neg] using c.smul h' hx',
        by rw [← neg_smul]; exact c.smul h' hx⟩

private structure Projection where
  proj : RepresentativeSequence ℝ →ₗ[ℝ] RepresentativeSequence ℝ
  kill : ∀ {x}, x ∈ c.negligible → proj x = 0
  err : ∀ x, x - proj x ∈ c.negligible
  fix : ¬c.ok 1 → proj 1 = 1

private theorem projection_exists : Nonempty (Projection c) := by
  suffices ∃ q, IsCompl q c.negligible ∧ (¬c.ok 1 → 1 ∈ q) by
    obtain ⟨q, hq, h1⟩ := this
    exact ⟨⟨q.projection c.negligible hq,
      fun hx => (Submodule.projection_apply_eq_zero_iff hq).mpr hx,
      Submodule.sub_projection_mem hq,
      fun h => Submodule.projection_apply_of_mem_left hq (h1 h)⟩⟩
  by_cases h : c.ok 1
  · obtain ⟨q, hq⟩ := c.negligible.exists_isCompl
    exact ⟨q, hq.symm, fun hn => (hn h).elim⟩
  · have hd : Disjoint c.negligible (Submodule.span ℝ {(1 : RepresentativeSequence ℝ)}) :=
      Submodule.disjoint_span_singleton.mpr fun hm => (h hm.1).elim
    obtain ⟨q, hle, hq⟩ := hd.symm.exists_isCompl
    exact ⟨q, hq, fun _ => hle (Submodule.subset_span (Set.mem_singleton _))⟩

private def P : Projection c := Classical.choice c.projection_exists

private theorem ok_iff_proj : c.ok x ↔ Ev i, c.P.proj x i ≤ 0 := by
  constructor
  · intro hx
    rcases holds_em (fun i => c.P.proj x i ≤ 0) with h | h
    · exact h
    · have hneg : c.ok (-x) := by
        apply c.mono _ (c.P.err x).2
        internal i
        change -(x i) ≤ -(x i - _)
        exact neg_le_neg (sub_le_self _ (le_of_not_ge h))
      rw [c.P.kill ⟨hx, hneg⟩]
      exact holds_of_all fun _ => le_rfl
  · intro hx
    simpa only [sub_add_cancel] using c.add (c.P.err x).1 (c.of_nonpos hx)

private theorem ok_sub_iff : c.ok (x - y) ↔ Ev i, c.P.proj x i ≤ c.P.proj y i := by
  rw [ok_iff_proj, map_sub]
  simp only [Pi.sub_apply, sub_nonpos]

private theorem proj_congr (h : Ev i, x i = y i) : c.P.proj x = c.P.proj y := by
  rw [← sub_eq_zero, ← map_sub]
  exact c.P.kill ⟨c.of_nonpos (by internal i; simp [h]), c.of_nonpos (by internal i; simp [h])⟩

/-! ## Valuation -/

variable [Scale]

private theorem log_n_pos (i : ℕ) : 0 < Real.log (Scale.n i) :=
  Real.log_pos (Scale.one_lt i)

variable {E : ℕ → Type*} {F : ℕ → Type*} {G : ℕ → Type*}
  [∀ i, SeminormedAddCommGroup (E i)] [∀ i, SeminormedAddCommGroup (F i)]
  [∀ i, SeminormedAddCommGroup (G i)]

private def logn (u : ∀ i, E i) : RepresentativeSequence ℝ :=
  fun i => Real.log ‖u i‖ / Real.log (Scale.n i)

/-- Tropical value for the given convention on losses. -/
def val (u : ∀ i, E i) : RepresentativeSequence ℝ :=
  fun i => if ‖u i‖ = 0 then 0 else Real.exp (c.P.proj (logn u) i)

theorem val_nonneg (u : ∀ i, E i) (i : ℕ) : 0 ≤ c.val u i := by
  unfold val
  split
  · exact le_rfl
  · exact (Real.exp_pos _).le

theorem val_eq_zero (u : ∀ i, E i) (i : ℕ) : c.val u i = 0 ↔ ‖u i‖ = 0 := by
  simp [val]

theorem val_pos (u : ∀ i, E i) (i : ℕ) : 0 < c.val u i ↔ 0 < ‖u i‖ := by
  rw [(c.val_nonneg ..).lt_iff_ne', (norm_nonneg _).lt_iff_ne', ne_eq, val_eq_zero]

variable {u : ∀ i, E i} {v : ∀ i, F i}

private theorem logn_sub_le (i : ℕ) (hu : 0 < ‖u i‖) (hv : 0 < ‖v i‖) (a : ℝ) :
    logn u i - logn v i ≤ a ↔ ‖u i‖ ≤ scalePower a i * ‖v i‖ := by
  unfold logn
  rw [← sub_div, div_le_iff₀ (log_n_pos i), sub_le_iff_le_add,
      ← Real.log_le_log_iff hu (mul_pos (scalePower_pos ..) hv),
      Real.log_mul (scalePower_pos ..).ne' hv.ne']
  unfold scalePower
  rw [Real.log_rpow (Scale.pos i)]

private theorem val_le_of_pos (hu : Ev i, 0 < ‖u i‖) (hv : Ev i, 0 < ‖v i‖) :
    (Ev i, c.val u i ≤ c.val v i) ↔ c.ok (logn u - logn v) := by
  rw [ok_sub_iff, ← holds_iff]
  internal i
  simp [val, hu.ne', hv.ne', Real.exp_le_exp]

/-- Ordinary comparison of values corresponds exactly to comparison
allowing losses. -/
theorem val_le_iff :
    (Ev i, c.val u i ≤ c.val v i) ↔
      ∃ a, c.ok a ∧ Ev i, ‖u i‖ ≤ scalePower (a i) i * ‖v i‖ := by
  rcases holds_em (fun i => 0 < ‖u i‖) with hu | hu
  · constructor
    · intro h
      have hv : Ev i, 0 < ‖v i‖ := by
        internal i
        exact (c.val_pos ..).mp (((c.val_pos ..).mpr hu).trans_le h)
      refine ⟨_, (c.val_le_of_pos hu hv).mp h, ?_⟩
      internal i
      exact (logn_sub_le i hu hv _).mp le_rfl
    · rintro ⟨a, ha, h⟩
      have hv : Ev i, 0 < ‖v i‖ := by
        internal i
        exact pos_of_mul_pos_right (hu.trans_le h) (scalePower_pos ..).le
      apply (c.val_le_of_pos hu hv).mpr
      apply c.mono _ ha
      internal i
      exact (logn_sub_le i hu hv _).mpr h
  · apply iff_of_true
    · internal i
      exact (not_lt.mp (mt (c.val_pos ..).mp hu)).trans (c.val_nonneg ..)
    · refine ⟨_, c.zero, ?_⟩
      internal i
      exact (not_lt.mp hu).trans (mul_nonneg (scalePower_pos ..).le (norm_nonneg _))

theorem val_mono (h : Ev i, ‖u i‖ ≤ ‖v i‖) :
    Ev i, c.val u i ≤ c.val v i := by
  exact c.val_le_iff.mpr ⟨0, c.zero, by simpa using h⟩

theorem val_congr (h : Ev i, ‖u i‖ = ‖v i‖) :
    Ev i, c.val u i = c.val v i := by
  simp only [le_antisymm_iff, holds_and] at h ⊢
  exact ⟨c.val_mono h.1, c.val_mono h.2⟩

private theorem val_scalePower_aux (a : ℝ) (i : ℕ) :
    c.val (scalePower a) i = Real.exp (a * c.P.proj 1 i) := by
  have h : logn (scalePower a) = a • (1 : RepresentativeSequence ℝ) := by
    ext j
    simp only [logn, Real.norm_eq_abs, abs_scalePower, Pi.smul_apply, Pi.one_apply, smul_eq_mul]
    rw [div_eq_iff (log_n_pos _).ne']
    unfold scalePower
    rw [Real.log_rpow (Scale.pos _), mul_one]
  unfold val
  rw [Real.norm_eq_abs, abs_scalePower, ite_eq_right (scalePower_pos ..).ne', h, map_smul]
  rfl

theorem val_scalePower_exp (hc : ¬ c.ok 1) (a : ℝ) (i : ℕ) : c.val (scalePower a) i = Real.exp a := by
  rw [val_scalePower_aux, c.P.fix hc, Pi.one_apply, mul_one]

theorem val_scalePower_one (hc : c.ok 1) (a : ℝ) (i : ℕ) : c.val (scalePower a) i = 1 := by
  have h : (1 : RepresentativeSequence ℝ) ∈ c.negligible :=
    ⟨hc, c.of_nonpos (holds_of_all fun _ => neg_nonpos.mpr zero_le_one)⟩
  rw [val_scalePower_aux, c.P.kill h, Pi.zero_apply, mul_zero, Real.exp_zero]

theorem val_unit (i : ℕ) : c.val (1 : RepresentativeSequence ℝ) i = 1 := by
  simpa using c.val_scalePower_aux 0 i

theorem val_mul_eq {w : ∀ i, G i} (hw : Ev i, ‖w i‖ = ‖u i‖ * ‖v i‖) :
    Ev i, c.val w i = c.val u i * c.val v i := by
  rcases holds_em (fun i => ‖u i‖ ≠ 0 ∧ ‖v i‖ ≠ 0) with h | h
  · have hl : c.P.proj (logn w) = c.P.proj (logn u) + c.P.proj (logn v) := by
      rw [← map_add]
      apply c.proj_congr
      internal i
      simp only [logn, hw, Real.log_mul h.1 h.2, add_div, Pi.add_apply]
    internal i
    simp only [val, hw, ite_eq_right (mul_ne_zero h.1 h.2),
      ite_eq_right h.1, ite_eq_right h.2, hl, Pi.add_apply,
      Real.exp_add]
  · internal i
    have hz : ‖u i‖ = 0 ∨ ‖v i‖ = 0 := by tauto
    rw [(c.val_eq_zero w i).mpr (hw.trans (mul_eq_zero.mpr hz))]
    exact (mul_eq_zero.mpr (hz.imp (c.val_eq_zero ..).mpr (c.val_eq_zero ..).mpr)).symm

theorem val_mul_le {w : ∀ i, G i} (h : Ev i, ‖w i‖ ≤ ‖u i‖ * ‖v i‖) :
    Ev i, c.val w i ≤ c.val u i * c.val v i := by
  have h1 := c.val_mono (v := fun i => ‖u i‖ * ‖v i‖) (h.mono fun _ h => h.trans (le_abs_self _))
  have h2 := c.val_mul_eq (u := u) (v := v) (w := fun i => ‖u i‖ * ‖v i‖)
    (holds_of_all fun _ => abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  internal i
  exact h1.trans_eq h2

private theorem val_pow (u : ∀ i, E i) (a : ℝ) (i : ℕ) :
    c.val (fun j => ‖u j‖ ^ a) i = c.val u i ^ a := by
  by_cases ha : a = 0
  · simp only [ha, Real.rpow_zero]
    exact c.val_unit _
  let w := fun i => ‖u i‖ ^ a
  have hw (j : ℕ) : ‖w j‖ = ‖u j‖ ^ a :=
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
  change c.val w i = _
  have hl : logn w = a • logn u := by
    ext j
    simp only [logn, hw, Pi.smul_apply, smul_eq_mul]
    rcases (norm_nonneg (u j)).eq_or_lt with h | h
    · simp [← h, Real.zero_rpow ha]
    · rw [Real.log_rpow h, mul_div_assoc]
  unfold val
  rcases (norm_nonneg (u i)).eq_or_lt with h | h
  · simp [hw, ← h, Real.zero_rpow ha]
  · rw [hw, ite_eq_right (Real.rpow_pos_of_pos h _).ne', ite_eq_right h.ne',
        hl, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm, Real.exp_mul]

theorem val_rpow_eq {a : ℝ} (h : Ev i, ‖v i‖ = ‖u i‖ ^ a) :
    Ev i, c.val v i = c.val u i ^ a := by
  have h1 := c.val_congr (v := fun i => ‖u i‖ ^ a)
    (h.mono fun _ h => h.trans (abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)).symm)
  internal i
  exact h1.trans (c.val_pow ..)

theorem val_rpow_le {a : ℝ} (h : Ev i, ‖v i‖ ≤ ‖u i‖ ^ a) :
    Ev i, c.val v i ≤ c.val u i ^ a := by
  have h1 := c.val_mono (v := fun i => ‖u i‖ ^ a) (h.mono fun _ h => h.trans (le_abs_self _))
  internal i
  exact h1.trans_eq (c.val_pow ..)

theorem val_max {w : ∀ i, G i} (h : Ev i, ‖w i‖ = max ‖u i‖ ‖v i‖) :
    Ev i, c.val w i = max (c.val u i) (c.val v i) := by
  simp only [le_antisymm_iff, le_max_iff, max_le_iff, holds_and, holds_or] at h ⊢
  exact ⟨h.1.imp c.val_mono c.val_mono, c.val_mono h.2.1, c.val_mono h.2.2⟩

theorem val_min {w : ∀ i, G i} (h : Ev i, ‖w i‖ = min ‖u i‖ ‖v i‖) :
    Ev i, c.val w i = min (c.val u i) (c.val v i) := by
  simp only [le_antisymm_iff, min_le_iff, le_min_iff, holds_and, holds_or] at h ⊢
  exact ⟨⟨c.val_mono h.1.1, c.val_mono h.1.2⟩, h.2.imp c.val_mono c.val_mono⟩

/-- Constant factors are allowed. -/
@[expose] def Absorbs : Prop :=
  ∀ C : ℝ, 0 < C → ∃ a, c.ok a ∧ Ev i, C ≤ scalePower (a i) i

theorem val_le_of_const (hc : c.Absorbs) {C : ℝ} (hc0 : 0 < C)
    (h : Ev i, ‖u i‖ ≤ C * ‖v i‖) : Ev i, c.val u i ≤ c.val v i := by
  obtain ⟨a, ha, hC⟩ := hc _ hc0
  refine c.val_le_iff.mpr ⟨a, ha, ?_⟩
  internal i
  exact h.trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _))

variable {α : Type*} [SeminormedAddCommGroup α]

theorem val_const_eq (hc : c.Absorbs) (a : α) (ha : 0 < ‖a‖) :
    Ev i, c.val (fun _ => a) i = 1 := by
  have h1 := c.val_le_of_const (u := fun _ => a) (v := (1 : RepresentativeSequence ℝ)) hc ha
    (by internal i; simp)
  have h2 := c.val_le_of_const (u := (1 : RepresentativeSequence ℝ)) (v := fun _ => a) hc
    (inv_pos.mpr ha) (by internal i; simp [ha.ne'])
  internal i
  exact (h1.antisymm h2).trans (c.val_unit i)

/-! ## Concrete choices -/

/-- Sub-power losses. -/
@[expose] def fine : LossCone where
  ok a := ∀ ε : ℝ, 0 < ε → Ev i, a i ≤ ε
  zero := fun _ h => holds_of_all fun _ => h.le
  mono := by
    intro x y h hy ε hε
    have hy' := hy ε hε
    internal i
    exact h.trans hy'
  add := by
    intro x y hx hy ε hε
    have hx' := hx _ (half_pos hε)
    have hy' := hy _ (half_pos hε)
    internal i
    exact (add_le_add hx' hy').trans_eq (add_halves _)

omit [Scale] in
theorem fine_one : ¬ fine.ok 1 := by
  intro h
  obtain ⟨_, h⟩ := (h (1/2) (by norm_num)).exists
  norm_num at h

private theorem fine_val_le :
    (Ev i, fine.val u i ≤ fine.val v i) ↔
      ∀ ε, 0 < ε → Ev i, ‖u i‖ ≤ scalePower ε i * ‖v i‖ := by
  constructor
  · intro h ε hε
    obtain ⟨a, ha, h⟩ := fine.val_le_iff.mp h
    have ha' := ha ε hε
    internal i
    exact h.trans (mul_le_mul_of_nonneg_right (scalePower_mono ha' _) (norm_nonneg _))
  · intro h
    rcases holds_em (fun i => 0 < ‖u i‖) with hu | hu
    · have hv : Ev i, 0 < ‖v i‖ := by
        have h1 := h _ zero_lt_one
        internal i
        exact pos_of_mul_pos_right (hu.trans_le h1) (scalePower_pos ..).le
      apply (fine.val_le_of_pos hu hv).mpr
      intro ε hε
      have h1 := h ε hε
      internal i
      exact (logn_sub_le i hu hv _).mpr h1
    · exact fine.val_mono (hu.mono fun _ h => (not_lt.mp h).trans (norm_nonneg _))

theorem fine_growth {r : RepresentativeSequence ℝ} : (Ev i, fine.val u i ≤ fine.val r i) ↔ u ≼ r :=
  fine_val_le

theorem fine_smaller {r : RepresentativeSequence ℝ} :
    (Ev i, fine.val u i < fine.val r i) ↔ u ≺ r := by
  rw [← smaller_mag, smaller_iff_not_growth]
  simp only [← not_le, holds_not, Growth, mag_apply, abs_norm, fine_val_le]

theorem fine_absorbs : fine.Absorbs := by
  intro C hC
  have h : Ev i, fine.val (fun _ => C) i ≤ fine.val (fun _ => (1 : ℝ)) i :=
    fine_growth.mpr (Growth.const C)
  obtain ⟨a, ha, h⟩ := fine.val_le_iff.mp h
  exact ⟨a, ha, by simpa [Real.norm_eq_abs, abs_of_pos hC] using h⟩

variable {w : RepresentativeSequence ℝ}

/-- Losses by powers of `w` (typically `w ≥ 1`). -/
@[expose] def byPowers (w : RepresentativeSequence ℝ) : LossCone where
  ok x := ∃ k : ℕ, Ev i, scalePower (x i) i ≤ w i ^ k
  zero := ⟨0, holds_of_all fun _ => by simp⟩
  mono := by
    rintro x y h ⟨k, hk⟩
    refine ⟨k, ?_⟩
    internal i
    exact (scalePower_mono h _).trans hk
  add := by
    rintro x y ⟨k, hk⟩ ⟨l, hl⟩
    refine ⟨k + l, ?_⟩
    internal i
    rw [Pi.add_apply, scalePower_add_apply, pow_add]
    exact mul_le_mul hk hl (scalePower_pos ..).le ((scalePower_pos ..).le.trans hk)

theorem exists_scalePower_eq (r : RepresentativeSequence ℝ) (hr : Ev i, 0 < r i) :
    ∃ a : RepresentativeSequence ℝ, Ev i, scalePower (a i) i = r i := by
  refine ⟨fun i => Real.log (r i) / Real.log (Scale.n i), ?_⟩
  internal i
  unfold scalePower
  rw [Real.rpow_def_of_pos (Scale.pos i), mul_comm,
      div_mul_cancel₀ _ (log_n_pos _).ne', Real.exp_log hr]

theorem byPowers_val_le (hw : Ev i, 0 < w i) :
    (Ev i, (byPowers w).val u i ≤ (byPowers w).val v i) ↔
      ∃ k : ℕ, Ev i, ‖u i‖ ≤ w i ^ k * ‖v i‖ := by
  rw [val_le_iff]
  constructor
  · rintro ⟨a, ⟨k, hk⟩, h⟩
    refine ⟨k, ?_⟩
    internal i
    exact h.trans (mul_le_mul_of_nonneg_right hk (norm_nonneg _))
  · rintro ⟨k, hk⟩
    obtain ⟨a, ha⟩ := exists_scalePower_eq _ (hw.mono fun _ h => pow_pos h k)
    refine ⟨a, ⟨k, ha.mono fun _ h => h.le⟩, ?_⟩
    internal i
    exact hk.trans (mul_le_mul_of_nonneg_right ha.ge (norm_nonneg _))

theorem byPowers_absorbs (h : Ev i, 2 ≤ w i) :
    (byPowers w).Absorbs := by
  intro C hC
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt C one_lt_two
  obtain ⟨a, ha⟩ := exists_scalePower_eq _ (holds_of_all fun _ => hC)
  refine ⟨a, ⟨k, ?_⟩, ha.mono fun _ h => h.ge⟩
  internal i
  exact ha.le.trans (hk.le.trans (pow_le_pow_left₀ zero_le_two h k))

/-- Archimedean comparison (constant losses). -/
@[expose] def arch : LossCone :=
  byPowers (fun _ => 2)

theorem arch_absorbs : arch.Absorbs := by
  exact byPowers_absorbs (holds_of_all fun _ => le_rfl)

theorem arch_one : ¬ arch.ok 1 := by
  rintro ⟨k, hk⟩
  have hh : Ev i, (2 : ℝ) ^ k < scalePower 1 i :=
    (scalePower_tendsto zero_lt_one).eventually (Filter.eventually_gt_atTop _)
  internal i
  exact hh.not_ge hk

theorem arch_boundedBy {r : RepresentativeSequence ℝ} :
    (Ev i, arch.val u i ≤ arch.val r i) ↔ u ≲ r := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := (byPowers_val_le (holds_of_all fun _ => zero_lt_two)).mp h
    exact ⟨2 ^ k, by positivity, hk⟩
  · rintro ⟨C, hC, h⟩
    exact arch.val_le_of_const arch_absorbs hC h

/-- Polynomial losses. -/
@[expose] def coarse : LossCone where
  ok x := ∃ C : ℝ, Ev i, x i ≤ C
  zero := ⟨0, holds_of_all fun _ => le_rfl⟩
  mono := by
    rintro x y h ⟨C, hC⟩
    exact ⟨C, by internal i; exact h.trans hC⟩
  add := by
    rintro x y ⟨C, hC⟩ ⟨D, hD⟩
    exact ⟨C + D, by internal i; exact add_le_add hC hD⟩

omit [Scale] in
theorem coarse_one : coarse.ok 1 := ⟨1, holds_of_all fun _ => le_rfl⟩

theorem coarse_absorbs : coarse.Absorbs :=
  fun C _ => ⟨_, coarse_one, holds_le_scalePower zero_lt_one C⟩

theorem coarse_val_le :
    (Ev i, coarse.val u i ≤ coarse.val v i) ↔
      ∃ a, Ev i, ‖u i‖ ≤ scalePower a i * ‖v i‖ := by
  rw [val_le_iff]
  constructor
  · rintro ⟨a, ⟨C, hC⟩, h⟩
    refine ⟨C, ?_⟩
    internal i
    exact h.trans (mul_le_mul_of_nonneg_right (scalePower_mono hC _) (norm_nonneg _))
  · rintro ⟨a, h⟩
    exact ⟨fun _ => a, ⟨a, holds_of_all fun _ => le_rfl⟩, h⟩

theorem coarse_polyGrowth : (Ev i, coarse.val u i ≤ 1) ↔ PolyGrowth u := by
  simpa [coarse.val_unit, polyGrowth_iff_le_scalePower] using
    (coarse_val_le (u := u) (v := (1 : RepresentativeSequence ℝ)))

theorem coarse_rapid : (Ev i, coarse.val u i < 1) ↔ Rapid u := by
  have h (a : ℝ) :
      (Ev i, 1 ≤ scalePower a i * ‖u i‖) ↔ (Ev i, scalePower (-a) i ≤ ‖u i‖) := by
    rw [← holds_iff]
    internal i
    rw [scalePower_neg, Pi.inv_apply, inv_le_iff_one_le_mul₀' (scalePower_pos ..)]
  suffices (Ev i, ¬ coarse.val (1 : RepresentativeSequence ℝ) i ≤ coarse.val u i) ↔ Rapid u by
    simpa only [coarse.val_unit, not_le] using this
  rw [holds_not, coarse_val_le]
  simp only [Pi.one_apply, norm_one, h, not_exists, ← holds_not, not_le]
  constructor
  · intro hh
    apply rapid_iff_le_scalePower.mpr
    intro a
    simpa using (hh (-a)).mono fun _ h => h.le
  · exact fun hh a => (hh _).lt_scalePower (sub_one_lt _)

end LossCone

end SequenceGrowth

end

end OAI.Analysis.AsymptoticField
