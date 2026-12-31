module

public import OAI.NumberTheory.Langlands.ED.WidthReal

/-! # The positive cone of widths -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ED.Width

open Matrix Filter Topology
open scoped ComplexOrder

variable {d d' : Type} {W V : Width d}

lemma Positive.nonneg (h : W.Positive) : W.Nonneg := PosDef.posSemidef h

lemma Nonneg.add (h : W.Nonneg) (k : V.Nonneg) : (W + V).Nonneg := by
  rw [Nonneg, complex_add]
  exact PosSemidef.add h k

lemma Positive.add_nonneg (h : W.Positive) (k : V.Nonneg) : (W + V).Positive := by
  rw [Positive, complex_add]
  exact PosDef.add_posSemidef h k

lemma Positive.add (h : W.Positive) (k : V.Positive) : (W + V).Positive :=
  h.add_nonneg k.nonneg

lemma nonneg_zero : (0 : Width d).Nonneg := by
  rw [Nonneg, complex_zero]
  exact PosSemidef.zero

lemma positive_one [Fintype d] [DecidableEq d] : (1 : Width d).Positive := by
  rw [Positive, complex_one]
  exact PosDef.one

lemma Nonneg.smul (h : W.Nonneg) {q : ℚ} (hq : 0 ≤ q) : (q • W).Nonneg := by
  rw [Nonneg, complex_smul, ← Rat.cast_smul_eq_qsmul ℝ]
  exact PosSemidef.smul h (by exact_mod_cast hq : 0 ≤ (q : ℝ))

lemma Positive.smul (h : W.Positive) {q : ℚ} (hq : 0 < q) : (q • W).Positive := by
  rw [Positive, complex_smul, ← Rat.cast_smul_eq_qsmul ℝ]
  exact PosDef.smul h (by exact_mod_cast hq : 0 < (q : ℝ))

lemma nonneg_sq [Finite d] (x : d → GaussRat) : (sq x).Nonneg := by
  rw [Nonneg, complex_sq, sq_val]
  exact posSemidef_vecMulVec_star_self _

lemma Nonneg.pull [Fintype d] [Fintype d'] (h : W.Nonneg) (T : Matrix d d' GaussRat) :
    (W.pull T).Nonneg := by
  rw [Nonneg, complex_pull, pull_val]
  exact PosSemidef.conjTranspose_mul_mul_same h _

lemma Nonneg.sum [Finite d] [Finite d'] {W' : Width d'}
    (h : W.Nonneg) (k : W'.Nonneg) : (W.sum W').Nonneg := by
  classical
  let := Fintype.ofFinite d
  let := Fintype.ofFinite d'
  rw [sum_eq_add, ← pull_fst, ← pull_snd]
  exact (h.pull _).add (k.pull _)

lemma complex_diag_val [DecidableEq d] (x : d → ℚ) :
    (diag x).complex.val = diagonal (fun i => (x i : ℂ)) := by
  ext i j : 1
  simp [diag_val, diagonal_apply]
  split <;> simp

lemma nonneg_diag_iff (x : d → ℚ) : (diag x).Nonneg ↔ ∀ i, 0 ≤ x i := by
  classical
  rw [Nonneg, complex_diag_val, posSemidef_diagonal_iff]
  simp [Complex.nonneg_iff]

lemma positive_diag_iff (x : d → ℚ) : (diag x).Positive ↔ ∀ i, 0 < x i := by
  classical
  rw [Positive, complex_diag_val, posDef_diagonal_iff]
  simp [Complex.pos_iff]

private lemma posDef_iff_sphere [Fintype d] (X : Width d ℂ) :
    X.val.PosDef ↔ ∀ x ∈ Metric.sphere (0 : d → ℂ) 1, 0 < (star x ⬝ᵥ (X.val *ᵥ x)).re := by
  constructor
  · intro h x hx
    have : x ≠ 0 := by rintro rfl; simp at hx
    exact (Complex.pos_iff.mp (h.dotProduct_mulVec_pos this)).1
  · intro h
    refine PosDef.of_dotProduct_mulVec_pos X.hermitian fun x hx => ?_
    let y := ‖x‖⁻¹ • x
    have hy : y ∈ Metric.sphere (0 : d → ℂ) 1 := by
      simp [y, norm_smul, hx]
    have hn := norm_pos_iff.mpr hx
    have ey : ‖x‖ • y = x := smul_inv_smul₀ hn.ne' _
    rw [← ey, mulVec_smul, star_smul, star_trivial, smul_dotProduct, dotProduct_smul]
    apply smul_pos hn
    apply smul_pos hn
    refine Complex.pos_iff.mpr ⟨h y hy, ?_⟩
    have e : star (star y ⬝ᵥ (X.val *ᵥ y)) = star y ⬝ᵥ (X.val *ᵥ y) := by
      rw [← star_dotProduct, star_mulVec, X.hermitian.eq, dotProduct_mulVec]
    have := congrArg Complex.im e
    simp at this
    linarith

variable [Finite d]

lemma isOpen_posDef : IsOpen {X : Width d ℂ | X.val.PosDef} := by
  let := Fintype.ofFinite d
  let S := Metric.sphere (0 : d → ℂ) 1
  let T := {p : Width d ℂ × (d → ℂ) | 0 < (star p.2 ⬝ᵥ (p.1.val *ᵥ p.2)).re}
  have ht : IsOpen T := isOpen_lt continuous_const (by fun_prop)
  rw [isOpen_iff_mem_nhds]
  intro X hx
  have sub : {X} ×ˢ S ⊆ T := by
    rintro ⟨Y, x⟩ ⟨(rfl : Y = X), hx'⟩
    exact (posDef_iff_sphere _).mp hx x hx'
  obtain ⟨U, _, hu, _, hxu, hs, h⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_sphere ..) ht sub
  refine mem_of_superset (hu.mem_nhds (hxu rfl)) fun Y hy =>
    (posDef_iff_sphere _).mpr fun x hx' => h (a := (Y, x)) ⟨hy, hs hx'⟩

lemma Positive.eventually_sub_smul (h : W.Positive) (V : Width d) :
    ∀ᶠ q : ℚ in 𝓝 0, (W - q • V).Positive := by
  have hc : Continuous (fun q : ℚ => (W - q • V).complex) := by
    simp only [complex_sub, complex_smul, ← Rat.cast_smul_eq_qsmul ℝ]
    fun_prop
  exact (isOpen_posDef.preimage hc).mem_nhds (by simpa [Positive] using h)

lemma Positive.exists_sub_smul (h : W.Positive) (V : Width d) :
    ∃ q : ℚ, 0 < q ∧ (W - q • V).Positive :=
  (eventually_mem_nhdsWithin.and
    ((h.eventually_sub_smul V).filter_mono nhdsWithin_le_nhds)
    : ∀ᶠ _ : ℚ in 𝓝[>] 0, _).exists

lemma Positive.eventually_smul_sub (h : W.Positive) (V : Width d) :
    ∀ᶠ q : ℚ in atTop, (q • W - V).Positive := by
  filter_upwards [tendsto_inv_atTop_zero.eventually (h.eventually_sub_smul V),
    eventually_gt_atTop 0] with q hq hq'
  simpa [smul_sub, hq'.ne'] using hq.smul hq'

lemma Positive.eventually_nsmul_sub (h : W.Positive) (V : Width d) :
    ∀ᶠ n : ℕ in atTop, (n • W - V).Positive := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (h.eventually_smul_sub V)] with n hn
  simpa only [Nat.cast_smul_eq_nsmul] using hn

omit [Finite d] in
lemma sum_one [Fintype d] [Fintype d'] [DecidableEq d] [DecidableEq d']
    [DecidableEq (d ⊕ d')] :
    (1 : Width d).sum (1 : Width d') = 1 := by
  apply ext
  rintro (_ | _) (_ | _) <;> simp [Matrix.one_apply]

lemma Positive.sum [Finite d'] {W' : Width d'}
    (h : W.Positive) (k : W'.Positive) : (W.sum W').Positive := by
  classical
  let := Fintype.ofFinite d
  let := Fintype.ofFinite d'
  have : ∀ᶠ q : ℚ in 𝓝[>] 0, 0 < q ∧ (W - q • 1).Positive ∧ (W' - q • 1).Positive :=
    eventually_mem_nhdsWithin.and (((h.eventually_sub_smul 1).and
      (k.eventually_sub_smul 1)).filter_mono nhdsWithin_le_nhds)
  obtain ⟨q, hq, hw, hw'⟩ := this.exists
  have p := (positive_one.smul hq).add_nonneg (hw.nonneg.sum hw'.nonneg)
  rwa [sum_sub, sum_smul, sum_one, add_sub_cancel] at p

end OAI.NumberTheory.Langlands.ED.Width
