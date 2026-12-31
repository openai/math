module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Rates.Specs

/-!
# Slope ranges and palettes

Paper I: arithmetic behind the intervals in Theorem B. The flux surplus
condition of §ZA defines an open interval of admissible slopes. We tabulate
the right endpoint (`slopeBound`), check that desired strict powers are
covered and derive tools for forming palettes and their clock models.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Rates

open Filter Set

variable {n d : ℕ} {x y : ℝ}

/-! ### Slope admissibility -/

/-- Right endpoint, for `n ≥ 5`, `d` two or three. -/
def slopeBound (n d : ℕ) : ℝ :=
  if n = 5 then (if d = 3 then -(5/8) else 0)
  else if n = 6 ∧ d = 3 then 1/11 else 1/2

theorem isOpen_slopes (n d : ℕ) : IsOpen (slopes n d) := by
  have hc : Continuous (fun x => surplus n d ((1 + x) / 3)) :=
    continuous_const.sub (continuous_const.mul
      ((continuous_const.add continuous_id').div_const _))
  exact isOpen_Ioi.inter (isOpen_Iio.inter (isOpen_lt continuous_const hc))

theorem slopes_mono (hx : x ∈ slopes n d) (hy : -1 < y) (h : y ≤ x) : y ∈ slopes n d := by
  refine ⟨hy, h.trans_lt hx.2.1, hx.2.2.trans_le (sub_le_sub_left ?_ _)⟩
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (add_le_add_right h _) (by norm_num)) (Nat.cast_nonneg _)

private theorem endpoint (hf : 0 < fluxPower n d) (hu : x ≤ 1/2)
    (hs : 0 ≤ surplus n d ((1 + x) / 3))
    (he : x = 1/2 ∨ surplus n d ((1 + x) / 3) = 0) :
    slopes n d = Ioo (-1) x := by
  have h : StrictAnti (fun s => surplus n d ((1 + s) / 3)) := by
    intro a b hab
    exact sub_lt_sub_left (mul_lt_mul_of_pos_left
      ((div_lt_div_iff_of_pos_right (by norm_num)).mpr (add_lt_add_right hab _))
      (Nat.cast_pos.mpr hf)) _
  ext y
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ?_⟩
    rcases he with e | e
    · exact e ▸ h2
    · exact h.lt_iff_gt.mp (e.trans_lt h3)
  · rintro ⟨h1, h2⟩
    exact ⟨h1, h2.trans_le hu, hs.trans_lt (h h2)⟩

private theorem exceptional (hf : 0 < fluxPower n d) (hu : x ≤ 1/2)
    (hs : surplus n d ((1 + x) / 3) = 0) :
    slopes n d = Ioo (-1) x :=
  endpoint hf hu hs.ge (.inr hs)

/-- Admissibility table. -/
theorem slopes_eq (hn : 5 ≤ n) (hd : d = 2 ∨ d = 3) :
    slopes n d = Ioo (-1) (slopeBound n d) := by
  have hf : 0 < fluxPower n d := by
    rcases hd with rfl | rfl <;> unfold fluxPower bivDim <;> omega
  unfold slopeBound
  split
  · subst n
    rcases hd with rfl | rfl <;>
      apply exceptional hf <;> norm_num [surplus, fluxPower, bivDim]
  split
  · rename_i e
    obtain ⟨rfl, rfl⟩ := e
    apply exceptional hf <;> norm_num [surplus, fluxPower, bivDim]
  refine endpoint hf le_rfl ?_ (.inl rfl)
  have h : fluxPower n d + 2 * (4 * d + bivDim d) ≤ 2 * (d * n + 1) := by
    rcases hd with rfl | rfl <;> unfold fluxPower bivDim <;> omega
  have h' := Nat.cast_le (α := ℝ) |>.mpr h
  push_cast at h'
  unfold surplus
  linear_combination h' / 2

theorem zero_mem_slopes (hn : 6 ≤ n) (hd : d = 2 ∨ d = 3) :
    0 ∈ slopes n d := by
  rw [slopes_eq (by omega) hd]
  refine ⟨by norm_num, ?_⟩
  rw [slopeBound, ite_eq_right (by omega)]
  split <;> norm_num

theorem neg_of_mem_slopes_five (hd : d = 2 ∨ d = 3) (hx : x ∈ slopes 5 d) : x < 0 := by
  rw [slopes_eq le_rfl hd, slopeBound, ite_eq_left rfl] at hx
  exact hx.2.trans_le (by split <;> norm_num)

/-! ### Powers to slopes -/

def explSlope (x : ℝ) : ℝ := 1 / (3 * x + 2)
def superSlope (x : ℝ) : ℝ := -(1 / (3 * x - 2))

private theorem super_mem (hx : x ∈ superInterior n d) :
    5 ≤ n ∧ 1 < x ∧ (n = 5 → d = 3 → x < 6/5) := by
  unfold superInterior at hx
  split at hx
  · exact hx.elim
  refine ⟨by omega, ?_⟩
  split at hx
  · exact ⟨hx.1, fun _ _ => hx.2⟩
  · exact ⟨hx, fun _ _ => by omega⟩

private theorem expl_mem (hx : x ∈ explInterior n d) :
    6 ≤ n ∧ 0 < x ∧ (n = 6 → d = 3 → 3 < x) := by
  unfold explInterior at hx
  split at hx
  · exact hx.elim
  refine ⟨by omega, ?_⟩
  split at hx
  · exact ⟨lt_trans (by norm_num) (mem_Ioi.mp hx), fun _ _ => hx⟩
  · exact ⟨hx, fun _ _ => by omega⟩

theorem one_lt_of_superInterior (hx : x ∈ superInterior n d) : 1 < x :=
  (super_mem hx).2.1

theorem pos_of_explInterior (hx : x ∈ explInterior n d) : 0 < x :=
  (expl_mem hx).2.1

private theorem den_super (hx : 1 ≤ x) : 0 < 3 * x - 2 :=
  sub_pos.mpr (lt_of_lt_of_le (by norm_num) (mul_le_mul_of_nonneg_left hx (by norm_num)))

theorem superSlope_neg (hx : 1 ≤ x) : superSlope x < 0 :=
  neg_neg_of_pos (one_div_pos.mpr (den_super hx))

theorem explSlope_pos (hx : 0 ≤ x) : 0 < explSlope x :=
  one_div_pos.mpr (by positivity)

theorem superSlope_lt (hx : 1 ≤ x) (h : x < y) : superSlope x < superSlope y :=
  neg_lt_neg (one_div_lt_one_div_of_lt (den_super hx)
    (sub_lt_sub_right (mul_lt_mul_of_pos_left h (by norm_num)) _))

theorem explSlope_lt (hx : 0 ≤ x) (h : x < y) : explSlope y < explSlope x :=
  one_div_lt_one_div_of_lt (by positivity)
    (add_lt_add_left (mul_lt_mul_of_pos_left h (by norm_num)) _)

theorem superSlope_mem (hd : d = 2 ∨ d = 3) (hx : x ∈ superInterior n d) :
    superSlope x ∈ slopes n d := by
  obtain ⟨hn, hx, h⟩ := super_mem hx
  rw [slopes_eq hn hd]
  constructor
  · exact lt_of_eq_of_lt (by norm_num [superSlope]) (superSlope_lt le_rfl hx)
  unfold slopeBound
  split
  · split
    · exact (superSlope_lt hx.le (h ‹_› ‹_›)).trans_eq (by norm_num [superSlope])
    · exact superSlope_neg hx.le
  · exact (superSlope_neg hx.le).trans (by split <;> norm_num)

theorem explSlope_mem (hd : d = 2 ∨ d = 3) (hx : x ∈ explInterior n d) :
    explSlope x ∈ slopes n d := by
  obtain ⟨hn, hx, h⟩ := expl_mem hx
  rw [slopes_eq (by omega) hd]
  constructor
  · exact lt_trans (by norm_num) (explSlope_pos hx.le)
  rw [slopeBound, ite_eq_right (by omega)]
  split
  · rename_i e
    exact (explSlope_lt (by norm_num) (h e.1 e.2)).trans_eq (by norm_num [explSlope])
  · exact (explSlope_lt le_rfl hx).trans_eq (by norm_num [explSlope])

theorem explSlope_eqn (hx : 0 ≤ x) : 1 - 2 * explSlope x = 3 * explSlope x * x := by
  have h : (3 * x + 2) * explSlope x = 1 := mul_one_div_cancel (by positivity)
  linear_combination -h

theorem superSlope_eqn (hx : 1 ≤ x) : 1 - 2 * superSlope x = 3 * (-superSlope x) * x := by
  have h : (3 * x - 2) * (-superSlope x) = 1 := by
    rw [superSlope, neg_neg, mul_one_div_cancel (den_super hx).ne']
  linear_combination -h

/-! ### Palette assembly -/

variable {r : ℕ} {p : Palette r}

theorem theta_slope (p : Palette r) (i) :
    (1 + slope p i) / 3 = (p.θ i : ℝ) := by
  unfold slope
  ring

private theorem good_iff : p.Good n d ↔ ∀ i, slope p i ∈ slopes n d := by
  refine forall_congr' fun i => ?_
  rw [← theta_slope]
  refine and_congr ?_ (and_congr ?_ Iff.rfl)
  · rw [div_pos_iff_of_pos_right (by norm_num)]
    exact neg_lt_iff_pos_add'.symm
  · rw [div_lt_iff₀ (by norm_num), show (1 : ℝ)/2 * 3 = 1 + 1/2 by norm_num]
    exact add_lt_add_iff_left _

theorem slope_mem (hp : p.Good n d) (i) : slope p i ∈ slopes n d :=
  good_iff.mp hp i

private theorem centerOK_five (hd : d = 2 ∨ d = 3) (hp : p.Good 5 d) : CenterOK p := by
  have h (i) : p.θ i < 1/3 := by
    have hs : 1 + slope p i < 1 :=
      add_lt_of_neg_right _ (neg_of_mem_slopes_five hd (slope_mem hp i))
    have hr : (p.θ i : ℝ) < 1/3 := (theta_slope p i).symm.trans_lt
      ((div_lt_div_iff_of_pos_right (by norm_num)).mpr hs)
    exact (Rat.cast_lt (K := ℝ)).mp (by push_cast; exact hr)
  exact .inr ⟨h _, fun i => (h i).le⟩

/-- The palette meets the given requests for rational slope values. -/
def Covers (p : Palette r) (A : Set ℚ) : Prop :=
  ∀ a ∈ A, ∃ i, slope p i = (a : ℝ)

theorem Covers.subset {A B : Set ℚ} (h : Covers p A) (hBA : B ⊆ A) : Covers p B :=
  fun a ha => h a (hBA ha)

theorem exists_palette (hn : 5 ≤ n) (hd : d = 2 ∨ d = 3)
    {A : Set ℚ} (hA : A.Finite) (h : ∀ a ∈ A, (a : ℝ) ∈ slopes n d) :
    ∃ (r : ℕ) (p : Palette r), p.Good n d ∧ CenterOK p ∧ Covers p A := by
  obtain ⟨c, hc, hc'⟩ : ∃ c : ℚ, (c : ℝ) ∈ slopes n d ∧ (n = 5 ∨ c = 0) := by
    rcases hn.eq_or_lt with hn | hn
    · subst n
      refine ⟨-(3/4), ?_, .inl rfl⟩
      rw [slopes_eq le_rfl hd, slopeBound, ite_eq_left rfl]
      push_cast
      exact ⟨by norm_num, by split <;> norm_num⟩
    · exact ⟨0, by rw [Rat.cast_zero]; exact zero_mem_slopes hn hd, .inr rfl⟩
  obtain ⟨_, _, hl, hu⟩ := mem_nhds_iff_exists_Ioo_subset.mp ((isOpen_slopes n d).mem_nhds hc)
  obtain ⟨s, hcs, hs'⟩ := exists_rat_btwn hl.2
  have hslope := hu ⟨hl.1.trans hcs, hs'⟩
  have := hA.to_subtype
  obtain ⟨r, ⟨e⟩⟩ := Finite.exists_equiv_fin A
  let f : Fin (r+1+1) → ℚ := Fin.cases c (Fin.cases s (fun i => e.symm i))
  let p : Palette (r+1) := ⟨fun i => (1 + f i)/3, fun _ => Fin.succ 0, 0⟩
  have hs (i) : slope p i = (f i : ℝ) := by
    change 3 * (((1 + f i)/3 : ℚ) : ℝ) - 1 = _
    push_cast
    ring
  have hp : p.Good n d := by
    refine good_iff.mpr fun i => ?_
    rw [hs]
    cases i using Fin.cases with
    | zero => exact hc
    | succ i =>
      cases i using Fin.cases with
      | zero => exact hslope
      | succ j => simpa only [f, Fin.cases_succ] using h _ (e.symm j).property
  refine ⟨_, p, hp, ?_, fun a ha => ?_⟩
  · rcases hc' with rfl | hz
    · exact centerOK_five hd hp
    · refine .inl ⟨?_, fun _ => ?_⟩
      · change (1 + c)/3 = _
        rw [hz, add_zero]
      · rw [hs]
        change (0 : ℝ) < s
        simpa only [hz, Rat.cast_zero] using hcs
  · refine ⟨(e ⟨a, ha⟩).succ.succ, ?_⟩
    simp only [hs, f, Fin.cases_succ, Equiv.symm_apply_apply]

/-! ### Palette clock model -/

theorem height_zero (p : Palette r) (e) : height p e 0 = 0 :=
  Finset.sum_range_zero _

theorem height_succ (p : Palette r) (e) (j : ℕ) :
    height p e (j+1) = height p e j + slope p (e j) :=
  Finset.sum_range_succ _ _

theorem step_height (p : Palette r) (e) (j : ℕ) :
    step (height p e) j = slope p (e j) := by
  rw [step, height_succ, add_sub_cancel_left]

theorem model_height {b : ℝ} (hb : 0 < b) (hp : p.Good n d) (e) :
    Model b (height p e) := by
  obtain ⟨u, _, hu⟩ := Finset.exists_min_image _ (slope p) Finset.univ_nonempty
  obtain ⟨v, _, hv⟩ := Finset.exists_max_image _ (slope p) Finset.univ_nonempty
  refine ⟨hb, height_zero .., _, _, (slope_mem hp u).1, (slope_mem hp v).2.1,
    fun j => ?_⟩
  rw [step_height]
  exact ⟨hu _ (Finset.mem_univ _), hv _ (Finset.mem_univ _)⟩

end OAI.MathematicalPhysics.NewtonianGravity.One.Rates
