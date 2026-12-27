module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Grading
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Finite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound Filter
open scoped ENNReal

namespace BSD.Bound.Grading

variable {ι : Type*} {u : ι → ℝ} {J : ι → Type*} (G : Grading u J)

/-- The allowed dependence on degree in the scaled summation theorem. -/
noncomputable abbrev paramScaled (T : ι → ℝ) (x : Sigma J) : ℝ :=
  |u x.1| + ell (G.deg x.1 x.2) / scale (T x.1)

end BSD.Bound.Grading

namespace BSD.P3.Vol

section Fixed

variable {C : Type*} [Category C] [Preadditive C] [CostCat C]
    {X Y : C} {J : Type*} {F : J → (X ⟶ Y)}

/-- Cost summability test using the canonical gauge. -/
theorem summable_of_gauge_le {b : J → ℝ} (hb : ∀ j, 0 ≤ b j)
    (hs : Summable b) (hf : ∀ j, CostCat.gauge (F j) ≤ ENNReal.ofReal (b j)) :
    Summable F := by
  classical
  have hfin (t : Finset J) :
      CostCat.gauge (∑ j ∈ t, F j) ≤ ENNReal.ofReal (∑ j ∈ t, b j) := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert j t hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj,
        ENNReal.ofReal_add (hb _) (Finset.sum_nonneg (fun j _ => hb j))]
      exact (CostCat.gauge_add ..).trans (add_le_add (hf _) ih)
  rw [summable_iff_vanishing]
  intro S hS
  obtain ⟨ε,hε,he⟩ := EMetric.mem_nhds_iff.mp hS
  have h : {x : ℝ | ENNReal.ofReal x < ε} ∈ nhds 0 :=
    (ENNReal.tendsto_ofReal tendsto_id).eventually (gt_mem_nhds (by simpa using hε))
  obtain ⟨s,hs⟩ := summable_iff_vanishing.mp hs _ h
  refine ⟨s, fun t ht => he ?_⟩
  change CostCat.gauge (_ - 0) < ε
  rw [sub_zero]
  exact (hfin t).trans_lt (hs t ht)

/-- Split a single budget among the summands in both radius and cost.
This gives convergence as well as the total cost bound. -/
theorem split_budget {a : J → ℝ}
    (ha : ∀ s : Finset J, ∑ j ∈ s, Real.exp (-a j) ≤ 1) {r c : ℝ}
    (hf : ∀ j, ocost (F j) (r - a j) ≤ ENNReal.ofReal (Real.exp (c - a j))) :
    Summable F ∧ ∀ s : Finset J,
      ocost (∑ j ∈ s, F j) r ≤ ENNReal.ofReal (Real.exp c) := by
  have h (t : ℝ) (s : Finset J) :
      ∑ j ∈ s, Real.exp (t - a j) ≤ Real.exp t := by
    simp only [sub_eq_add_neg, Real.exp_add, ← Finset.mul_sum]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (ha s)
  constructor
  · refine summable_of_gauge_le (by intro j; exact (Real.exp_pos _).le)
      (summable_of_sum_le (fun _ => (Real.exp_pos _).le) (h (max r c))) fun j => ?_
    refine (CostCat.gauge_le _ (r - a j)).trans (max_le ?_ ((hf j).trans ?_))
    · gcongr; exact le_max_left ..
    · gcongr; exact le_max_right ..
  · intro s
    refine (ocost_sum _ _ (fun j => r - a j) (h r s)).trans
      ((Finset.sum_le_sum (fun j _ => hf j)).trans ?_)
    rw [← ENNReal.ofReal_sum_of_nonneg (by intros; positivity)]
    exact ENNReal.ofReal_le_ofReal (h _ _)

end Fixed

variable {ι : Type*} {u T w : ι → ℝ} {J : ι → Type*}

/-- Allocate unit mass to a moderately graded set, with log inverse masses themselves
polynomial at the graded parameter. -/
theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Grading.allocation (G : Grading u J) :
    ∃ a : Sigma J → ℝ, Poly G.param a ∧ (∀ x, 0 ≤ a x) ∧
      ∀ i (s : Finset (J i)), ∑ j ∈ s, Real.exp (-a ⟨i,j⟩) ≤ 1 := by
  obtain ⟨c,hi,hc⟩ := G.exists_code
  let f (n : ℕ) := ell n + ell ((n:ℝ)+1)
  refine ⟨fun x => f (c x.1 x.2), by dsimp [f]; growth_bound,
    fun x => by dsimp [f]; positivity, fun i s => ?_⟩
  rw [← Finset.sum_image (f := fun n => Real.exp (-f n)) (hi i).injOn]
  obtain ⟨n,hn⟩ := (s.image (c i)).exists_nat_subset_range
  refine (Finset.sum_le_sum_of_subset_of_nonneg hn (by intros; positivity)).trans ?_
  let g (n : ℕ) := 1 / (1 + (n:ℝ))
  have h m : Real.exp (-f m) = g m - g (m+1) := by
    rw [Real.exp_neg]
    simp [f,g,Real.exp_add, abs_of_nonneg (show 0 ≤ (m:ℝ)+1 by positivity)]
    field_simp; ring
  simp only [h, Finset.sum_range_sub']
  exact le_trans (sub_le_self _ (by dsimp [g]; positivity)) (by simp [g])

variable {C : ι → Type*} [∀ i, Category (C i)]
    [∀ i, Preadditive (C i)] [∀ i, CostCat (C i)]
    {X Y : ∀ i, C i} {F : ∀ i, J i → (X i ⟶ Y i)}

namespace ScaledWeight

private theorem estimates (G : Grading u J)
    (hf : ScaledWeight (G.paramScaled T) (fun x => T x.1)
      (G.decay w) (fun x => F x.1 x.2)) :
    ∃ B : Growth, ∀ i h, 1 ≤ h → Summable (F i) ∧ ∀ s : Finset (J i),
      ocost (∑ j ∈ s, F i j) (w i + scale (T i) * B (|u i| + h)) ≤
        ENNReal.ofReal (Real.exp (-(scale (T i) * h))) := by
  obtain ⟨a,⟨Q,hQ⟩,ha,hs⟩ := G.allocation
  obtain ⟨P,hP⟩ := hf
  obtain ⟨B,hB⟩ := P.ell_absorb_scaled (Growth.id + Q) zero_lt_one
  refine ⟨B, fun i h hh => split_budget (hs i) fun j => ?_⟩
  let d : ℝ := G.deg i j
  have hd : 0 ≤ d := Nat.cast_nonneg _
  let x := (⟨i,j⟩ : Sigma J)
  have hax := ha x
  specialize hP x (h + a x / scale (T i))
    (hh.trans (le_add_of_nonneg_right (by positivity)))
  dsimp [x, Grading.paramScaled, Grading.decay] at hP
  rw [abs_of_nonneg (by positivity), add_add_add_comm, ← add_div, mul_add,
    mul_div_cancel₀ _ (scale_pos _).ne', neg_add, ← sub_eq_add_neg] at hP
  refine (ocost_mono _ ?_).trans hP
  have hh' := zero_le_one.trans hh
  have hle : ell d + a x ≤ (Growth.id + Q) (|u i| + h + ell d) := by
    refine add_le_add (le_max_of_le_right (le_add_of_nonneg_left (by positivity)))
      ((le_abs_self _).trans ((hQ x).trans (Q.mono ?_)))
    dsimp [Grading.param,x]
    rw [abs_of_nonneg (by positivity)]
    exact add_le_add (le_add_of_nonneg_right hh') le_rfl
  have := hB (one_le_scale (T i)) hle
  rw [abs_of_nonneg hd, one_mul] at this
  linarith only [this, ell_nonneg d]

/-- Unconditional convergence from graded decay. -/
theorem summable (G : Grading u J)
    (hf : ScaledWeight (G.paramScaled T) (fun x => T x.1)
      (G.decay w) (fun x => F x.1 x.2)) (i : ι) : Summable (F i) := by
  obtain ⟨_,h⟩ := estimates G hf
  exact (h i 1 le_rfl).1

/-- Arbitrary finite subsums are uniform. -/
theorem subsum (G : Grading u J)
    (hf : ScaledWeight (G.paramScaled T) (fun x => T x.1)
      (G.decay w) (fun x => F x.1 x.2)) :
    ScaledWeight (fun x : Σ i, Finset (J i) => u x.1)
      (fun x => T x.1) (fun x => w x.1) (fun x => ∑ j ∈ x.2, F x.1 j) := by
  obtain ⟨B,h⟩ := estimates G hf
  exact ⟨B, fun x t ht => (h _ _ ht).2 _⟩

/-- Weight of a sum with graded decay. -/
theorem tsum (G : Grading u J)
    (hf : ScaledWeight (G.paramScaled T) (fun x => T x.1)
      (G.decay w) (fun x => F x.1 x.2)) :
    ScaledWeight u T w (fun i => ∑' j, F i j) :=
  limit (J := fun i => Finset (J i)) (l := fun _ => atTop)
    (G := fun i s => ∑ j ∈ s, F i j) (subsum G hf)
    (fun i => (summable G hf i).hasSum)

end ScaledWeight

namespace Weight

/-- Unconditional convergence from graded decay. -/
theorem summable (G : Grading u J)
    (hf : Weight G.param (G.decay w) (fun x => F x.1 x.2)) (i : ι) :
    Summable (F i) := by
  refine ScaledWeight.summable (T := fun _ => 0) (w := w) G ?_ i
  unfold Grading.paramScaled
  simpa using hf

/-- Arbitrary finite subsums are uniform. -/
theorem subsum (G : Grading u J)
    (hf : Weight G.param (G.decay w) (fun x => F x.1 x.2)) :
    Weight (fun x : Σ i, Finset (J i) => u x.1)
      (fun x => w x.1) (fun x => ∑ j ∈ x.2, F x.1 j) := by
  refine ScaledWeight.subsum (T := fun _ => 0) (w := w) G ?_
  unfold Grading.paramScaled
  simpa using hf

/-- Weight of a sum with graded decay. -/
theorem tsum (G : Grading u J)
    (hf : Weight G.param (G.decay w) (fun x => F x.1 x.2)) :
    Weight u w (fun i => ∑' j, F i j) := by
  refine ScaledWeight.tsum G ?_
  unfold Grading.paramScaled
  simpa using hf

end Weight

end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
