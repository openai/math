module

public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Uniform envelope in effective widths

A field of section volumes as a function of effective widths is
bounded by the volume of the ordinary box. More precisely it is monotone
and its increase is bounded by the increase of ordinary box volume.
This follows from the single-coordinate secant bound.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C09

variable {ι : Type*} [Fintype ι]

def widthBox (k : ι → ℝ) : ℝ :=
  ∏ i, max 0 (k i)

structure Boxed (v : (ι → ℝ) → ℝ) : Prop where
  nonneg (k) : 0 ≤ v k
  le (k) : v k ≤ widthBox k
  mono : Monotone v
  sub_le {k k' : ι → ℝ} (h : k ≤ k') : v k' - v k ≤ widthBox k' - widthBox k

theorem widthBox_mono : Monotone (widthBox (ι := ι)) := fun _ _ h =>
  Finset.prod_le_prod₀ (fun _ _ => le_max_left _ _) (fun _ _ => max_le_max_left _ (h _))

theorem widthBox_nonneg (k : ι → ℝ) : 0 ≤ widthBox k :=
  Finset.prod_nonneg fun _ _ => le_max_left _ _

@[fun_prop] theorem continuous_widthBox : Continuous (widthBox (ι := ι)) := by
  unfold widthBox
  fun_prop

theorem widthBox_eq_zero {k : ι → ℝ} {i : ι} (h : k i ≤ 0) : widthBox k = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ i) (max_eq_left h)

theorem widthBox_del [DecidableEq ι] (k : ι → ℝ) (i : ι) :
    widthBox k = max 0 (k i) * widthBox (k ∘ (Subtype.val : {j // j ≠ i} → ι)) :=
  Fintype.prod_eq_mul_prod_subtype_ne _ i

@[simp] theorem widthBox_reindex {κ : Type*} [Fintype κ] (k : ι → ℝ) (e : κ ≃ ι) :
    widthBox (k ∘ e) = widthBox k := e.prod_comp fun i => max 0 (k i)

@[simp] theorem widthBox_sum {κ : Type*} [Fintype κ] (k : ι → ℝ) (k' : κ → ℝ) :
    widthBox (Sum.elim k k') = widthBox k * widthBox k' := by
  simp [widthBox, Fintype.prod_sum_type]

theorem widthBox_le_exp (k : ι → ℝ) : widthBox k ≤ Real.exp (∑ i, (k i - 1)) := by
  rw [Real.exp_sum]
  apply Finset.prod_le_prod₀ (fun _ _ => le_max_left _ _)
  intro i _
  apply max_le (Real.exp_pos _).le
  simpa using Real.add_one_le_exp (k i - 1)

open Filter Topology
namespace Boxed

variable {v : (ι → ℝ) → ℝ}

theorem eq_zero (hv : Boxed v) {k : ι → ℝ} {i : ι} (h : k i ≤ 0) : v k = 0 :=
  le_antisymm ((hv.le k).trans_eq (widthBox_eq_zero h)) (hv.nonneg k)

theorem abs_sub_le (hv : Boxed v) (k k' : ι → ℝ) :
    |v k - v k'| ≤ widthBox (k ⊔ k') - widthBox (k ⊓ k') := by
  refine le_trans ?_ (hv.sub_le (inf_le_left.trans le_sup_left))
  rw [abs_sub_le_iff]
  exact ⟨sub_le_sub (hv.mono le_sup_left) (hv.mono inf_le_right),
    sub_le_sub (hv.mono le_sup_right) (hv.mono inf_le_left)⟩

theorem tendsto_sub {α : Type*} {v : α → (ι → ℝ) → ℝ}
    {l : Filter α} {a b : α → ι → ℝ} {k : ι → ℝ} (hv : ∀ x, Boxed (v x))
    (ha : Tendsto a l (𝓝 k)) (hb : Tendsto b l (𝓝 k)) :
    Tendsto (fun x => v x (a x) - v x (b x)) l (𝓝 0) := by
  apply squeeze_zero_norm' (a := fun x => widthBox (a x ⊔ b x) - widthBox (a x ⊓ b x))
  · exact Eventually.of_forall fun x => (hv x).abs_sub_le _ _
  · have hs : Tendsto (fun x => a x ⊔ b x) l (𝓝 (k ⊔ k)) := tendsto_pi_nhds.2 fun i =>
      (tendsto_pi_nhds.1 ha i).sup_nhds (tendsto_pi_nhds.1 hb i)
    have hi : Tendsto (fun x => a x ⊓ b x) l (𝓝 (k ⊓ k)) := tendsto_pi_nhds.2 fun i =>
      (tendsto_pi_nhds.1 ha i).inf_nhds (tendsto_pi_nhds.1 hb i)
    simpa using ((continuous_widthBox.tendsto _).comp hs).sub ((continuous_widthBox.tendsto _).comp hi)

theorem continuous (hv : Boxed v) : Continuous v := by
  rw [continuous_iff_continuousAt]
  intro k
  rw [ContinuousAt, ←tendsto_sub_nhds_zero_iff]
  exact tendsto_sub (fun _ => hv) tendsto_id tendsto_const_nhds

end Boxed

/-- Given coordinate monotonicity. -/
theorem monotone_of_single [DecidableEq ι] {α : Type*} [Preorder α] {v : (ι → ℝ) → α}
    (h : ∀ k i, ∀ t : ℝ, 0 ≤ t → v k ≤ v (k + Pi.single i t)) :
    Monotone v := by
  intro k k' hk
  have aux (s : Finset ι) : v k ≤ v (s.piecewise k' k) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      apply ih.trans
      have : (insert i s).piecewise k' k = s.piecewise k' k + Pi.single i (k' i - k i) := by
        funext j
        by_cases hj : j = i
        · subst j; simp [hi]
        · simp [hj, Finset.piecewise]
      rw [this]
      exact h _ _ _ (sub_nonneg.mpr (hk i))
  simpa using aux Finset.univ

theorem boxed_of_secant [DecidableEq ι]
    (v : (ι → ℝ) → ℝ) (hn : ∀ k, 0 ≤ v k)
    (he : ∀ [IsEmpty ι] k, v k ≤ 1)
    (hz : ∀ k i, k i ≤ 0 → v k = 0)
    (hs : ∀ k i, ∀ t : ℝ, 0 ≤ t →
      v (k + Pi.single i t) - v k ∈ Set.Icc 0
        (t * widthBox (k ∘ (Subtype.val : {j // j ≠ i} → ι)))) :
    Boxed v := by
  have hu (k : ι → ℝ) : v k ≤ widthBox k := by
    cases isEmpty_or_nonempty ι with
    | inl h => simpa [widthBox] using he k
    | inr h =>
      obtain ⟨i⟩ := h
      rcases le_total (k i) 0 with hi | hi
      · rw [hz k i hi]
        exact widthBox_nonneg _
      let k' := k - Pi.single i (k i)
      have hc : k' ∘ (Subtype.val : {j // j ≠ i} → ι) = k ∘ Subtype.val := by
        funext j
        simp [k', Pi.single_eq_of_ne j.2]
      have h' := (hs k' i (k i) hi).2
      rw [hc, hz k' i (by simp [k']), sub_zero, sub_add_cancel] at h'
      rw [widthBox_del k i, max_eq_right hi]
      exact h'
  refine ⟨hn, hu, monotone_of_single (fun k i t ht => sub_nonneg.mp (hs k i t ht).1), ?_⟩
  have hl : Monotone (fun k => widthBox k - v k) := by
    apply monotone_of_single
    intro k i t ht
    rcases le_total (k i) 0 with hi | hi
    · rw [widthBox_eq_zero hi, hz k i hi, sub_self]
      exact sub_nonneg.mpr (hu _)
    have hc : (k + Pi.single i t) ∘ (Subtype.val : {j // j ≠ i} → ι) = k ∘ Subtype.val := by
      funext j
      simp [Pi.single_eq_of_ne j.2]
    rw [widthBox_del k i, max_eq_right hi, widthBox_del (k + (Pi.single i t : ι → ℝ)) i,
      hc, Pi.add_apply, Pi.single_eq_same, max_eq_right (add_nonneg hi ht)]
    linarith [(hs k i t ht).2]
  intro k k' h
  linarith [hl h]

end OAI.NumberTheory.BSD.C09
