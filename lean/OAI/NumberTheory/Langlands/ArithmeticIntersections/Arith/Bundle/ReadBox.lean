module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ReadFinite
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import OAI.NumberTheory.Langlands.RectReads

/-!
# Debit bound for reading through a real box

If the pointwise active cut depends continuously and monotonically
on a finite tuple of passive real readings in a box, is rational, and
its debit varies continuously, the product cut is rational of debit at
most the integral. Via finite discretizations.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

open Filter MeasureTheory
open scoped Topology

variable {R : Arith} [R.Coherent] {X Y : R.Bundle}
    {Ω : Type} [Preorder Ω] [MeasurableSpace Ω] {G : Grid Ω Y.Cut}

variable {ι : Type} [Finite ι]

private lemma approx_box {μ : Measure Ω} {c : ι → ℝ} {u : Ω → ι → ℝ}
    (hu : Measurable u) (ho : Monotone u)
    (hb : ∀ᵐ ω ∂μ, u ω ∈ Set.Icc 0 c) :
    ∃ f : ℕ → Ω → ι → ℝ, (∀ n, Measurable (f n) ∧ Monotone (f n) ∧
      (Set.range (f n)).Finite) ∧
      ∀ᵐ ω ∂μ, (∀ n, f n ω ∈ Set.Icc 0 (u ω)) ∧
        Tendsto (fun n => f n ω) atTop (𝓝 (u ω)) := by
  let k (n : ℕ) (t : ℝ) := ⌊t*((n:ℝ)+1)⌋₊
  let q (n m : ℕ) := m/((n:ℝ)+1)
  have mk n : Monotone (k n) := fun _ _ h =>
    Nat.floor_mono (mul_le_mul_of_nonneg_right h (by positivity))
  have mq n : Monotone (q n) := fun _ _ h =>
    div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)
  refine ⟨fun n ω i => q n (k n (min (u ω i) (c i))), fun n => ⟨?_, ?_, ?_⟩, ?_⟩
  · exact Measurable.of_eval fun i =>
      ((mq n).comp (mk n)).measurable.comp
        (((measurable_pi_apply i).comp hu).min measurable_const)
  · exact fun _ _ h i => mq n (mk n (min_le_min (ho h i) le_rfl))
  · apply (Set.Finite.pi' (fun i => (Set.finite_Iic (k n (c i))).image (q n))).subset
    rintro _ ⟨ω,rfl⟩ i
    exact ⟨_,mk n (min_le_right _ _),rfl⟩
  · filter_upwards [hb] with ω hω
    simp only [min_eq_left (hω.2 _)]
    have hi n i : q n (k n (u ω i)) ≤ u ω i :=
      (div_le_iff₀ (by positivity)).mpr (Nat.floor_le (mul_nonneg (hω.1 i) (by positivity)))
    refine ⟨fun n => ⟨fun i => ?_,hi n⟩, tendsto_pi_nhds.mpr fun i => ?_⟩
    · exact div_nonneg (Nat.cast_nonneg _) (by positivity)
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hi n i)),
      sub_le_iff_le_add', ← add_div]
    exact (le_div_iff₀ (by positivity)).mpr (Nat.lt_floor_add_one _).le

private lemma reads_rk_tendsto {g : Ω → X.Cut} {z : (X.tensor Y).Cut}
    {f : ℕ → Ω → X.Cut} {y : ℕ → (X.tensor Y).Cut}
    (hf : ∀ n, (X.reader Y G).Reads (f n) (y n)) (hg : (X.reader Y G).Reads g z)
    (h : ∀ᵐ ω ∂G.law, Tendsto (fun n => f n ω) atTop (𝓝 (g ω))) :
    Tendsto (fun n => rk (y n)) atTop (𝓝 (rk z)) := by
  simp_rw [fun n => (hf n).rk_eq, hg.rk_eq]
  refine tendsto_integral_of_dominated_convergence (fun _ => rk (⊤ : X.Cut))
    (fun n => (hf n).integrable.aestronglyMeasurable) (integrable_const _) (fun _ => ?_)
    (h.mono fun _ hω => (continuous_rk.tendsto _).comp hω)
  exact .of_forall fun ω => by
    rw [Real.norm_of_nonneg (rk_nonneg _)]
    exact rk_mono le_top

variable {c : ι → ℝ} {F : (ι → ℝ) → X.Cut} {u : Ω → ι → ℝ}

private lemma exists_finite_read (hm : Monotone F)
    (hu : Measurable u) (ho : Monotone u) (hr : (Set.range u).Finite) (G : Grid Ω Y.Cut) :
    ∃ y, (X.reader Y G).Reads (fun ω => F (u ω)) y := by
  have := hr.countable.to_subtype
  refine RectReader.exists_reads (fun i : Set.range u => F i)
    (fun i => {ω | i.val ≤ u ω})
    (fun i => ⟨measurableSet_le measurable_const hu, fun _ _ h h' => le_trans h' (ho h)⟩)
    (.of_forall fun ω => ?_)
  exact le_antisymm (le_iSup₂_of_le ⟨_,ω,rfl⟩ (le_refl (u ω)) le_rfl) (iSup₂_le fun _ h => hm h)

lemma ClearGrid.debit_read_le (hc : Y.ClearGrid G) (hm : Monotone F)
    (hF : ContinuousOn F (Set.Icc 0 c))
    (hr : ∀ a ∈ Set.Icc 0 c, X.Rational (F a))
    (hd : ContinuousOn (fun a => X.debit (F a)) (Set.Icc 0 c))
    (hu : Measurable u) (ho : Monotone u) (hb : ∀ᵐ ω ∂G.law, u ω ∈ Set.Icc 0 c)
    {z} (hz : (X.reader Y G).Reads (fun ω => F (u ω)) z) :
    (X.tensor Y).Rational z ∧
    (X.tensor Y).debit z ≤ ∫ ω, X.debit (F (u ω)) ∂G.law := by
  obtain ⟨f,hf,h⟩ := approx_box hu ho hb
  choose y hy using fun n =>
    exists_finite_read hm (hf n).1 (hf n).2.1 (hf n).2.2 G
  have hbox : ∀ᵐ ω ∂G.law, ∀ n, f n ω ∈ Set.Icc 0 c := by
    filter_upwards [h,hb] with ω hw hw' n
    exact ⟨(hw.1 n).1,(hw.1 n).2.trans hw'.2⟩
  have ht : ∀ᵐ ω ∂G.law, Tendsto (fun n => f n ω) atTop (𝓝[Set.Icc 0 c] (u ω)) := by
    filter_upwards [h,hbox] with ω hw hw' using tendsto_nhdsWithin_iff.mpr ⟨hw.2,.of_forall hw'⟩
  have hle n : y n ≤ z :=
    ((hy n).le_iff hz).mpr (h.mono fun _ hw => hm (hw.1 n).2)
  have ty : Tendsto y atTop (𝓝 z) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    change Tendsto (fun n => rdist (y n) z) _ _
    simp_rw [rdist_of_le (hle _)]
    rw [← sub_self (rk z)]
    exact tendsto_const_nhds.sub (reads_rk_tendsto hy hz ((hb.and ht).mono fun _ hw =>
      (hF _ hw.1).tendsto.comp hw.2))
  have hbills n : X.ReadsBill Y G (fun ω => F (f n ω)) (y n) :=
    hc.readsBill (hy n)
      (by change (Set.range (F ∘ f n)).Finite; rw [Set.range_comp]; exact (hf n).2.2.image _)
      (hbox.mono fun _ hw => hr _ (hw n))
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hd
  apply debit_limit ty
    (tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun n => (hbills n).integrable.aestronglyMeasurable) (integrable_const _)
      (fun n => hbox.mono fun _ hw => hC _ (hw n))
      ((hb.and ht).mono fun _ hw => (hd _ hw.1).tendsto.comp hw.2))
  exact .of_forall fun n => ⟨(hbills n).rational,(hbills n).debit.le⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
