module

public import OAI.NumberTheory.Langlands.DSeries.Aligned
import OAI.NumberTheory.Langlands.UFrame.Saturation

/-!
# Selecting strict cuts

At a fixed threshold q > p, the component lower pieces for aligned approximants
carry at least the total phase mass up to p in the limit (because we have the
sum of measures, and the upper piece has phases ≥q). Diagonalizing q ↓ p,
we get this same estimate; this pins down the atom correctly.
-/

public section

namespace OAI.NumberTheory.Langlands.DSeries

open CategoryTheory Limits Filter Topology

variable {I : Type*} {U : UFrame I} {C : I → TriCat.{0}} (s : DSeries U C)
  {A X B Y : ∀ i, C i}


open MeasureTheory

namespace Aligned

variable {s} {P : ∀ i, Price (C i)} {p q : ℝ} {v : I → ℝ}

private lemma high_iff : s.High p X ↔ (s.τ X).real (Set.Iic p) = 0 := by
  rw [High, ae_iff, measureReal_eq_zero_iff]
  simp [Set.Iic]

private lemma τ_real_cut (h : s.Aligned P X) (v : I → ℝ) (t : Set ℝ) :
    (s.τ X).real t =
      (s.τ (fun i => (P i).upper (v i) (X i))).real t +
      (s.τ (fun i => (P i).lower (v i) (X i))).real t := by
  rw [h.τ_split (Eventually.of_forall fun i => (P i).cut (v i) (X i)),
    Measure.real, Measure.add_apply]
  exact ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)

private lemma lower_fixed (h : s.Aligned P X) (l : p < q) :
    ∀ᶠ i in U.f, (s.τ X).real (Set.Iic p) - (q-p) ≤ (P i).mass ((P i).lower q (X i)) := by
  have hi := s.ge_iff.mp (h.ge_upper tendsto_const_nhds) p l
  apply (h.lower (fun _ => q)).mass.eventually
  apply le_mem_nhds
  rw [h.τ_real_cut (fun _ => q), high_iff.mp hi, zero_add,
    ← (h.lower _).bulk.phaseLaw.mass]
  exact (sub_lt_self _ (sub_pos.mpr l)).trans_le (measureReal_mono (Set.subset_univ _))

private lemma high_upper (h : s.Aligned P X) (hv : Tendsto v U.f (𝓝 p))
    (hc : (s.τ X).real (Set.Iic p) ≤ s.mass (fun i => (P i).lower (v i) (X i))) :
    s.High p (fun i => (P i).upper (v i) (X i)) := by
  rw [h.τ_real_cut v, ← (h.lower _).bulk.phaseLaw.mass] at hc
  apply high_iff.mpr
  apply le_antisymm _ measureReal_nonneg
  refine nonpos_of_add_le_left (hc.trans ?_)
  apply le_of_eq
  apply measureReal_congr
  filter_upwards [h.low_lower hv] with x hx
  exact propext (iff_of_true trivial hx)

variable [U.CI]

/-- Sufficiently slow thresholds give the *strict* upper phase bound on
the upper truncation. Thus for simultaneous choices one can just take max. -/
lemma slow (h : s.Aligned P X) (p : ℝ) :
    ∃ v : I → ℝ, Tendsto v U.f (𝓝 p) ∧ (∀ i, p < v i) ∧
      ∀ w : I → ℝ, Tendsto w U.f (𝓝 p) → (∀ᶠ i in U.f, v i ≤ w i) →
        s.High p (fun i => (P i).upper (w i) (X i)) := by
  obtain ⟨u, _, hu, ht⟩ := exists_seq_strictAnti_tendsto p
  obtain ⟨f, hf, hg⟩ := U.diagonal (fun n => h.lower_fixed (hu n))
  refine ⟨u ∘ f, ht.comp hf, fun i => hu _, fun w hw hle => h.high_upper hw ?_⟩
  have t := ((ht.comp hf).sub_const p).const_sub ((s.τ X).real (Set.Iic p))
  rw [sub_self, sub_zero] at t
  apply le_of_tendsto_of_tendsto t (h.lower w).mass
  filter_upwards [hg, hle] with i hi li
  exact (hi _ le_rfl).trans ((P i).monotone_mass_lower (X i) li)

lemma exists_threshold (h : s.Aligned P X) (p : ℝ) :
    ∃ v : I → ℝ, Tendsto v U.f (𝓝 p) ∧ s.High p (fun i => (P i).upper (v i) (X i)) :=
  let ⟨v, hv, _, g⟩ := h.slow p
  ⟨v, hv, g v hv (Eventually.of_forall fun _ => le_rfl)⟩

end Aligned

variable [U.CI]

lemma cut (p : ℝ) (hx : s.Bulk X) :
    ∃ A B, s.Bulk A ∧ s.Bulk B ∧ s.High p A ∧ s.Low p B ∧
      (∀ i, (C i).ext (A i) (X i) (B i)) ∧ s.τ X = s.τ A + s.τ B := by
  obtain ⟨P, h⟩ := hx.exists_aligned
  obtain ⟨v, hv, g⟩ := h.exists_threshold p
  exact ⟨_, _, (h.upper v).bulk, (h.lower v).bulk, g, h.low_lower hv,
    fun i => ((P i).cut _ _).ext, h.τ_split (Eventually.of_forall fun i => (P i).cut _ _)⟩

lemma orth {p : ℝ} (hx : s.Bulk X) (hy : s.Bulk Y) (hi : s.High p X) (lo : s.Low p Y) :
    ∃ A A' B' B, s.Bulk A ∧ s.Bulk B ∧ s.Neg A' ∧ s.Neg B' ∧
      (∀ i, (C i).ext (A i) (X i) (A' i)) ∧
      (∀ i, (C i).ext (B' i) (Y i) (B i)) ∧
      ∀ i (f : A i ⟶ B i), f = 0 := by
  obtain ⟨P, h⟩ := s.exists_aligned (Set.toFinite {X, Y}) (by simp [hx, hy])
  have hX := h X (by simp)
  have hY := h Y (by simp)
  obtain ⟨v, hv, g⟩ := hY.exists_threshold p
  exact ⟨_, _, _, _, (hX.upper v).bulk, (hY.lower v).bulk,
    hX.neg_lower hv hi, hY.neg_upper lo g,
    fun i => ((P i).cut _ _).ext, fun i => ((P i).cut _ _).ext,
    fun i => (P i).orth ((P i).upper_high _ _) ((P i).lower_low _ _)⟩

lemma exists_aligned_seq {x : ℕ → ∀ i, C i} (hx : ∀ n, s.Bulk (x n)) :
    ∃ P, ∀ n, s.Aligned P (x n) := by
  obtain ⟨f, hf⟩ := UFrame.CI.exists_tendsto U
  obtain ⟨ε, hε, ht⟩ := exists_pos U
  choose P _ hP hm using fun i =>
    (s.d i).approx _ ((Set.finite_Iic (f i)).image fun n => x n i) (hε i)
  refine ⟨P, fun n => s.aligned_of_le ht (hx n) (Eventually.of_forall hP) ?_⟩
  filter_upwards [hf.eventually (eventually_ge_atTop n)] with i hi
  exact hm i _ ⟨n, hi, rfl⟩

omit [U.CI] in
lemma Aligned.low_upper {s : DSeries U C} {P : ∀ i, Price (C i)}
    {p : ℝ} (h : s.Aligned P X) (hx : s.Low p X) (v : I → ℝ) :
    s.Low p (fun i => (P i).upper (v i) (X i)) := by
  rw [Low, h.τ_split (Eventually.of_forall fun i => (P i).cut (v i) (X i)),
    ae_add_measure_iff] at hx
  exact hx.1

omit [U.CI] in
lemma Aligned.trim {s : DSeries U C} {P : ∀ i, Price (C i)}
    {a b b' k : ℝ} (h : s.Aligned P X) (hi : s.High a X)
    (lo : s.Low b X) (l : b < b') (hk : ∀ᶠ i in U.f, (s.d i).K ≤ k) :
    s.Neg (fun i => (P i).lower a (X i)) ∧
    s.Neg (fun i => (P i).upper b' ((P i).upper a (X i))) ∧
    ∀ᶠ i in U.f, (s.d i).base.Ioc (a-k) (b'+k) ((P i).piece a b' (X i)) := by
  refine ⟨h.neg_lower tendsto_const_nhds hi,
    (h.upper _).neg_upper_of_lt tendsto_const_nhds (h.low_upper lo _) l, ?_⟩
  filter_upwards [h.fits, hk] with i f ki
  exact (f.disp.symm.mono ki).ioc ((P i).piece_ioc _ _ _)

end OAI.NumberTheory.Langlands.DSeries
