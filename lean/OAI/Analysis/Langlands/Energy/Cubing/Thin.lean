module

public import OAI.Analysis.Langlands.Energy.MeshLaw
import OAI.Analysis.Langlands.Energy.Cubing.Cost
import OAI.Analysis.Langlands.Energy.Cubing.Coords
import OAI.MeasureTheory.Langlands.BoundaryBasic

/-!
# Thin meshes and patches by slicing into shifted cubes
-/

namespace OAI.Analysis.Langlands.Energy.Cubing

open MeasureTheory.Langlands NumberTheory.Langlands

open Set _root_.MeasureTheory Real

variable (G : Type*) [Group G] [TopologicalSpace G] [IsCompactLie G]
    [MeasurableSpace G] [BorelSpace G]

public lemma thin : Nonempty (ThinMesh G) := by
  classical
  obtain ⟨c⟩ := coordinates G
  obtain ⟨s, hs, A, hA, h⟩ := shift (haarProb G) c.f c.cont.measurable
  obtain ⟨B, hB, hg⟩ := grow hA c.d (Fintype.card (Fin c.m))
  let f (n : ℕ) := bin s (c.d+n) ∘ c.f
  let ft (n) : Fintype (range (f n)) := (bin_finite c.bound s (c.d+n)).fintype
  let e n := (Fintype.equivFin (range (f n))).symm
  let cell n i := {x | f n x = (e n i).1}
  have hn n i : (cell n i).Nonempty := (e n i).2
  have cov n x : ∃ i, x ∈ cell n i := by
    obtain ⟨i, hi⟩ := (e n).surjective ⟨f n x, x, rfl⟩
    exact ⟨i, congrArg Subtype.val hi.symm⟩
  have same n i {x y} (hx : x ∈ cell n i) (hy : y ∈ cell n i) : f n x = f n y :=
    Eq.trans hx (Eq.symm hy)
  refine ⟨⟨_, cell, B, hB, hn, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro n i j ne
    exact Set.disjoint_left.mpr fun x hi hj =>
      ne ((e n).injective (Subtype.ext ((Eq.symm hi).trans hj)))
  · exact fun n => eq_univ_of_forall fun x => mem_iUnion.mpr (cov n x)
  · intro n i
    obtain ⟨x, hx⟩ := hn (n+1) i
    obtain ⟨j, hj⟩ := cov n x
    exact ⟨j, fun y hy =>
      (show f n y = f n x from refine_bin (by omega) (same _ _ hy hx)).trans hj⟩
  · intro n
    have hc : (Fintype.card (range (f n)) : ℝ) ≤ _ := bin_count c.bound hs
    linarith [(hg n).2, Nat.cast_nonneg (α := ℝ) (Fintype.card (range (f n)))]
  · intro n i
    have hm : Measurable (f n) := (measurable_bin ..).comp c.cont.measurable
    refine ⟨hm (measurableSet_singleton _), one_le_pow₀ hB, zero_lt_one, fun {r} hr => ?_⟩
    rw [measureReal_def, Real.rpow_one]
    have hB' : 0 ≤ B := by linarith
    apply (ENNReal.toReal_le_of_le_ofReal (by positivity))
    refine (measure_mono ?_).trans ((h (c.d+n) (2*r) (by positivity)).trans
      (ENNReal.ofReal_le_ofReal ?_))
    · rintro x ⟨z, hz, hf⟩
      rw [frontier_eq_closure_inter_closure] at hf
      let U := {y | dist (c.f x) (c.f y) < 2 * r}
      have hu : IsOpen U := isOpen_lt (continuous_const.dist c.cont) continuous_const
      have hm' : x * LieAlg.exp z ∈ U :=
        ((c.lip x z).trans hz).trans_lt (by linarith)
      obtain ⟨y, hy, ne⟩ : ∃ y ∈ U, f n x ≠ f n y := by
        by_cases hx : f n x = (e n i).1
        · obtain ⟨y, hy, hy'⟩ := _root_.mem_closure_iff.mp hf.2 U hu hm'
          exact ⟨y, hy, fun he => hy' (he.symm.trans hx)⟩
        · obtain ⟨y, hy, hy'⟩ := _root_.mem_closure_iff.mp hf.1 U hu hm'
          exact ⟨y, hy, fun he => hx (he.trans hy')⟩
      exact ⟨fun j => (c.bound _ _).trans (by norm_num), c.f y, le_of_lt hy, ne⟩
    · linarith [mul_le_mul_of_nonneg_right (hg n).1 hr.le]
  · intro n i x hx y hy
    obtain ⟨z, hz, he⟩ := c.small n (dist_bin (same n i hx hy))
    exact ⟨z, by rwa [inv_pow], by rw [he, mul_inv_cancel_left]⟩

public lemma patch : ∃ C : ℝ, 1 ≤ C ∧ ∀ b : ℝ, 1 ≤ b → ∀ g : G, Nonempty (Patch G C b g) := by
  obtain ⟨M⟩ := thin G
  obtain ⟨C, hc, h⟩ := step M.one_le_A
  refine ⟨C, hc, fun b hb g => ?_⟩
  obtain ⟨n, hu, -, hk⟩ := h b hb
  have hav : ∑ _ : Fin (M.N n), exp (-C*b) ≤
      ∑ i, (haarProb G).real (M.cell n i) := by
    apply le_trans _ (measureReal_iUnion_fintype_le _)
    rw [M.cover, probReal_univ, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, neg_mul, exp_neg, mul_inv_le_iff₀ (by positivity), one_mul]
    exact (M.bound n).trans hk
  have : Nonempty (Fin (M.N n)) := ⟨M.index n g⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hav
  obtain ⟨x, hx⟩ := M.nonempty n i
  let a := x * g⁻¹
  have hag : a * g ∈ M.cell n i := by simpa [a] using hx
  refine ⟨⟨_, ((M.thin n i).mono hk).mul_left a, hag, ?_, ?_⟩⟩
  · rwa [measureReal_def, (measurePreserving_mul_left _ a).measure_preimage
      (M.thin n i).measurableSet.nullMeasurableSet]
  · intro y hy
    obtain ⟨z, hz, he⟩ := M.small n i _ hag (a*y) hy
    rw [inv_pow] at hz
    exact ⟨z, hz.trans hu, by rw [mul_assoc] at he; rw [← mul_left_cancel he, inv_mul_cancel_left]⟩

end OAI.Analysis.Langlands.Energy.Cubing
