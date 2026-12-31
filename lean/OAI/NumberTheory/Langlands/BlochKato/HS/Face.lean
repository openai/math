module

public import OAI.NumberTheory.Langlands.BlochKato.HS.BoxMetric
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Squared face bounds from pieces

Toward the proximal pullback HS estimate (SW:X7 and SR:19).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.HS

open Set Function
open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

def cube (n : ℕ) : Set (Fin n → ℝ) := {p | InCube p}

variable {n : ℕ}

lemma cube_eq (n : ℕ) : cube n = Set.univ.pi (fun _ => Set.Icc 0 1) := by
  ext p
  exact ⟨fun h i _ => h i, fun h i => h i (mem_univ _)⟩

lemma compact_cube (n : ℕ) : IsCompact (cube n) := by
  rw [cube_eq]
  exact isCompact_univ_pi fun _ => isCompact_Icc

private lemma volume_cube (n : ℕ) : volume (cube n) = 1 := by
  rw [cube_eq, volume_pi, Measure.pi_pi]; simp

variable {J : Type} [Fintype J]

/-- Estimate a mandatory face difference in one coordinate by summing
piece volumes times their Lipschitz constants in that coordinate. -/
private lemma width_vol (i : Fin n)
    (f : (Fin n → ℝ) → ℝ) (hc : ContinuousOn f (cube n))
    (c : ℝ) (hf : ∀ p, InCube p → c ≤ f (update p i 1) - f (update p i 0))
    (s : J → Set (Fin n → ℝ)) (sm : ∀ j, MeasurableSet (s j)) (hs : cube n ⊆ ⋃ j, s j)
    (K : J → ℝ) (K0 : ∀ j, 0 ≤ K j)
    (hK : ∀ j p t u, update p i t ∈ s j → update p i u ∈ s j →
      dist (f (update p i t)) (f (update p i u)) ≤ K j * dist t u) :
    ENNReal.ofReal c ≤ ∑ j, ENNReal.ofReal (K j) * volume (s j) := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm
    let v (j : J) (y : Fin n → ℝ) := volume ((fun t : ℝ => (t,y)) ⁻¹' (e ⁻¹' (s j)))
    have vm (j : J) : Measurable (v j) :=
      measurable_measure_prodMk_right ((sm j).preimage e.measurable)
    have vi (j : J) : ∫⁻ y, v j y = volume (s j) := by
      rw [← (volume_preserving_piFinSuccAbove (fun _ => ℝ) i).symm.measure_preimage
        (sm j).nullMeasurableSet]
      exact (prod_apply_symm ((sm j).preimage e.measurable)).symm
    calc
      _ = ∫⁻ y, (cube n).indicator (fun _ => ENNReal.ofReal c) y := by
          rw [lintegral_indicator (compact_cube n).measurableSet, setLIntegral_const,
            volume_cube, mul_one]
      _ ≤ ∫⁻ y, ∑ j, ENNReal.ofReal (K j) * v j y := ?_
      _ = _ := by
          rw [lintegral_finsetSum]
          swap; · exact fun j _ => measurable_const.mul (vm j)
          exact Finset.sum_congr rfl fun j _ => by rw [lintegral_const_mul _ (vm j), vi]
    apply lintegral_mono
    intro y
    by_cases hy : y ∈ cube n
    swap; · simp [hy]
    rw [indicator_of_mem hy]
    let p := e (0,y)
    change InCube y at hy
    have hp : InCube p := by
      change InCube (i.insertNth (α := fun _ => ℝ) 0 y)
      refine Fin.succAboveCases i ?_ ?_
      · simp
      · intro j
        simpa using hy j
    have ep (t : ℝ) : e (t,y) = update p i t := by
      change i.insertNth (α := fun _ => ℝ) t y =
        update (i.insertNth (α := fun _ => ℝ) 0 y) i t
      funext k
      refine Fin.succAboveCases i ?_ ?_ k
      · simp
      · intro j
        simp
    let g := fun t => f (update p i t)
    let A := fun j => {t | update p i t ∈ s j}
    have gc : ContinuousOn g (Icc 0 1) :=
      hc.comp ((continuous_const (y := p)).update i continuous_id).continuousOn (fun _ ht => hp.update i ht)
    have cover : Icc (g 0) (g 1) ⊆ ⋃ j, g '' A j := by
      intro z hz
      obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc zero_le_one gc hz
      obtain ⟨j, hj⟩ := mem_iUnion.mp (hs (hp.update i ht))
      exact mem_iUnion.mpr ⟨j, t, hj, rfl⟩
    calc
      _ ≤ volume (Icc (g 0) (g 1)) := by
          rw [Real.volume_Icc]
          exact ENNReal.ofReal_le_ofReal (hf p hp)
      _ ≤ _ := (measure_mono cover).trans ((measure_iUnion_fintype_le ..).trans
        (Finset.sum_le_sum fun j _ => by
          have lip : LipschitzOnWith (K j).toNNReal g (A j) := by
            apply LipschitzOnWith.of_dist_le_mul
            intro x hx y hy
            rw [Real.coe_toNNReal _ (K0 j)]
            exact hK j p x y hx hy
          simpa only [v, preimage, mem_ofPred_eq, ep, hausdorffMeasure_real, ENNReal.rpow_one] using!
            lip.hausdorffMeasure_image_le zero_le_one))

/-- Row Lipschitz bounds on a finite closed cover give a squared face bound.
To see the sharp constant we sum against the *same* distribution on pieces
for each direction: volumes of an arbitrary measurable partition subordinate
to the cover. -/
lemma face_bound (s : J → Set (Fin n → ℝ))
    (cl : ∀ j, IsClosed (s j)) (cover : ⋃ j, s j = cube n)
    (f : Fin n → (Fin n → ℝ) → ℝ) (hc : ∀ i, ContinuousOn (f i) (cube n))
    (c : Fin n → ℝ) (c0 : ∀ i, 0 ≤ c i)
    (hf : ∀ i, c i ≠ 0 → ∀ p, InCube p →
      c i ≤ f i (update p i 1) - f i (update p i 0))
    (E : ℝ)
    (h : ∀ j, ∃ K : Fin n → ℝ, (∀ i, 0 ≤ K i) ∧ ∑ i, K i ^ 2 ≤ E ∧
      ∀ i p t u, update p i t ∈ s j → update p i u ∈ s j →
        dist (f i (update p i t)) (f i (update p i u)) ≤ K i * dist t u) :
    ∑ i, c i ^ 2 ≤ E := by
  choose K K0 hE hK using h
  let : LinearOrder J := IsWellOrder.linearOrder WellOrderingRel
  let := LocallyFiniteOrderBot.ofIic J (fun j => Finset.univ.filter (· ≤ j)) (by simp)
  let w := disjointed s
  have union : ⋃ j, w j = cube n := iUnion_disjointed.trans cover
  have wm (j : J) : MeasurableSet (w j) := by
    unfold w
    rw [disjointed_eq_inter_compl]
    exact (cl j).measurableSet.inter
      (MeasurableSet.iInter (fun k => MeasurableSet.iInter fun _ => (cl k).measurableSet.compl))
  let r j := (volume (w j)).toReal
  have r0 (j : J) : 0 ≤ r j := ENNReal.toReal_nonneg
  have bd (j : J) : volume (w j) ≠ ∞ := by
    apply ne_top_of_le_ne_top _ (measure_mono (subset_iUnion w j))
    rw [union, volume_cube]
    exact ENNReal.one_ne_top
  have one : ∑ j, r j = 1 := by
    have vol := measure_iUnion (μ := volume) (disjoint_disjointed s) wm
    change volume (⋃ j, w j) = ∑' j, volume (w j) at vol
    rw [tsum_fintype] at vol
    unfold r
    rw [← ENNReal.toReal_sum (by exact fun j _ => bd j),
      ← vol, union, volume_cube,
      ENNReal.toReal_one]
  have est (i : Fin n) : c i ≤ ∑ j, K j i * r j := by
    have g j := mul_nonneg (K0 j i) (r0 j)
    have z := Finset.sum_nonneg (s := Finset.univ) fun j _ => g j
    by_cases hi : c i = 0
    · rwa [hi]
    apply (ENNReal.ofReal_le_ofReal_iff z).mp
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => g j)]
    refine (width_vol i _ (hc i) _ (hf i hi) w wm union.ge _ (fun j => K0 j i)
      (fun j p t u ht hu =>
        hK j i p t u (disjointed_subset s j ht) (disjointed_subset s j hu))).trans ?_
    exact Finset.sum_le_sum fun j _ => by
      rw [ENNReal.ofReal_mul (K0 j i), show ENNReal.ofReal (r j) = volume (w j) from
        ENNReal.ofReal_toReal (bd j)]
  calc
    _ ≤ ∑ i, ∑ j, K j i ^ 2 * r j := Finset.sum_le_sum fun i _ => by
      calc
        _ = 2 * c i * c i - c i ^ 2 * (∑ j, r j) := by rw [one]; ring
        _ ≤ _ := by
          refine (sub_le_sub (mul_le_mul_of_nonneg_left (est i)
            (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (c0 i))) le_rfl).trans ?_
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_le_sum fun j _ => by
            linarith only [mul_nonneg (sq_nonneg (c i - K j i)) (r0 j)]
    _ ≤ ∑ j, E * r j := by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun j _ => by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (hE j) (r0 j)
    _ = E := by rw [← Finset.mul_sum, one, mul_one]

end OAI.NumberTheory.Langlands.BlochKato.HS
