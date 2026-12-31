module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Algebra.Order.Round

/-!
Linear volume calculation for cube paving.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.CubeChart

open Set MeasureTheory

variable {d : ℕ}

local notation "V" => Fin d → ℝ

private def grid (t : ℝ) : Set V := {x | ∀ i, ∃ n : ℤ, x i = n * t}

private lemma grid_sep {t : ℝ} (ht : 0 < t) {x y : V}
    (hx : x ∈ grid t) (hy : y ∈ grid t) (h : x ≠ y) : t ≤ ‖x - y‖ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  obtain ⟨n, hn⟩ := hx i
  obtain ⟨m, hm⟩ := hy i
  have : n ≠ m := fun H => hi (by rw [hn, hm, H])
  refine le_trans ?_ (norm_le_pi_norm (x - y) i)
  rw [Pi.sub_apply, Real.norm_eq_abs, hn, hm, ← sub_mul, abs_mul, abs_of_pos ht]
  have : 1 ≤ |n - m| := by rw [le_abs]; omega
  exact le_mul_of_one_le_left ht.le (by exact_mod_cast this)

private lemma grid_round {t : ℝ} (ht : 0 < t) (x : V) :
    ∃ y ∈ grid t, ‖x - y‖ ≤ t / 2 := by
  refine ⟨fun i => round (x i / t) * t, fun i => ⟨_, rfl⟩, ?_⟩
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Pi.sub_apply, Real.norm_eq_abs,
    show x i - round (x i / t) * t = (x i / t - round (x i / t)) * t by
      rw [sub_mul, div_mul_cancel₀ _ ht.ne'],
    abs_mul, abs_of_pos ht]
  nlinarith [abs_sub_round (x i / t)]

/-- Record a finite grid, with quantitative boundary loss. The target is
the L-inverse of a cube; L measures the coordinate discrepancy between
two frames. The grid fits a slightly larger target, and covers by
closed balls about grid points in the tiling coordinates. -/
public structure Pavement (L : V ≃ₗ[ℝ] V) (B a t : ℝ) (n : ℕ) (p : Fin n → V) :
    Prop where
  sep : ∀ i j, i ≠ j → t ≤ ‖p i - p j‖
  fits : ∀ i, ‖L (p i)‖ ≤ (a + B * t) / 2
  cover : ∀ x, ‖L x‖ ≤ a / 2 → ∃ i, ‖x - p i‖ ≤ t / 2
  lower : a ^ d ≤ n * t ^ d
  upper : n * t ^ d ≤ (a + 2 * B * t) ^ d

/-- Fit the ordinary grid around the target. Ball volumes give the counts.
Works also in dimension zero. -/
public lemma pavement {L : V ≃ₗ[ℝ] V} (hL : |LinearMap.det L.toLinearMap| = 1)
    {B a t : ℝ} (hB : 0 < B) (bound : ∀ x, ‖L x‖ ≤ B * ‖x‖)
    (ha : 0 < a) (ht : 0 < t) :
    ∃ n p, Pavement L B a t n p := by
  have shift (x y : V) (h : ‖x - y‖ ≤ t / 2) :
      ‖L y‖ ≤ ‖L x‖ + B * t / 2 := by
    have hy := bound (y - x)
    rw [map_sub, norm_sub_rev y] at hy
    nlinarith [norm_sub_norm_le (L y) (L x)]
  let s := grid t ∩ {y | ‖L y‖ ≤ (a + B * t) / 2}
  have cover (x : V) (hx : ‖L x‖ ≤ a / 2) :
      ∃ y ∈ s, ‖x - y‖ ≤ t / 2 := by
    obtain ⟨y, hy, h⟩ := grid_round ht x
    refine ⟨y, ⟨hy, ?_⟩, h⟩
    rw [mem_ofPred_eq]
    linarith [shift x y h]
  let box := fun b : ℝ => {x | ‖L x‖ ≤ b / 2}
  have vol (b : ℝ) (hb : 0 < b) : volume (box b) = ENNReal.ofReal (b ^ d) := by
    have h : box b = L.toLinearMap ⁻¹' Metric.closedBall 0 (b / 2) := by
      ext
      simp [box]
    have hn : LinearMap.det L.toLinearMap ≠ 0 := by
      intro h
      simp [h] at hL
    rw [h, Measure.addHaar_preimage_linearMap volume hn,
      abs_inv, hL, Real.volume_pi_closedBall _ (by positivity)]
    simp [show 2 * (b / 2) = b by ring]
  have upper (v : Finset V) (hv : (↑v : Set V) ⊆ s) :
      v.card * t ^ d ≤ (a + 2 * B * t) ^ d := by
    let f := fun y : V => Metric.ball y (t / 2)
    have hs : (⋃ y ∈ v, f y) ⊆ box (a + 2 * B * t) := by
      refine iUnion₂_subset fun y hy x hx => ?_
      unfold f at hx
      rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hx
      have hy := (hv hy).2
      rw [mem_ofPred_eq] at hy
      unfold box
      rw [mem_ofPred_eq]
      linarith [shift y x hx.le]
    have hdis : (↑v : Set V).PairwiseDisjoint f := fun _ hx _ hy hn =>
      Metric.ball_disjoint_ball (by
        rw [add_halves, dist_eq_norm]
        exact grid_sep ht (hv hx).1 (hv hy).1 hn)
    have hu := measure_mono (μ := volume) hs
    rw [vol _ (by positivity), measure_biUnion_finset hdis (fun _ _ => measurableSet_ball)] at hu
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_mul (by positivity)]
    simpa [f, Real.volume_pi_ball _ (half_pos ht), show 2 * (t / 2) = t by ring] using hu
  have fin : s.Finite := by
    by_contra hinf
    obtain ⟨m, hm⟩ := exists_nat_gt ((a + 2 * B * t) ^ d / t ^ d)
    obtain ⟨v, hv, rfl⟩ := Set.Infinite.exists_subset_card_eq hinf m
    exact (upper v hv).not_gt ((div_lt_iff₀ (by positivity)).mp hm)
  let v := fin.toFinset
  have vs : ↑v = s := fin.coe_toFinset
  have p (j) := vs.subset (v.equivFin.symm j).property
  refine ⟨v.card, fun j => v.equivFin.symm j,
    ⟨fun i j hn => grid_sep ht (p i).1 (p j).1
      (fun h => hn (v.equivFin.symm.injective (Subtype.ext h))),
    fun i => (p i).2, fun x hx => ?_, ?_, upper v vs.subset⟩⟩
  · obtain ⟨y, hy, h⟩ := cover x hx
    exact ⟨v.equivFin ⟨y, vs.symm.subset hy⟩, by simpa⟩
  · have hs : box a ⊆ ⋃ y ∈ v, Metric.closedBall y (t / 2) := by
      intro x hx
      obtain ⟨y, hy, h⟩ := cover x hx
      exact mem_biUnion (vs.symm.subset hy) (Metric.mem_closedBall.mpr (by rwa [dist_eq_norm]))
    have hl := (measure_mono (μ := volume) hs).trans (measure_biUnion_finset_le v _)
    rw [vol _ ha] at hl
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_mul (by positivity)]
    simpa [Real.volume_pi_closedBall _ (half_pos ht).le, show 2 * (t / 2) = t by ring] using hl

end OAI.NumberTheory.Langlands.CubeChart
