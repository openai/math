module

public import OAI.NumberTheory.ShaFiniteness.Flags.Canonical
public import Mathlib.Probability.Distributions.Gaussian.Real

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C04.G

open ShaFiniteness HeckeWeil.AR MeasureTheory ProbabilityTheory

variable {L J : Type*} [RankLat L] [RankLat J] {r : ℕ}

/-- Isometric Gaussian lift: metric isometry fixing zero with centered-normal scores. -/
structure IsoGauss (G : F L → F J) : Prop where
  zero : G 0 = 0
  dist_eq x y : dist (G x) (G y) = dist x y
  rank : total J = 1
  tail x t : len (cut (G x) t) =
    (gaussianReal 0 (Real.toNNReal (size x ^ 2))).real (Set.Ici t)

/-- The tuple version (metric from mean squared distance). -/
structure IsoGaussPi (G : (Fin r → F L) → F J) : Prop where
  zero : G 0 = 0
  dist_sq x y : dist (G x) (G y) ^ 2 = (∑ i, dist (x i) (y i) ^ 2) / r
  rank : total J = 1
  tail x t : len (cut (G x) t) =
    (gaussianReal 0 (Real.toNNReal ((∑ i, size (x i) ^ 2) / r))).real (Set.Ici t)

namespace IsoGauss
variable {G : F L → F J} (h : IsoGauss G)
include h

lemma sim x y : dist (G x) (G y) = 1 * dist x y := by rw [one_mul, h.dist_eq]
lemma map_dil x t : G (dil t x) = dil t (G x) := similarity_dil h.zero h.sim x t
lemma map_cadd x y : G (cadd x y) = cadd (G x) (G y) := similarity_cadd h.zero h.sim x y
lemma pair_eq x y : pair (G x) (G y) = pair x y := by
  rw [similarity_pair h.zero h.sim, one_pow, one_mul]
lemma size_eq x : size (G x) = size x := by rw [similarity_size h.zero h.sim, one_mul]

end IsoGauss

namespace IsoGaussPi
variable {G : (Fin r → F L) → F J} (h : IsoGaussPi G)
include h

lemma diag (hr : 0 < r) : IsoGauss (fun x => G (fun _ => x)) := by
  have e (a : ℝ) : (∑ _i : Fin r, a) / r = a := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel_left₀ _ (show (r : ℝ) ≠ 0 by positivity)]
  refine ⟨h.zero, fun x y => ?_, h.rank, fun x t => ?_⟩
  · apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [h.dist_sq, e]
  · rw [h.tail, e]

lemma size_sq x : size (G x) ^ 2 = (∑ i, size (x i) ^ 2) / r := by
  simpa only [h.zero, size, Pi.zero_apply] using h.dist_sq x 0

lemma pair_eq x y : pair (G x) (G y) = (∑ i, pair (x i) (y i)) / r := by
  simp only [pair, h.dist_sq, h.size_sq, ← Finset.sum_div, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  ring

lemma map_dil x t : G (fun i => dil t (x i)) = dil t (G x) := by
  rcases le_total t 0 with ht | ht
  · simp only [dil_nonpos ht]
    exact h.zero
  apply dist_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [dist_sq_eq, h.size_sq, size_dil ht, mul_pow, h.size_sq, pair_dil_right ht, h.pair_eq]
  simp only [pair_dil_left ht, size_dil ht, pair_self, mul_pow, ← Finset.mul_sum]
  ring

lemma map_cadd x y : G (fun i => cadd (x i) (y i)) = cadd (G x) (G y) := by
  apply eq_cadd
  rw [pair_comm (G x) (G (fun i => cadd (x i) (y i))), pair_comm (G y)]
  simp only [h.size_sq, h.pair_eq, size_sq_cadd, pair_cadd_left, pair_cadd_right,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  apply le_of_eq
  ring

lemma cone {q : Fin r → Set (F L)} (hq : ∀ i, ConeFlat (q i)) :
    ConeFlat (G '' {x | ∀ i, x i ∈ q i}) where
  zero_mem := ⟨0, fun i => (hq i).zero_mem, h.zero⟩
  dil_mem := by
    rintro _ ⟨x, hx, rfl⟩ t
    exact ⟨_, fun i => (hq i).dil_mem (hx i) t, h.map_dil x t⟩
  cadd_mem := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨_, fun i => (hq i).cadd_mem (hx i) (hy i), h.map_cadd x y⟩
  linear := by
    rintro _ _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ⟨z, hz, rfl⟩
    rw [← h.map_cadd, h.pair_eq, h.pair_eq, h.pair_eq, ← add_div, ← Finset.sum_add_distrib]
    exact congrArg (· / (r : ℝ)) (Finset.sum_congr rfl
      fun i _ => (hq i).linear (hx i) (hy i) (hz i))

end IsoGaussPi

end OAI.NumberTheory.BSD.C04.G
