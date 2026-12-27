module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.CallLaw
public import OAI.NumberTheory.BirchSwinnertonDyer.Cone
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Dyadic spreads of Gaussian states

`Spread s I` is a certificate that a selected set `s` admits dyadic-root-like
extension of order indexed by `I`: arbitrary tuples realize ambient states
of Gaussian law isometrically (for mean squared metric), extending
`s` on constant tuples. We show additivity in the ambient CAT cone.

This is the consequence we need of dyadic decomposition by normalized
tensor power. In particular, common refinements **across levels** will
not be necessary. The Gaussian assumption is on **all mixed outputs**.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
open CAT


open ProbabilityTheory
open scoped BigOperators

variable {X : Type*} [Lattice X] [Shifted X] [MetricSpace X] [FiniteArea X] [Zero X]

structure Spread (s : Set X) (I : Type*) [Fintype I] where
  map : (I → X) → X
  diagonal {x} : x ∈ s → map (fun _ => x) = x
  dist_sq {x y} : (∀ i, x i ∈ s) → (∀ i, y i ∈ s) →
    dist (map x) (map y)^2 = 𝔼 i, dist (x i) (y i)^2
  gaussian {x} : (∀ i, x i ∈ s) →
    disp 0 (map x) = gaussianReal 0 (dist 0 (map x)^2).toNNReal

def HasDyadic (s : Set X) : Prop :=
  ∀ k : ℕ, Nonempty (Spread s (Fin (2^k)))

namespace Spread

variable {s : Set X} {I : Type*} [Fintype I] (F : Spread s I)
variable {x y : I → X}

def restrict {s' : Set X} (h : s' ⊆ s) : Spread s' I where
  map := F.map
  diagonal hx := F.diagonal (h hx)
  dist_sq hx hy := F.dist_sq (fun i => h (hx i)) (fun i => h (hy i))
  gaussian hx := F.gaussian (fun i => h (hx i))

lemma norm_sq (h0 : (0 : X) ∈ s) (hx : ∀ i, x i ∈ s) :
    dist 0 (F.map x)^2 = 𝔼 i, dist 0 (x i)^2 := by
  nth_rw 1 [← F.diagonal h0]
  exact F.dist_sq (fun _ => h0) hx

lemma pair_map (h0 : (0 : X) ∈ s) (hx : ∀ i, x i ∈ s) (hy : ∀ i, y i ∈ s) :
    pair (F.map x) (F.map y) = 𝔼 i, pair (x i) (y i) := by
  unfold pair
  rw [F.dist_sq hx hy, F.norm_sq h0 hx, F.norm_sq h0 hy,
    ← Finset.expect_div, Finset.expect_sub_distrib, Finset.expect_add_distrib]

lemma gaussian_expect (h0 : (0 : X) ∈ s) (hx : ∀ i, x i ∈ s) :
    disp 0 (F.map x) = gaussianReal 0 (𝔼 i, dist 0 (x i)^2).toNNReal := by
  rw [F.gaussian hx, F.norm_sq h0 hx]

variable [CAT0 X]

lemma map_mix (t : ℝ) (hx : ∀ i, x i ∈ s) (hy : ∀ i, y i ∈ s)
    (hm : ∀ i, mix t (x i) (y i) ∈ s) :
    F.map (fun i => mix t (x i) (y i)) = mix t (F.map x) (F.map y) := by
  suffices ∀ t : ℝ, t ∈ Set.Icc (0:ℝ) 1 → (∀ i, mix t (x i) (y i) ∈ s) →
      F.map (fun i => mix t (x i) (y i)) = mix t (F.map x) (F.map y) by
    simpa only [mix_clip] using this _ (clip_mem t) (by simpa only [mix_clip])
  intro t ht hm
  apply dist_eq_zero.mp
  apply sq_eq_zero_iff.mp
  apply le_antisymm _ (sq_nonneg _)
  refine (dist_mix_sq_le ht _ _ _).trans (le_of_eq ?_)
  rw [F.dist_sq hm hx, F.dist_sq hm hy, F.dist_sq hx hy, Finset.mul_expect,
    Finset.mul_expect, Finset.mul_expect, ← Finset.expect_add_distrib,
    ← Finset.expect_sub_distrib]
  apply Finset.expect_eq_zero
  intros
  rw [dist_comm, dist_mix_left ht, dist_mix_right ht]
  ring

variable [IsCone X]

lemma map_scale (h0 : (0 : X) ∈ s) (t : ℝ) (hx : ∀ i, x i ∈ s)
    (hs : ∀ i, scale t (x i) ∈ s) :
    F.map (fun i => scale t (x i)) = scale t (F.map x) := by
  rcases le_total t 0 with ht | ht
  · simp only [scale_nonpos ht]
    exact F.diagonal h0
  apply dist_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [dist_sq_pair, dist_zero_scale ht, mul_pow, pair_scale_right ht,
    F.norm_sq h0 hs, F.norm_sq h0 hx, F.pair_map h0 hs hx]
  simp only [dist_zero_scale ht, mul_pow, pair_scale_left ht, pair_self, ← Finset.mul_expect]
  ring

lemma map_plus (h0 : (0 : X) ∈ s) (hx : ∀ i, x i ∈ s) (hy : ∀ i, y i ∈ s)
    (hp : ∀ i, plus (x i) (y i) ∈ s) :
    F.map (fun i => plus (x i) (y i)) = plus (F.map x) (F.map y) := by
  apply dist_eq_zero.mp
  apply sq_eq_zero_iff.mp
  apply le_antisymm _ (sq_nonneg _)
  rw [dist_sq_pair]
  refine (sub_le_sub_left (mul_le_mul_of_nonneg_left (pair_plus ..)
    (by norm_num : (0:ℝ) ≤ 2)) _).trans (le_of_eq ?_)
  rw [dist_zero_plus_sq, F.norm_sq h0 hx, F.norm_sq h0 hy, F.norm_sq h0 hp,
    F.pair_map h0 hx hy, F.pair_map h0 hp hx, F.pair_map h0 hp hy]
  simp only [Finset.mul_expect, ← Finset.expect_add_distrib, ← Finset.expect_sub_distrib]
  apply Finset.expect_eq_zero
  intro i _
  rw [dist_zero_plus_sq, pair_comm (plus ..), pair_plus_same,
    plus_comm, pair_comm (plus ..), pair_plus_same, pair_comm (y i)]
  ring

end Spread

namespace HasDyadic
variable {s : Set X}

lemma restrict (h : HasDyadic s) {s' : Set X} (hs : s' ⊆ s) : HasDyadic s' :=
  fun k => (h k).map (fun F => F.restrict hs)

lemma gaussian (h : HasDyadic s) {x} (hx : x ∈ s) :
    disp 0 x = gaussianReal 0 (dist 0 x^2).toNNReal := by
  let ⟨F⟩ := h 0
  rw [← F.diagonal hx]
  exact F.gaussian (fun _ => hx)

end HasDyadic

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
