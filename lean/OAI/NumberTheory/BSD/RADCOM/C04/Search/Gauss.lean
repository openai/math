module

public import OAI.NumberTheory.ShaFiniteness.Flags.Basic
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! Gaussian lift interface for common restriction.
Both tapes are in probability units. Tuple domains require only powers of two.
Distances and single-flag marginals suffice here; joint Gaussian laws
on cone-flats are derived separately.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Find

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness ProbabilityTheory
open scoped BigOperators

universe u
variable [FlagTheory.{u}]

/-- A tuple lift from one tape to another. -/
structure Tape (L R : Type u) [RankLat L] [RankLat R] (ι : Type*) [Fintype ι] where
  lift : (ι → F L) → F R
  zero : lift 0 = 0
  metric (x y) : dist (lift x) (lift y) ^ 2 = 𝔼 i, dist (x i) (y i) ^ 2
  tail (x t) : len (cut (lift x) t) =
    (gaussianReal 0 (size (lift x) ^ 2).toNNReal).real (Set.Ici t)

variable {L R : Type u} [RankLat L] [RankLat R]

/-- The one-flag lift has tuple extensions (no compatibility required except
on constant tuples). -/
structure IsGauss (G : F L → F R) : Prop where
  one : total L = 1
  two : total R = 1
  tapes (k : ℕ) : ∃ T : Tape L R (Fin (2 ^ k)), ∀ x, T.lift (fun _ => x) = G x

variable {G : F L → F R} (h : IsGauss G)
include h

lemma IsGauss.zero : G 0 = 0 := by
  obtain ⟨T, hT⟩ := h.tapes 0
  exact (hT 0).symm.trans T.zero

lemma IsGauss.map_dist (x y) : dist (G x) (G y) = dist x y := by
  obtain ⟨T, hT⟩ := h.tapes 0
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [← hT, ← hT, T.metric, Fintype.expect_const]

lemma IsGauss.map_size (x) : size (G x) = size x := by
  rw [← dist_origin, ← h.zero, h.map_dist, dist_origin]

lemma IsGauss.tail (x t) :
    len (cut (G x) t) = (gaussianReal 0 (size x ^ 2).toNNReal).real (Set.Ici t) := by
  obtain ⟨T, hT⟩ := h.tapes 0
  rw [← hT, T.tail, hT, h.map_size]

lemma IsGauss.sim (x y) : dist (G x) (G y) = 1 * dist x y :=
  (h.map_dist _ _).trans (one_mul _).symm

lemma IsGauss.map_pair (x y) : pair (G x) (G y) = pair x y := by
  rw [pair, h.map_dist, h.map_size, h.map_size, pair]

lemma IsGauss.map_cadd (x y) : G (cadd x y) = cadd (G x) (G y) :=
  similarity_cadd h.zero h.sim x y

lemma IsGauss.map_dil (x t) : G (dil t x) = dil t (G x) :=
  similarity_dil h.zero h.sim x t

end OAI.NumberTheory.BSD.RADCOM.Find
