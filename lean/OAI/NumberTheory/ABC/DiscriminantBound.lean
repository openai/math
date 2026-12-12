module

public import OAI.NumberTheory.ABC.LogRootDiscriminant
import OAI.NumberTheory.Transcendence.Arith.Gauge.Det
import OAI.NumberTheory.Transcendence.Arith.Gauge.NF

/-!
# Bounding the discriminant with a basis of small house

A rational basis of algebraic integers with all conjugates bounded by
`exp A` gives a bound for the field discriminant via the trace pairing.
The change of basis argument follows Mathlib's
`Algebra.discr_eq_discr_of_toMatrix_coeff_isIntegral`.
-/

noncomputable section

namespace OAI.NumberTheory.ABC

open NumberField OAI.NumberTheory.Transcendence.Arith Module Real

variable {K : Type*} [Field K] [NumberField K]
local notation "n" => finrank ℚ K

private def gram (x y : Fin n → K) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => Algebra.trace ℚ K (x i * y j)

private lemma gram_self_det (x : Fin n → K) :
    (gram x x).det = Algebra.discr ℚ x := rfl

private lemma trace_le {x : K} {A : ℝ} (h : ∀ v : InfinitePlace K, v x ≤ exp A) :
    ‖Algebra.trace ℚ K x‖ ≤ exp (log n + A) := by
  rw [← norm_algebraMap' ℂ, trace_eq_sum_embeddings, exp_add,
    exp_log (by exact_mod_cast Module.finrank_pos)]
  refine (norm_sum_le ..).trans ?_
  exact (Finset.sum_le_sum (fun σ _ => h (InfinitePlace.mk σ.toRingHom))).trans_eq (by
    simp [AlgHom.card])

private lemma gram_det_bound {x y : Fin n → K}
    (hx : ∀ i, IsIntegral ℤ (x i)) (hy : ∀ i, IsIntegral ℤ (y i))
    {A : ℝ} (ha : ∀ i (v : InfinitePlace K), v (x i) ≤ exp A)
    {B : Fin n → ℝ} (hb : ∀ i (v : InfinitePlace K), v (y i) ≤ exp (B i)) :
    ∃ d : ℤ, (d : ℚ) = (gram x y).det ∧
      |(d : ℝ)| ≤ exp (n * (2 * log n + A) + ∑ i, B i) := by
  have hi : IsIntegral ℤ (gram x y).det :=
    IsIntegral.det (fun i j => Algebra.isIntegral_trace ((hx i).mul (hy j)))
  obtain ⟨d, hd⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  change (d : ℚ) = _ at hd
  refine ⟨d, hd, ?_⟩
  obtain ⟨w⟩ : Nonempty (InfinitePlace ℚ) := inferInstance
  have aw (r : ℚ) : Gauge.abv (Place.inf w) r = ‖r‖ := by
    rw [Gauge.abv_place]
    change w r = _
    simpa only [Rat.cast_id] using w.map_ratCast r
  have g := Gauge.abv_det_le (Gauge.isSeminorm_abv (Place.inf w)) (gram x y)
    (fun _ => log n + A) B (by
      intro i j
      rw [aw, add_assoc]
      refine trace_le (fun v => ?_)
      rw [map_mul, exp_add]
      exact mul_le_mul (ha i v) (hb j v) (v.val.nonneg _) (exp_pos _).le)
  rw [aw, ← hd, Gauge.arch_eq (by rfl), Fintype.card_fin, Finset.sum_const] at g
  convert g using 1
  · simp [Int.norm_eq_abs]
  · simp
    ring_nf

/-- Absolute discriminant of an integral lattice basis (not necessarily of
the full lattice) dominates that of the field. -/
private lemma abs_field_discr_le (b : Basis (Fin n) ℚ K)
    (h : ∀ i, IsIntegral ℤ (b i)) :
    |(discr K : ℚ)| ≤ |Algebra.discr ℚ b| := by
  classical
  let e := b.indexEquiv (integralBasis K)
  let c := b.reindex e
  let P := (integralBasis K).toMatrix c
  have key : Algebra.discr ℚ b = P.det ^ 2 * discr K := by
    calc
      _ = Algebra.discr ℚ c := by rw [show c = b.reindex e from rfl, Basis.coe_reindex,
        Algebra.discr_reindex]
      _ = _ := by
        rw [coe_discr, ← Algebra.discr_of_matrix_vecMul]
        unfold P
        rw [Basis.toMatrix_map_vecMul]
  have hi : IsIntegral ℤ P.det := by
    apply IsIntegral.det
    intro i j
    let x : 𝓞 K := ⟨c j, by unfold c; rw [Basis.reindex_apply]; exact h _⟩
    unfold P
    rw [Basis.toMatrix_apply]
    change IsIntegral ℤ ((integralBasis K).repr (algebraMap (𝓞 K) K x) i)
    rw [integralBasis_repr_apply]
    exact isIntegral_algebraMap
  obtain ⟨d, hd⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  change (d : ℚ) = _ at hd
  rw [← hd] at key
  have nd : d ≠ 0 := fun h => Algebra.discr_not_zero_of_basis ℚ b (by simp [key, h])
  rw [key, abs_mul, abs_pow]
  exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀
    (by exact_mod_cast Int.one_le_abs nd))

variable (b : Basis (Fin (finrank ℚ K)) ℚ K) (h : ∀ i, IsIntegral ℤ (b i)) {A : ℝ}
  (ha : ∀ i (v : InfinitePlace K), v (b i) ≤ exp A)
include h ha

private lemma determinant :
    ∃ D : ℤ, (D : ℚ) = Algebra.discr ℚ b ∧
      |(D : ℝ)| ≤ exp (n * (2 * log n + 2 * A)) := by
  obtain ⟨D, hD, g⟩ := gram_det_bound h h ha (B := fun _ => A) ha
  refine ⟨D, hD.trans (gram_self_det b), ?_⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at g
  convert g using 2
  ring

public lemma logRootDiscriminant_le_of_basis : logRootDiscriminant K ≤ 2 * log n + 2 * A := by
  obtain ⟨D, hD, g⟩ := determinant b h ha
  rw [logRootDiscriminant, div_le_iff₀' (by exact_mod_cast Module.finrank_pos),
    log_le_iff_le_exp (abs_pos.mpr (by exact_mod_cast discr_ne_zero K))]
  have hd := abs_field_discr_le b h
  rw [← hD] at hd
  exact le_trans (by exact_mod_cast hd) g

end OAI.NumberTheory.ABC
