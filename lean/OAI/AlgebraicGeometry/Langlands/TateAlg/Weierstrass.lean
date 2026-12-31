module

public import OAI.AlgebraicGeometry.Langlands.TateAlg.Distinguished
import OAI.ArithmeticGeometry.Langlands.NA.Improve
import Mathlib.Algebra.Polynomial.Div

/-!
# Weierstrass division in the strict Tate algebra
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.TateAlg

open Filter Topology

variable {A : Type*} [NormedCommRing A] [IsUltrametricDist A]

/-- Strict series supported in degrees `< n`. -/
def low (n : ℕ) : Submodule A (TateAlg Unit A) where
  carrier := {x | ∀ i, n ≤ i → coeffOne i x = 0}
  zero_mem' := by simp
  add_mem' hx hy i hi := by rw [map_add, hx i hi, hy i hi, add_zero]
  smul_mem' a _ hx i hi := by rw [map_smul, hx i hi, smul_zero]

instance [CompleteSpace A] (n : ℕ) : CompleteSpace (low (A := A) n) := by
  refine IsClosed.completeSpace_coe (hs := ?_)
  change IsClosed {x : TateAlg Unit A | ∀ i, n ≤ i → coeffOne i x = 0}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_eq (continuous_coeffOne i) continuous_const

/-- Multiply by `f` and add low terms. -/
def reassemble (n : ℕ) (f : TateAlg Unit A) :
    TateAlg Unit A × low (A := A) n →ₗ[A] TateAlg Unit A where
  toFun p := p.1 * f + p.2.val
  map_add' := by intros; simp [add_mul, add_add_add_comm]
  map_smul' := by intros; simp [smul_add]

lemma reassemble_apply (n : ℕ) (f : TateAlg Unit A) (p) :
    reassemble n f p = p.1 * f + p.2.val := rfl

namespace Distinguished

open ArithmeticGeometry.Langlands

variable [NormOneClass A] {n : ℕ} {f : TateAlg Unit A}

lemma norm_reassemble (hf : Distinguished n f) (p) : ‖reassemble n f p‖ = ‖p‖ :=
  hf.norm_mul_add _ _ p.2.property

lemma isometry_reassemble (hf : Distinguished n f) : Isometry (reassemble n f) :=
  Isometry.of_dist_eq fun p q => by simp [dist_eq_norm_sub, ← map_sub, hf.norm_reassemble]

variable [CompleteSpace A]

open scoped Polynomial

private lemma surjective_poly {p : Polynomial A} (hp : p.Monic) (hdeg : p.degree = n)
    (hd : Distinguished n (ofPolynomial p)) :
    Function.Surjective (reassemble n (ofPolynomial p)) := by
  have : Nontrivial A := ⟨0, 1, fun h => by simpa using congrArg norm h⟩
  intro y
  change y ∈ Set.range _
  refine denseRange_ofPolynomial.induction_on y
    hd.isometry_reassemble.isClosedEmbedding.isClosed_range ?_
  intro q
  have hr := (Polynomial.degree_lt_iff_coeff_zero _ _).mp
    ((Polynomial.degree_modByMonic_lt q hp).trans_eq hdeg)
  refine ⟨⟨ofPolynomial (q /ₘ p), ofPolynomial (q %ₘ p), fun i hi => ?_⟩, ?_⟩
  · rw [coeffOne_ofPolynomial]; exact hr i hi
  · simp only [reassemble_apply]
    rw [← map_mul, mul_comm, ← map_add, add_comm, Polynomial.modByMonic_add_div]

private local instance {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    [IsUltrametricDist E] [IsUltrametricDist F] : IsUltrametricDist (E × F) where
  dist_triangle_max x y z := by
    simp only [Prod.dist_eq]
    rw [max_max_max_comm (dist x.1 y.1)]
    exact max_le_max (IsUltrametricDist.dist_triangle_max ..)
      (IsUltrametricDist.dist_triangle_max ..)

lemma surjective_reassemble (hf : Distinguished n f) : Function.Surjective (reassemble n f) := by
  obtain ⟨p, hp, hdeg, hc⟩ := hf.exists_monic_close
  have hd := hf.close (y := ofPolynomial p) (by rwa [norm_sub_rev])
  intro y
  refine (NA.exists_preimage_of_approx _ hf.isometry_reassemble.continuous
    (norm_nonneg _) hc zero_le_one ?_ y).imp fun _ h => h.2
  intro z
  obtain ⟨x, rfl⟩ := surjective_poly hp hdeg hd z
  rw [hd.norm_reassemble, one_mul]
  refine ⟨x, le_rfl, ?_⟩
  rw [norm_sub_rev, reassemble_apply, reassemble_apply, add_sub_add_right_eq_sub,
    ← mul_sub, mul_comm ‖_ - _‖]
  exact (norm_mul_le ..).trans
    (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _))

/-- Weierstrass division by a distinguished strict series. -/
lemma exists_division (hf : Distinguished n f) (g : TateAlg Unit A) :
    ∃ (q : TateAlg Unit A) (r : Polynomial A),
      g = q * f + ofPolynomial r ∧ r.degree < n := by
  obtain ⟨⟨q,r⟩, rfl⟩ := hf.surjective_reassemble g
  refine ⟨q, truncOne n r, ?_, degree_truncOne_lt ..⟩
  rw [ofPolynomial_truncOne _ _ r.property]
  rfl

omit [CompleteSpace A] in
lemma norm_mul_add_poly (hf : Distinguished n f) (q : TateAlg Unit A)
    (r : Polynomial A) (hr : r.degree < n) :
    ‖q * f + ofPolynomial r‖ = max ‖q‖ ‖ofPolynomial r‖ :=
  hf.norm_mul_add q _ fun i hi => by
    rw [coeffOne_ofPolynomial]
    exact (Polynomial.degree_lt_iff_coeff_zero ..).mp hr i hi

end Distinguished
end OAI.AlgebraicGeometry.Langlands.TateAlg
