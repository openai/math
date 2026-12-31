module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.Basin
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.DenseClosed
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Analysis.Normed.Algebra.Ultra
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.Analysis.Normed.Field.Instances

/-!
# Existence when the value group is divisible.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues

open ArithmeticGeometry.Langlands.RootCriterion

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {L : Type} [NormedField L] [IsUltrametricDist L]

open UniformSpace

private def denseSame (i : K →+* L) (hi : ∀ a, ‖i a‖ = ‖a‖) (hd : DenseRange i) : Same K L where
  i := i
  iso := hi
  value x := by
    by_cases hx : x = 0
    · exact ⟨0, by rw [hx, norm_zero, norm_zero]⟩
    obtain ⟨a,ha⟩ := hd.exists_dist_lt x (norm_pos_iff.mpr hx)
    rw [dist_eq_norm_sub] at ha
    refine ⟨a, ?_⟩
    rw [← hi]
    have h₁ := IsUltrametricDist.norm_add_le_max (x - i a) (i a)
    have h₂ := IsUltrametricDist.norm_add_le_max (i a - x) x
    rw [sub_add_cancel] at h₁ h₂
    rw [norm_sub_rev] at h₂
    exact le_antisymm (h₂.trans (max_le ha.le le_rfl)) ((le_max_iff.mp h₁).resolve_left ha.not_ge)

omit [IsUltrametricDist K] [IsUltrametricDist L] in
private abbrev via (s : Same K L) : NontriviallyNormedField L :=
  { (inferInstance : NormedField L) with
    non_trivial := by
      obtain ⟨x,hx⟩ := NormedField.exists_one_lt_norm K
      exact ⟨s.i x, by rw [s.iso]; exact hx⟩ }

private lemma viaCompletion
    (h : ∀ (L : Type) [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L]
      (s : Same K L), DenseRange s.i → Nonempty (Basin L)) :
    Nonempty (Basin K) := by
  have : IsUltrametricDist (Completion K) := IsUltrametricDist.of_normedAlgebra K
  let s := denseSame (algebraMap K (Completion K)) (norm_algebraMap' _) Completion.denseRange_coe
  let := via s
  exact (h _ s Completion.denseRange_coe).map (Basin.pre s)

private lemma viaClosed [IsAlgClosed K] : Nonempty (Basin K) := by
  apply viaCompletion
  intro L _ _ _ s hd
  have := closed_of_dense s.i s.iso hd
  exact ⟨{ L := L
           same := ⟨RingHom.id _, fun _ ↦ rfl, fun x ↦ ⟨x, rfl⟩⟩ }⟩

variable {F : Type} [NontriviallyNormedField F] [IsAlgClosed F]

private def algSame [CompleteSpace K] (s : Same F K)
    (L : Type) [NormedField L] [NormedAlgebra K L] [Algebra.IsAlgebraic K L] : Same K L where
  i := algebraMap _ _
  iso := norm_algebraMap' _
  value x := by
    have h := norm_eval_minpoly x (0 : K)
    rw [map_zero, sub_zero] at h
    have hn := minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral (R := K) x)
    obtain ⟨a,ha⟩ := s.value ((minpoly K x).eval 0)
    obtain ⟨b,rfl⟩ := IsAlgClosed.exists_pow_nat_eq a hn
    refine ⟨s.i b, ?_⟩
    rw [s.iso]
    rw [norm_pow, h] at ha
    exact (pow_left_strictMonoOn₀ hn.ne').injOn (norm_nonneg b) (norm_nonneg x) ha

private lemma viaComplete [CompleteSpace K] (s : Same F K) : Nonempty (Basin K) := by
  let := spectralNorm.nontriviallyNormedField K (AlgebraicClosure K)
  let := spectralNorm.normedAlgebra K (AlgebraicClosure K)
  have : IsUltrametricDist (AlgebraicClosure K) := IsUltrametricDist.of_normedAlgebra K
  exact viaClosed.map (Basin.pre (algSame s (AlgebraicClosure K)))

lemma Basin.exists (s : Same F L) : Nonempty (Basin L) := by
  let := via s
  exact viaCompletion (fun _ _ _ _ t _ ↦ viaComplete (s.trans t))
