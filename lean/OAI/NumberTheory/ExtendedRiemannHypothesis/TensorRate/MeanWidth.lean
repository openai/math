import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Width
import OAI.LinearAlgebra.SpectralBooks.TriangleWidth
import OAI.LinearAlgebra.SpectralBooks.MinkowskiSupport

/-!
# Mean width on arbitrary finite sets

Extend the spectral mean width to the empty set by zero.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open MeasureTheory ProbabilityTheory OAI.LinearAlgebra.SpectralBooks
open scoped Pointwise RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E]
  {S T : Finset E}

theorem W_eq (h : S.Nonempty) : W S = meanWidth S h :=
  dite_eq_left h

@[simp] theorem W_empty : W (∅ : Finset E) = 0 :=
  dite_eq_right Finset.not_nonempty_empty

variable [BorelSpace E]

theorem W_triangle [DecidableEq E] (a b c : E) :
    W {a, b, c} = (dist a b + dist b c + dist c a) / 2 := by
  rw [W_eq (Finset.insert_nonempty ..), meanWidth_triangle]

theorem W_pair [DecidableEq E] (a b : E) : W {a, b} = dist a b := by
  rw [W_eq (Finset.insert_nonempty ..), meanWidth_pair]

@[simp] theorem W_singleton (a : E) : W {a} = 0 := by
  classical
  simpa using W_pair a a

theorem W_le_support (hs : S.Nonempty) (ht : T.Nonempty)
    (h : ∀ g, support S hs g ≤ support T ht g) : W S ≤ W T := by
  rw [W_eq hs, W_eq ht]
  exact mul_le_mul_of_nonneg_left
    (integral_mono (integrable_support ..) (integrable_support ..) h) (Real.sqrt_nonneg _)

private theorem W_le (hs : S.Nonempty) (h : S ⊆ T) : W S ≤ W T :=
  W_le_support hs (hs.mono h) fun _ =>
    Finset.sup'_le _ _ fun _ hx => Finset.le_sup' _ (h hx)

theorem W_nonneg (S : Finset E) : 0 ≤ W S := by
  rcases S.eq_empty_or_nonempty with rfl|⟨a, ha⟩
  · exact le_of_eq W_empty.symm
  · rw [← W_singleton a]
    exact W_le (Finset.singleton_nonempty _) (Finset.singleton_subset_iff.mpr ha)

theorem W_mono (h : S ⊆ T) : W S ≤ W T := by
  rcases S.eq_empty_or_nonempty with rfl|hs
  · rw [W_empty]
    exact W_nonneg T
  · exact W_le hs h

variable [dec : DecidableEq E]

theorem W_add (hs : S.Nonempty) (ht : T.Nonempty) : W (S + T) = W S + W T := by
  cases Subsingleton.elim (show DecidableEq E from fun _ _ => Classical.propDecidable _) dec
  classical
  rw [W_eq (hs.add ht), W_eq hs, W_eq ht]
  exact meanWidth_add ..

omit [BorelSpace E] in
theorem W_image_smul (S : Finset E) {a : ℝ} (ha : 0 ≤ a) :
    W (S.image (a • ·)) = a * W S := by
  cases Subsingleton.elim (show DecidableEq E from fun _ _ => Classical.propDecidable _) dec
  classical
  rcases S.eq_empty_or_nonempty with rfl|hs
  · simp
  · rw [W_eq (hs.image _), W_eq hs]
    exact meanWidth_smul _ _ ha

theorem W_translate (S : Finset E) (a : E) : W (S.image (a + ·)) = W S := by
  rcases S.eq_empty_or_nonempty with rfl|hs
  · simp
  rw [show S.image (a + ·) = {a} + S by
    ext; simp only [Finset.mem_image, Finset.mem_add, Finset.mem_singleton, exists_eq_left],
    W_add (Finset.singleton_nonempty _) hs, W_singleton, zero_add]

omit [BorelSpace E] in
theorem W_union_of_subset (hs : S.Nonempty)
    (ht : (T : Set E) ⊆ convexHull ℝ (S : Set E)) : W (S ∪ T) = W S := by
  cases Subsingleton.elim (show DecidableEq E from fun _ _ => Classical.propDecidable _) dec
  classical
  rw [W_eq (hs.mono Finset.subset_union_left), W_eq hs]
  exact meanWidth_union_of_subset_convexHull _ ht

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
