module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Bundle

/-!
# Score bins
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal

open OC Filter

variable {s : Scale} {X : Space s} {ι : Type}

structure Bins (v : ι → Scores X) (δ : ℝ) where
  Color : Type
  [finite : Finite Color]
  color : ∀ k, X.basis k → Color
  lo : ι → Color → ℝ
  good (i : ι) : ∀ᶠ k in s.U, ∀ a,
    (v i).val k a ∈ Set.Icc (lo i (color k a)) (lo i (color k a) + δ)

attribute [instance] Bins.finite

variable {δ : ℝ}

private lemma grid (v : Scores X) (h : 0 < δ) :
    ∃ F : Finset ℝ, ∃ r : ∀ k, X.basis k → F, ∀ᶠ k in s.U, ∀ a,
      v.val k a ∈ Set.Icc (r k a : ℝ) ((r k a : ℝ) + δ) := by
  classical
  obtain ⟨C,hC⟩ := v.bound
  have hc : IsCompact (Set.Icc (-C) C) := isCompact_Icc
  obtain ⟨F,hF⟩ := hc.elim_finite_subcover (fun x => Set.Ioo x (x + δ)) (fun _ => isOpen_Ioo)
    (fun x _ => Set.mem_iUnion.mpr ⟨x - δ/2, by constructor <;> linarith⟩)
  have hr (x) : ∃ y : ↥(insert 0 F), |x| ≤ C → x ∈ Set.Icc (y : ℝ) ((y : ℝ) + δ) := by
    by_cases hx : |x| ≤ C
    · obtain ⟨y,hy,h₁,h₂⟩ := Set.mem_iUnion₂.mp (hF (abs_le.mp hx))
      exact ⟨⟨y, Finset.mem_insert_of_mem hy⟩, fun _ => ⟨h₁.le,h₂.le⟩⟩
    · exact ⟨⟨0, Finset.mem_insert_self ..⟩, fun h => (hx h).elim⟩
  choose r hr using hr
  exact ⟨_, fun k a => r (v.val k a), hC.mono fun _ h a => hr _ (h a)⟩

lemma exists_bins [Finite ι] (v : ι → Scores X) (h : 0 < δ) : Nonempty (Bins v δ) := by
  choose F r hr using fun i => grid (v i) h
  exact ⟨{
    Color := (i : ι) → F i
    color k a i := r i k a
    lo i c := c i
    good := hr
  }⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal
