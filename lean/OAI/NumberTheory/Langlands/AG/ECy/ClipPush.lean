module

public import OAI.NumberTheory.Langlands.AG.ECy.Clip
public import OAI.NumberTheory.Langlands.AG.ECy.Push

/-!
# Selecting coefficients and proper push
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

open Space

namespace ECy

variable {k : Type} [Field k] [BM (Space k)] [Biv (Space k)] [ChartChow k]
  [ECyAPI k] {X Y : Space k} {n : ℤ}
variable [ChartDimAPI k]
open scoped Classical


section
variable (hx : Charted X) (dx : DimLE X n)
include hx dx

lemma clip_congr {s t : Set X.Pt} (h : ∀ x, HasDim x n → (x ∈ s ↔ x ∈ t))
    (z : ECy X n) : clip s z = clip t z := by
  apply ext_coeff hx dx
  intro x d
  simp only [coeff_clip hx dx _ _ x d, h x d]

lemma clip_add (s : Set X.Pt) (z w : ECy X n) :
    clip s (z+w) = clip s z + clip s w := by
  apply ext_coeff hx dx
  intro x d
  by_cases p : x ∈ s <;> simp [coeff_clip hx dx _ _ x d, p]

lemma clip_zero (s : Set X.Pt) : clip s 0 = (0 : ECy X n) := by
  apply ext_coeff hx dx
  intro x d
  simp [coeff_clip hx dx _ _ x d]

lemma clip_univ (z : ECy X n) : clip Set.univ z = z := by
  apply ext_coeff hx dx
  intro x d
  simp [coeff_clip hx dx _ _ x d]

lemma clip_empty (z : ECy X n) : clip ∅ z = 0 := by
  apply ext_coeff hx dx
  intro x d
  simp [coeff_clip hx dx _ _ x d]

lemma clip_ite (s : Set X.Pt) (p : Prop) [Decidable p]
    (h : ∀ x, HasDim x n → (x ∈ s ↔ p)) (z : ECy X n) :
    clip s z = if p then z else 0 := by
  apply ext_coeff hx dx
  intro x d
  by_cases a : p <;> simp [coeff_clip hx dx _ _ x d, h x d, a]

omit [ChartDimAPI k] in
lemma Effective.clip {z : ECy X n} (hz : Effective z) (s : Set X.Pt) : Effective (clip s z) := by
  intro x d
  rw [coeff_clip hx dx _ _ x d]
  exact ite_nonneg (hz x d) le_rfl

end


lemma clip_push' (hx : Charted X) (hy : Charted Y) {f : Y ⟶ X}
    (hf : PQPProper f) (dx : DimLE X n) (dy : DimLE Y n)
    (s : Set X.Pt) (t : Set Y.Pt)
    (h : ∀ y, HasDim y n → HasDim (ptMap f y) n → (ptMap f y ∈ s ↔ y ∈ t))
    (z : ECy Y n) :
    clip s (push f z) = push f (clip t z) := by
  apply ext_coeff hx dx
  intro x d
  obtain ⟨a,ha⟩ := exists_finset_fiber hx hy dy f x d
  obtain ⟨r,-,e⟩ := coeff_push hx hy hf dx dy x d a ha
  rw [coeff_clip hx dx _ _ x d, e, e]
  split_ifs with hxs
  · refine Finset.sum_congr rfl fun y hy' => ?_
    obtain rfl := (ha y).mp hy'
    have hd := hy.lift_hasDim hx f dy y d
    rw [coeff_clip hy dy _ _ y hd, ite_eq_left ((h y hd d).mp hxs)]
  · refine (Finset.sum_eq_zero fun y hy' => ?_).symm
    obtain rfl := (ha y).mp hy'
    have hd := hy.lift_hasDim hx f dy y d
    rw [coeff_clip hy dy _ _ y hd, ite_eq_right (mt (h y hd d).mpr hxs), mul_zero]

lemma clip_push (hx : Charted X) (hy : Charted Y) {f : Y ⟶ X}
    (hf : PQPProper f) (dx : DimLE X n) (dy : DimLE Y n)
    (s : Set X.Pt) (z : ECy Y n) :
    clip s (push f z) = push f (clip (ptMap f ⁻¹' s) z) :=
  clip_push' hx hy hf dx dy s _ (fun _ _ _ => Iff.rfl) z

lemma clip_range (hx : Charted X) (hy : Charted Y) {f : Y ⟶ X}
    (hf : ClosedImm f) (dx : DimLE X n) (z : ECy X n) :
    clip (Set.range (ptMap f)) z = push f (part f z) := by
  apply ext_coeff hx dx
  intro x d
  rw [coeff_clip hx dx _ _ x d]
  split_ifs with h
  · exact (push_part hx hy hf dx z x h d).symm
  · exact (coeff_push_of_notMem hx hy (.of_closedImm hy hx hf) dx
      (hy.dimLE_immersion hx (ChartDimAPI.closed_immersion hf) dx)
      d h _).symm

end ECy
end OAI.NumberTheory.Langlands.AG
