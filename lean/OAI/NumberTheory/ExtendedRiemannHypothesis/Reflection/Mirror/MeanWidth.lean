import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.WidthLaw
import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Patch
import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.PriceLaws
import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.CopyLaw
import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Placement
-- For widths of finite sets and their submodularity (`Rates.wid`):
import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.FlatLaw

/-!
# Widths: discharging `WidthLaw` via TensorRate

Uses the same pair and triple calculation as `TensorRate.Rates.wid_laws`
(`TensorRate.FlatLaw`), here globally.
-/

noncomputable section

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
open scoped Classical

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror

private def rates [PriceCorrespondence] {K X : Type} [Field K] (p : Price K X) : Rates K X :=
  ⟨_, PriceCorrespondence.rates p⟩

private lemma eq_width [PriceCorrespondence] {K X I : Type} [Field K] [Finite I] (p : Price K X)
    (A : Finset X) (f : I → X) (hf : Set.range f = A) :
    wid p A = p.width f :=
  (rates p).wid_eq id f hf

/-- Our width API follows from TensorRate. -/
theorem widLaw_of_rates [PriceCorrespondence] [Placements] [LabelCopyBound]
    (tri : TriangleWidthLaw) (fl : FlatLaw) : WidthLaw where
  eq_width := eq_width
  mono p := (rates p).wid_mono id
  submod := by
    intro K X _ dec
    cases Subsingleton.elim (show DecidableEq X from fun _ _ => Classical.propDecidable _) dec
    intro p A B h
    exact (rates p).wid_submodular id h
  pair p x y := by
    rw [eq_width p _ (cond · x y) (by ext; simp [or_comm, eq_comm])]
    exact (Placements.rules (rates p)).width_pair _ _
  triple p x y z := by
    rw [eq_width p _ ![x,y,z] (by ext; simp [eq_comm]; tauto),
      le_div_iff₀' (by norm_num : (0:ℝ) < 2)]
    exact tri (rates p) ![x,y,z]
  flat p C hC f hf A hA := by
    let g (x : A) : C := ⟨x, hA x.property⟩
    have hw := fl (rates p) C hC (fun x => f x) (fun x y => hf x x.property y y.property) g
    have : Finset.univ.image (fun x => (g x).val) = A := by simp [g]
    rw [this] at hw
    rw [eq_width p _ (f ∘ (Subtype.val : A → Plane)) (by simp [Set.range_comp])]
    exact hw

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror
