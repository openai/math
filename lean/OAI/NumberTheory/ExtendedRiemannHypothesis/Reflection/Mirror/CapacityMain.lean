import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.CapacitySpec
import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.FitAddPoint
import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.WidthLaw
import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.PriceLaws
import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.CapacityExchange
import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.CapacityContraction

noncomputable section

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Capacity

variable [WidthLaw] [PriceHull]

lemma bound {K : Type} [Field K] {S : Finset Plane} (hS : Controls S)
    {p : Price K Plane} (hd : p.d = dist)
    (q : Price K (Option Plane)) (hq : q.pull some = p)
    (hw : wid q (insert none (S.image some)) ≤ wid p S) :
    1 ≤ q.d none (some tip) := by
  classical
  obtain ⟨X, _, _, _, r, g, hrd, hg⟩ := PriceHull.hull q
  have isom : Isometry (g ∘ some) := by
    refine Isometry.of_dist_eq (fun x y => ?_)
    dsimp only [Function.comp_apply]
    rw [← hrd, ← Price.d_pull, hg, ← Price.d_pull, hq, hd]
  rw [← hg, Price.d_pull, hrd]
  apply separation hrd hS isom
  rw [← Finset.image_image, ← Finset.image_insert, WidthLaw.image, WidthLaw.image, hg]
  exact hw.trans (by rw [WidthLaw.image, hq])

/-- Lower bound of ERH `t:capacity`. -/
theorem controlledVectors (add : AddPoint) : ControlledVectors := by
  intro K _ hn S hS p hd ε hε N
  by_contra contra
  obtain ⟨q, hq, hw, ht⟩ := add hn hS p hd (1 - ε)
    (fun x y hx _ a b res => not_lt.mp fun gap => contra (of_inconsistent hx res gap N))
  exact (sub_lt_self (1 : ℝ) hε).not_ge ((bound hS hd q hq hw).trans ht)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Capacity
