module

public import OAI.NumberTheory.Langlands.Concave
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.Linarith

/-!
# Continuous perturbation of a concave function
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Concave

variable {X : Type*} [PseudoMetricSpace X]

open Classical in
/-- Add a continuous function preserving concavity.
Totalized (otherwise keeps the original values). -/
def perturb (f : Concave X) (e : X → ℝ) : Concave X where
  dom := f.dom
  val := if Continuous e ∧ GeoConcaveOn f.dom (fun x => f x + e x)
    then fun x => f x + e x
    else f
  nonempty := f.nonempty
  concave := by
    split
    · exact ‹_ ∧ _›.2
    · exact f.concave
  isClosed a := by
    split
    · rename_i h
      convert isClosed_iInter (fun t => (f.isClosed (a - t)).union
        (isClosed_le continuous_const h.1 : IsClosed {x | t ≤ e x})) using 1
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union]
      constructor
      · rintro ⟨hx, hx'⟩ t
        rcases le_total t (e x) with b | b
        · exact .inr b
        · exact .inl ⟨hx, by linarith⟩
      intro hall
      constructor
      · rcases hall (e x + 1) with b | b
        · exact b.1
        · linarith
      · rcases hall ((a - f x + e x) / 2) with b | b <;> linarith
    · exact f.isClosed a

@[simp]
theorem perturb_dom (f : Concave X) (e : X → ℝ) :
    (f.perturb e).dom = f.dom := rfl

theorem perturb_apply (f : Concave X) {e : X → ℝ} (he : Continuous e)
    (h : GeoConcaveOn f.dom (fun x => f x + e x)) (x : X) :
    f.perturb e x = f x + e x := by
  simp only [perturb, ite_eq_left (And.intro he h)]

end OAI.NumberTheory.Langlands.Concave
