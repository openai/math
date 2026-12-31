module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Tap
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Claim
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Plane
import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Proof
import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Season.Sideways
import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Contact

/-! SE closure from operator pressure, following Synthetic I §48.
Import only from a further closure module. -/

public section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE

open ArithmeticIntersections.Measurements

theorem testClaim {Good : (A : Type) → [Ring A] → Prop} {ι : Type}
    [Fintype ι] [Nonempty ι]
    (h : ∀ (A : Type) [Ring A], Good A →
      ∃ _ : Algebra ℚ A, Tap.NoArbitrage (Λ (Mom ι)) A) :
    TestClaim Good ι := by
  refine contact_claim Season.climate (fun A _ ha => ?_)
  obtain ⟨inst,hno⟩ := h A ha
  exact contact hno

end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE
