module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Eventual.ManifestStatement
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Scope
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Eventual.Assembly
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SwapClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DescentClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EC.Reach

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Eventual

open scoped Ac

open Arith

/-- Eventual systems of bundles for a neutral spectator are effective. -/
theorem spectator {R : Arith} {Λ : Cardinal}
    (ec : R.EC Λ) (places : ∃ v : ℕ → R.Place, Pairwise (fun i j => (v i).Coprime (v j)))
    (W : R.Bundle) (neutral : W.Neutral) (nonzero : ¬ IsZeroA W.obj) :
    Spectator W := by
  have := descentAPI
  have scope := ec.within_descent places
  refine assemble scope ?_ W neutral nonzero
  have slide : R.SlideLaw := by
    intro U h e A B f hf
    exact (slides_bundle scope U h (e.symm ▸ zero_lt_one)).descend f hf
  intro U h e P s inv tri
  exact swapLaw scope slide h e s ⟨tri,inv⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Eventual
