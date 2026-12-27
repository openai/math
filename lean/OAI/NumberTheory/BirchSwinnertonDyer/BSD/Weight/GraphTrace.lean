module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Kernel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.GraphTest
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Elementary
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Graph.Calculation

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight
open Plate CategoryTheory Common
open scoped Analytic

public section

variable {Y B D : QP K}

/-- Trace over a punctured plane base.

For a bundle Y over B with semilinear symmetry: assume all lifts of
the symmetry to covers in an ℓ-tower satisfy the fixed-point formula
for scalar coefficients. Assume also that the bottom cover detects
mod-ℓ fiber monodromy. Then q times the alternating trace on Y
is the sum of alternating traces on fibers at the specified fixed points.
-/
theorem graphTrace (ℓ q : ℕ) [Fact ℓ.Prime]
    {u : Y ⟶ B} (hB : PlaneLike (B.space.pt cx))
    (hu : IsBundle (u.hom.app cx))
    {σ : K →+* K} {sB : Step B.space σ} {sY : Step Y.space σ}
    (uw : sY.Over sB u.hom)
    {I : Type} [Fintype I] (i₀ : I)
    (b : I → B.space.pt (.id K)) (hb : ∀ i, sB.run (b i) = b i)
    {F : I → QP K} (j : ∀ i, F i ⟶ Y)
    (hj : ∀ i, QP.PB (j i) ((F i).toTrivial) u
      ((QP.trivial K).const (Y := B) (b i)))
    (sF : ∀ i, Step (F i).space σ) (jw : ∀ i, (sF i).Over sY (j i).hom)
    {d : D ⟶ B} (hd : d.hom.IsEtCover)
    (det : Detects ℓ hu hd (B.space.map cx rfl (b i₀)))
    (test : ScalarTest ℓ q sB b d) :
    q * χ ℓ Y sY = ∑ i, χ ℓ (F i) (sF i) := by
  exact Graph.graph_calculation ℓ q hB hu uw i₀ b hb j hj sF jw hd det test

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight
