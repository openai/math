module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Fr.FrStore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Scalar.Glue
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.GraphTest
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Scalar.Perform

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory
open BSD.Common BSD.Plate BSD.Plate.Sing
open scoped Analytic

set_option backward.isDefEq.respectTransparency false

public noncomputable section

namespace BSD.Weight.Scalar

/-- The Scalar formula for good curve covers. In `ScalarTest` the sum
counts fixed points in the fibers over the marked points. The proof
uses the diagonal divisor to specialize the trace. -/
theorem scalar {f : Fr} {ℓ : ℕ} [Fact ℓ.Prime] (ne : ℓ ≠ f.p)
    {B X D : QP f.R} {s : Step B.space f.σR} {t : Step X.space f.σR}
    {i : B ⟶ X} [IsOpenImmersion i.hom.scheme.left]
    (over : s.Over t i.hom) (proj : X.Proj)
    {I : Type} [Fintype I] (b : I → B.space.pt (.id f.R))
    (fix : ∀ j, s.run (b j) = b j)
    (spec : ∀ x, (s.bc _ _ f.red_σR).run x = x → ∃! j, B.space.map f.red rfl (b j) = x)
    (d : D ⟶ B) [IsFinite d.hom.scheme.left] [Etale d.hom.scheme.left]
    (good : Compactifies f.gen f.red i.hom d.hom)
    (conn : ConnectedSpace ((D.bc f.gen).space.pt cx)) :
    ScalarTest ℓ f.q (s.bc _ _ f.gen_σR) (fun j => B.space.map f.gen rfl (b j)) (d.bc f.gen) := by
  exact scalar_proof ne over proj b fix spec d good conn

end BSD.Weight.Scalar

end
end OAI.NumberTheory.BirchSwinnertonDyer
