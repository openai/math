module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Cohomology
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Fil
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.DiagonalTheory
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.RAdic
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Concrete
public import OAI.NumberTheory.Langlands.FRep

/-! Interface to the étale–de Rham comparison. The étale side
is rational p-adic cohomology. The base field is the chosen algebraic
closure of ℚ_p. -/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period

open NumberTheory.Langlands

open CategoryTheory HTheory
open scoped TensorProduct

variable [PeriodRings] (p : ℕ) [Fact p.Prime]

abbrev cutFil := fun a => (BdR.fil p a).toAddSubgroup

/-- A natural comparison, with the main properties used downstream. -/
structure Bridge where
  cmp {X : Over (spec (QpBar p))} (h : SP X) (i : ℕ) :
    DR.H DR.full X i →ₛₗ[algebraMap (QpBar p) (BdR p)] BdR p ⊗[ℚ_[p]] RAdic.alg etale p X.left i
  finite {X : Over (spec (QpBar p))} (h : SP X) (i : ℕ) :
    Module.Finite (QpBar p) (DR.H DR.full X i)
  bijective {X} (h : SP X) (i : ℕ) : Function.Bijective (extendSL (cmp h i))
  filtered_iff {X} (h : SP X) (i : ℕ) (a : ℤ) (x) :
    extendSL (cmp h i) x ∈ filScalar ℚ_[p] (cutFil p) (RAdic.alg etale p X.left i) a ↔
      x ∈ filTensor (cutFil p) (DR.Fil X i) a
  natural {X Y} (hx : SP X) (hy : SP Y) (g : Gp p) (f : Y.left ⟶ X.left)
      (w : f ≫ X.hom = Y.hom ≫ sp g.toRingHom) (i) (x) :
    TensorProduct.map (BdR.rep (.id _) g) (RAdic.pull etale p f i) (cmp hx i x) =
      cmp hy i (DR.map DR.full g.toRingHom f w i x)

class CmpAPI : Prop where
  bridge (p : ℕ) [Fact p.Prime] : Nonempty (Bridge p)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period
