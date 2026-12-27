module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.API

/-!
# Extensions giving higher values
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
open Plate Plate.ExtQ Plate.Rzn TensorProduct Filter Module
open scoped Topology

variable {V : Type} [AddCommGroup V] [Module ℚ V]

/-- An extension of the unit, eligible and with full Galois action. -/
structure Extension (X : Rzn V) where
  M : Rzn.Obj
  incl : V →ₗ[ℚ] M.V
  proj : M.V →ₗ[ℚ] ℚ
  isGlobal : M.X.Global
  hom_incl : X.Hom M.X incl ⊤
  hom_proj : M.X.Hom unit proj ⊤
  injective : Function.Injective incl
  exact : incl.range = proj.ker
  surjective : Function.Surjective proj

variable {X : Rzn V} (u : Extension X)

/-- Full coordinates of the extension column over a coefficient field `K`.

Choose rows defined over K whose restrictions to V give coordinates.
Apply to a filtration-zero lift of 1; for our extensions it is unique.
Thus e.g. one may read coordinates of a rational lift minus this one.
-/
def Extension.Coordinates (K : IntermediateField ℚ ℂ) {ι : Type} (z : ι → ℂ) : Prop :=
  ∃ v ∈ u.M.X.F 0, BC.row u.proj v = 1 ∧
    ∃ e : ℂ ⊗[ℚ] u.M.V →ₗ[ℂ] (ι → ℂ),
      (∀ x i, e (emb ℂ x) i ∈ K) ∧
      Function.Bijective (e ∘ₗ u.incl.baseChange ℂ) ∧
      e v = z

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
