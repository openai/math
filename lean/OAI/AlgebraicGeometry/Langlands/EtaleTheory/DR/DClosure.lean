module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Concert
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Garden
public import OAI.NumberTheory.Langlands.AG.Cartier
public import OAI.NumberTheory.Langlands.AG.Grass.API
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Grassy
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.CenterAPI
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Assemble
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Support
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Bouquet.Blooms
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Tea

/-! Algebraic de Rham cohomology output. -/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR

open NumberTheory.Langlands

variable [AG.CartierAPI] [AG.Grass.API]

public theorem garden (g : GrassyAPI) : Garden := by
  have := entree g
  exact Bouquet.garden

public theorem concert (g : GrassyAPI)
    (dc : ∀ (K : Type) [Field K] [IsAlgClosed K], HTheory.DiagonalCenter K) : Concert := by
  have := entree g
  have c : ProjQC := fun K _ d => Model.projQC K d
  exact
    { toAPI := assemble Dots.parts c Bouquet.resolves dc
        (fun K _ => ⟨ink K,Model.proj K,support K⟩)
      toEntree := this
      encore K _ _ := encore Dots.parts c Bouquet.resolves (dc K) _ (Model.proj K) (support K) }

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR
