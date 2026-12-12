import OAI.CategoryTheory.DG.DerivedBimodule.AlgebraModule
import OAI.Geometry.ExoticSphere.JetCharts.SurfaceAlgebras

/-!
Degree estimates on the coefficient layers include the two-leg bounds needed on the pair of pants.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option genInjectivity false

namespace JetCharts

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG JetBounds _root_.CategoryTheory
  OAI.CategoryTheory.DG

def LocalModule {A : Morita.DGAlgebra} (D : Set (Morita.AlgebraCohomology A))
    (R : Morita.RightModule A) :=
  ∀ s ∈ D, Function.Bijective (fun x : R.cohomology () () => x ◁ s.val)

def TensorBound {A : Morita.DGAlgebra} (D : Set (Morita.AlgebraCohomology A))
    (M : Morita.LeftModule A) (d : ℤ) :=
  ∀ (R : Morita.RightModule A), LocalModule D R → ∀ b, R.VanishesBelow b → (R ⊚ M).VanishesBelow
    (b+d)

namespace SurfaceAlgebras

structure Layers (c : SurfaceAlgebras) where
  moduleAt : ∀ s, ℕ → ℕ → DGModule (c.algebra s).toCategory
  collar (i : Legs .pants) :
    moduleAt .annulus 0 2 ⟶ DGModule.restrict (Morita.DGAlgebra.asCategory.map (c.legHom .pants i)) (moduleAt .pants 0 2)

namespace Layers
variable {c : SurfaceAlgebras} (a : Layers c)

abbrev edge (s : Surface) (p n : ℕ) : Morita.LeftModule (c.algebra s) :=
  Morita.Bimodule.fromLeft (a.moduleAt s p n).toLeftModule (a.moduleAt s p n).unit

def layerRep (s : Surface) (p n : ℕ) : TotalRepOver Morita.DGAlgebra.asCategory :=
  ⟨c.algebra s, a.moduleAt s p n⟩

def ray (i : Legs .pants) : a.layerRep .annulus 0 2 ⟶ a.layerRep .pants 0 2 :=
  ⟨_, a.collar i⟩

structure WeightBounds : Prop where
  degree_bounds (s p n d) : layerBound p n d → (a.edge s p n).VanishesBelow d
  tensor_bounds (s p n d) : layerBound p n d → TensorBound (c.algebraDenominators s false) (a.edge s p n) d

end Layers
end SurfaceAlgebras
end JetCharts

end

end OAI.Geometry.ExoticSphere

/-! The binary part of the chart estimates. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace JetCharts.SurfaceAlgebras.Layers

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG
  OAI.CategoryTheory.DG.DerivedBimodule

def Binary {c : SurfaceAlgebras} (a : c.Layers) :=
  ∀ R, LocalModule (c.algebraDenominators .pants true) R →
    ∀ b, R.VanishesBelow b → IndependentBelow a.ray R (b+2)

end JetCharts.SurfaceAlgebras.Layers

end

end OAI.Geometry.ExoticSphere
