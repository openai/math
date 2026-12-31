module

public import OAI.MathematicalPhysics.NewtonianGravity.FastBox
public import OAI.MathematicalPhysics.NewtonianGravity.NC.NCAnalysisDefs

@[expose] public section

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity

open scoped FastNormed FastBox

namespace FastCoord

scoped instance (priority := 1001) : NC.Coord ℝ := inferInstance
scoped instance (priority := 1001) : NC.Coord ℂ := inferInstance
scoped instance (priority := 1001) (ι : Type) [Fintype ι] :
    NC.Coord (EuclideanSpace ℝ ι) := inferInstance
scoped instance (priority := 1001) (ι : Type) [Fintype ι] :
    NC.Coord (EuclideanSpace ℂ ι) := inferInstance

variable (ι E F : Type) [Fintype ι] [FastBox E] [NC.Coord E] [FastBox F] [NC.Coord F]

scoped instance (priority := 1001) : NC.Coord (E × F) := inferInstance
scoped instance (priority := 1001) : NC.Coord (ι → E) := inferInstance

open scoped FastBoxCLM in
scoped instance (priority := 1001) : NC.Coord (E →L[ℝ] F) := inferInstance

end FastCoord

end OAI.MathematicalPhysics.NewtonianGravity
