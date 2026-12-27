module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Behavior.Loud
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ProjDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Affine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.Gaussian
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Behavior.Pack.Local
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Behavior.Pack.Primary

/-!
# Sharp translated disk estimates on Euler potentials
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Behavior

open P3.Potential MeasureTheory Filter Set Metric Real

open Common CategoryTheory
open scoped TensorProduct

lemma Full.add {f g : ℂ → ℝ} (h : Full f) (k : Full g) : Full (f+g) := by
  exact Pack.full_add h k

lemma Full.smul {f : ℂ → ℝ} (h : Full f) (a : ℝ) : Full (a • f) := by
  exact Pack.full_smul h a

lemma Full.euler {ι : Type} [Euler.Base ι] {E : Euler ι} {σ : ℝ}
    (h : E.Good σ) (S : Finset ι) : Full (fun z => log ‖E.DS S z‖) := by
  exact Pack.full_euler h S

lemma Seed.proj (A : AV ℚ) (b : ℂ ⊗[ℤ] End A.toGS)
    (hb : IsIdempotentElem b) : Seed (A.projEuler b).L := by
  exact Pack.seed_proj A b hb

lemma Seed.split : Seed (GS.Gm ℚ).euler.L := by
  exact Pack.seed_split

lemma Seed.circle : Seed P6.Interpolation.gaussian.L := by
  exact Pack.seed_circle

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Behavior
