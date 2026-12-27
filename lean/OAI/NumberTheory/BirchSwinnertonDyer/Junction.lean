module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.VII.Finale
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Finale.Assembly
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Finale.Hall
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Finale.Hatch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Finale.Separate
import OAI.NumberTheory.BirchSwinnertonDyer.Relative
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.SurfaceAPI

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD BSD.P8 BSD.P8.VII BSD.P8.VII.Finale Filter

private theorem full_image : ∀ᶠ p in cofinite, Nonempty (Law.Big J p) := by
  have r : Rigid J := fun _ _ _ u => rigid J results.toFirst u
  exact hall J r gramJ.dual (gram_symm gramJ) often_ray

public theorem BSD.P8.VII.Finale.finale_of_exact
    (x : BSDSpec.P8.VII.Exact J.spec) : BSDSpec.P8.VII.Finale := by
  refine ⟨_,_,_, results, x, ?_⟩
  intro F _ _ lay T
  have := (results.story.galois lay).1
  let := Places.canonical F
  exact assemble J T results x lay (often_rich J _ (firm lay).toRoom full_image)

end OAI.NumberTheory.BirchSwinnertonDyer
