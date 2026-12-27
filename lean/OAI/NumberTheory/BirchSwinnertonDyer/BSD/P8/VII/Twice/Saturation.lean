module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Parabola.Parabola
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Twice.Impl

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Twice

open Parabola
open BSDSpec.P8.VII (InTower)

/-- No odd division of P or U in the quadratic layer. -/
theorem primitive {F : Type} [Field F] [NumberField F] [IsGalois ℚ F]
    [IsAddTorsionFree (J.pts F)] (hf : InTower F) (dim : Module.finrank ℚ F = 2)
    {t : F} (ht : t ^ 2 = 41) {τ : Gal(F/ℚ)} (hτ : τ t = -t)
    {n : ℕ} (hn : 3 ≤ n) (x : J.pts F) :
    n • x ≠ P ∧ n • x ≠ R t - R (-t) := by
  exact Layer.no_division ⟨hf,dim,t,ht,τ,hτ⟩ hn x

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Twice
