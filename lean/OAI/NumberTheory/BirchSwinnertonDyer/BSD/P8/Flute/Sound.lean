module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Flute.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Flute.Coda

/-!
# Attaching an abelian variety: step one
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Flute
open BSDSpec.P8.Flute

theorem sounds {N : ℕ} [NeZero N] {a : ℕ → ℂ}
    {χ : DirichletCharacter ℂ N} (h : Eigen a χ) : Sounds a χ := by
  exact coda h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Flute
