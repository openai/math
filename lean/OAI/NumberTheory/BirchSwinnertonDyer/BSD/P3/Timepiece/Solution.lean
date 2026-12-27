module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Assembly
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Hub.Pull
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Recognition.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.RatchetCulmination
import OAI.NumberTheory.BirchSwinnertonDyer.Solution

/-!
# Recovery from intersection lengths: joint result

There is such a model, supporting these three recovery theorems
(Reed, recognition, and Comb, the latter including both the primitive
phase theorem and recovering local scalars).
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece

open BSDSpec.Timepiece

universe v u

theorem timepiece : Assembly.{v,u} := by
  intro p
  exact ⟨enamel p, Hub.cyclotomic p, reed p, Recognition.recognizes p, Comb.conclusions p⟩

theorem theorem_timepiece : Theorem := timepiece

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece
