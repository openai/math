module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Each
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Estate.Calendar

import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.JourneyClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.YawlClosure

/-!
# Course at Estate

Single-donor capsule output.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas
open LatticeModifications _root_.Filter
open scoped AG.Concrete Concrete
variable [Zenith]

namespace HalfDay

theorem eventually_course : ∀ᶠ t in season, t.Each Estate.Course := by
  filter_upwards [eventually_journey, eventually_light] with t j light p b e
  apply (j p b e).2
  intro S h hs c hc M R
  refine ⟨hc.register.key _ (.polar R), ?_⟩
  intro I U spark short
  exact ((light S h hs c hc).lights U (.polar R) (fun _ => ())).dawn short le_rfl

end HalfDay
end OAI.NumberTheory.Langlands.ArithmeticShtukas
