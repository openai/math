module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask.StrictDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask.RealImpl

/-!
# Action of strict masks

For paths see Trek; for link to active tests see Assembly.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask
open BSD.P2 _root_.CategoryTheory CategoryTheory Probe Vol

namespace Lens.Tint

variable {R : Realization} {U V : R.sat.C} {D : R.Rect} {l : Lens R D} (m : l.Tint U)

theorem exists_represents : ∃ f, m.Represents f := by
  exact ⟨_,m.represents_formula⟩

def real : RealMove R U D D := m.exists_represents.choose

theorem represents_real : m.Represents m.real := m.exists_represents.choose_spec

@[simp] theorem real_res (a : V ⟶ U) : (m.res a).real = m.real.res a :=
  (m.res a).represents_real.unique (m.represents_real.res a)

end Lens.Tint

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask
