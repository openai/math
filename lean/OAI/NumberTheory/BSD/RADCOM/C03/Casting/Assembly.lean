module
public import OAI.NumberTheory.BSD.RADCOM.C03.Casting.AssemblyTask
import OAI.NumberTheory.BSD.RADCOM.C03.Casting.Fusion

namespace OAI.NumberTheory.BSD.RADCOM.C03.Casting

public theorem assembly : Assembly := by
  constructor
  intro _ _ _ _ P ν S m
  let c : Loom :=
    { P := P
      ν := ν
      S := S
      g := m.grading
      pol := ⟨fun _ _ => ⟨m.gen ..⟩⟩
      loc v := ⟨fun _ _ => ⟨m.loc v _ _⟩⟩
      robust := m.robust
      trimmed := m.trimmed }
  exact ⟨c.studio,c.carpet,c.drawing,c.pattern⟩

end OAI.NumberTheory.BSD.RADCOM.C03.Casting
