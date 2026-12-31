module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.LongPlane.LongPlaneAPI
import OAI.NumberTheory.Langlands.BlochKato.Cal.Parallel.Finale

/-!
# Long plane theorem
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal

theorem LongPlane.proved : LongPlane := by
  exact ⟨fun _ eye weighs wings reaches =>
    Parallel.ringsAt wings (eye.mono fun _ ⟨_,h,p⟩ => .of h p) weighs reaches⟩

end OAI.NumberTheory.Langlands.BlochKato.Cal
