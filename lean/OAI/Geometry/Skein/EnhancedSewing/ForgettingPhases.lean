import OAI.Geometry.Skein.SewingOperations
import OAI.Geometry.Skein.TangleOperad

/-!
Erasing phases induces comparison maps to unphased tangle categories.
-/

open scoped OAI.CategoryTheory.BigradedDG.Morita

/-! ## Erasure arrow family on actual sites -/

namespace OAI.Geometry.Skein.EnhancedSewing

noncomputable section

variable {h : PhaseMode} {s : PhasedSite h}

abbrev PhasedTangle.forget (x : EnhancedSewing.PhasedTangle s) :
    EnhancedSewing.PhasedTangle s.forget where
  tangle := x.tangle
  phase := 1
  compatiblePhase := ⟨fun _ => rfl, fun _ _ _ => continuousWithinAt_const, by simp⟩
  collar := ⟨⟨1/2, by norm_num⟩, fun _ _ => rfl⟩
  compactSupport := by simp

set_option genInjectivity false

structure PhaseErasure (R : PhasedCategories) where
  forgetPhase (s : PhasedSite .lifted) : CategoryTheory.BigradedDG.Morita.QuasiFunctor (R.C s) (R.C s.forget) PhasedTangle.forget

abbrev PhaseErasure.erase {R : PhasedCategories} (d : PhaseErasure R) (s : PhasedSite .lifted) :
    (R.C s).bundled ⥤ₕ (R.C s.forget).bundled :=
  ⟨_, d.forgetPhase s⟩

end

end OAI.Geometry.Skein.EnhancedSewing
