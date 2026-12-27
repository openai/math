module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Tenor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rational

/-!
# Footprint support helpers for subdivision
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
open _root_.CategoryTheory CategoryTheory Limits
open P3.Stars

open Log Wide

variable {C : Context}


namespace Backdrop

variable (D : Backdrop C) (Y : Primary)

theorem K_over (p) : (D.K Y p).over (C.inBlockQ (C.halo (D.foot p.face))) := by
  intro i j
  exact (C.mem_inBlockQ _).mpr (D.KZ_over Y p i j)

theorem step_over (s I) : (D.step Y s I).over (C.inBlockQ (D.foot s.face)) := by
  intro i j
  exact (C.mem_inBlockQ _).mpr (D.stepZ_over Y s I i j)

end Backdrop
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
