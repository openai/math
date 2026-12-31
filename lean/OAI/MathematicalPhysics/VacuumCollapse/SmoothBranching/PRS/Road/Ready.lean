module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.RouteFoyerClean
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.PathCourseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum.GeoWard

/-!
# Preliminary road of stations

Stations carrying geometry for the laser construction; a half-infinite
sequence of compact arcs joined at their endpoints. Compare the
input path for PRS IV.A.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Road

set_option autoImplicit false

@[expose] public section

structure Ready (k : ℕ) (a : Road) : Prop extends Road.Good k a where
  clean (n : ℕ) (t) : Clean (k + n) (a.pitch n) (a.raw n t)
  ward (n : ℕ) (t) : Vacuum.Hardened (a.raw n t)

variable {k : ℕ} {a : Road}

theorem Ready.reschedule [Course.API] (h : a.Ready k)
    {S : Schedule} (hd : ∀ n, a.pitch n ∣ S.ticks n) :
    (a.reschedule S).Ready k :=
  ⟨h.toGood.reschedule hd, fun n t => (h.clean n t).of_dvd (S.pos n) (hd n), h.ward⟩

theorem Ready.path (h : a.Ready k) (n : ℕ) :
    RootPath (k + n) (a.pitch n) (a.raw n 0) (a.raw n 1) :=
  ⟨a.raw n, rfl, rfl, h.clean n, h.cont n⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Road
