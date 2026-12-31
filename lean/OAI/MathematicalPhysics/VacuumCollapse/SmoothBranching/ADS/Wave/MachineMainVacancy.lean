module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Passage

/-!
# Packet relabeling

For covariance statements in the station analysis.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

variable [Request] [Design] [Block] [Loom]

def Bank.rotate (θ : K) (x : Bank) : Bank :=
  x.act (KS3.az θ) 0

namespace Boat

def rotate (θ : K) (v : Boat) : Boat :=
  { v with x := v.x.rotate θ }

def phase (φ : Phase) (v : Boat) : Boat :=
  { v with x := v.x.phase φ }

def Axial (v : Boat) : Prop := cross3 (Pi.single 2 1) v.speed.Ω = 0

structure Reindex (e : Site ≃ Site) (v w : Boat) : Prop where
  zero : e 0 = 0
  lifts : Lifts e
  symm : Lifts e.symm
  d0 : w.speed.d0 = v.speed.d0
  Ω : w.speed.Ω = v.speed.Ω
  u (i) : w.grid.u i = v.grid.u (e i)
  q (i) : w.grid.q i = v.grid.q (e i)
  ν (i) : w.speed.ν i = v.speed.ν (e i)
  x (i) : w.x i = v.x (e i)

/-- Erasing unoccupied sites. -/
structure Flux (v w : Boat) : Prop where
  d0 : w.speed.d0 = v.speed.d0
  Ω : w.speed.Ω = v.speed.Ω
  u (i) : w.grid.u i ≠ 0 → w.grid.u i = v.grid.u i
  q (i) : w.grid.u i ≠ 0 → w.grid.q i = v.grid.q i
  ν (i) : w.grid.u i ≠ 0 → w.speed.ν i = v.speed.ν i
  x : w.x = v.x

end Boat

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
