module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.Loom.Weave
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.Desk

/-!
# Loom interface

From a valid Tanner art design, produce a draft for chirping.
For **any liftable step choices**, complete to a seed,
keeping coordinates very close to that draft.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Zoom] [Request] [Design] [Forecast]
namespace Loom

variable {m : Shop}

def Weave.Local (w : Weave m) (v : Word m.Wave) : Prop :=
  ∀ i ∈ v.support, ∀ j ∈ v.support, Price 0 (w.pos i - w.pos j)

structure Mill (s : Stage) (w : Weave m) : Prop where
  crew : m.crew = .tanner
  static : m.Static s
  weave : w.Valid s
  lock (h) : w.Local (m.lock h)
  probe (p) : w.Local (m.probe p)
  location (i) : |w.pos i / mon (-s.belt) - 0.5| ≤ 0.048

abbrev fuzz (s : Stage) := s.ny (s.v 230.35)

def Draft.Continues (d : Draft m) (s : Stage) (a : Art m) (t : ℝ) : Prop :=
  ∀ u : m.Wave → K, Lifts u → (∀ i, Det.Step s (u i)) →
    ∃ x : m.Chart, (d.shop a u).Seed s t x ∧ (∀ i, Price (fuzz s) (x i - d.x i))

end Loom

open Loom in
class LoomTheory [Request] [Design] [Forecast] : Prop where
  weave [Zoom] {s : Stage} {m : Shop} {w : Weave m} {a : Art m} {t : ℝ} :
    s.Valid → 0 < t → Mill s w → a.Valid s w t →
    ∃ d : Draft m, d.Valid s w a ∧ d.Continues s a t

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab
