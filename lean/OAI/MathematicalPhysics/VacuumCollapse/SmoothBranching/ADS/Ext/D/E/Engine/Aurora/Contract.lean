module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DEEngineAuroraJar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Shear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.BandSlowBase

/-!
# Sheared launch tests

These complete the `Show` contract (apart from possible broader
requirements during preparation). In addition to `Show.Call` we test
for slowness along sheared labels, with the correction here in the
*launch gauge* where just a tick rate appears.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Place
open scoped Classical

variable [Request] [Design] [Forecast] [Zoom] {b : Book}

/-- Shearing a launch key. -/
def Stem.shift {a : Atlas b} (k : Stem a) (q : Shear b.page) (n : K) : Stem a :=
  (k.c, k.r, k.r.shift 0 .knot (q.bump n k.job) k.x)

/-- Slowness tests in launch gauge. -/
def Sample (j : Jar b) (F : Kick j.a) : Prop :=
  ∀ (k : Stem j.a) (u : KV 4) (q : Shear b.page) (i : Fin 2),
    Shear.YoungRay k.r → (∀ idx, IntK (k.x idx)) → k.r.Visible k.x →
      Slow (j.toll q.hue q.tag) fun n =>
        KC.wave (n * (q.b k.word / j.g.mesh q.hue)) * F (k.shift q n) u i

variable {j : Jar b}

structure Show.Contract (s : Show j) (F : Kick j.a) : Prop where
  call : s.Call F
  sample : s.cellar = none → Sample j F

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora
