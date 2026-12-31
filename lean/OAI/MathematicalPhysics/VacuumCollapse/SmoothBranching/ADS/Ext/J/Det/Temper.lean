module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Portrait
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.DetHessian
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysBook
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.Lexicon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldFrames

/-!
# Normalized tests

ADS jfabric, recovering stationary tests. We use *rays* instead
of defining a norm explicitly: we have a notion of a unit test
and we want one on each ray.

We want upper and lower bounds for the size of such a test in
ribbon coordinates, as well as upper bounds on frequency responses
(the P tag). Later we also want upper and lower bounds for trace
measurements on unit tests.

Here are the test interface and the first group of bounds.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc Soft

variable [Request] [Design] [Forecast] [Zoom]

/-- A low free test ribbon. As test beat we use just the fast
component (zero in non-fast cases). -/
structure Eligible (s : Stage) (i : Beat) (v : Ribbon) : Prop where
  tick : Tick s i
  pure : i.2 = 0
  pad : Pad (freqLow s) v
  free : keep s i v = v

/-- Supplies the normalization predicate. -/
class Temper where
  Sized [Zoom] (s : Stage) (G : Rest) (i : Beat) (v : Ribbon) : Prop

export Temper (Sized)

/-- No frequency response. -/
def Dead (s : Stage) (G : Rest) (H : MF) : Prop :=
  ∀ r, s.TestReed r → (s.keys G).P H r = 0

/-- Unit of measurement for P. -/
abbrev inkPrice (s : Stage) : ℝ := 2 * s.tCost - s.pole .tanPort

def paint (s : Stage) (G : Rest) (H : MF) (r : Reed) : KC :=
  (mon (inkPrice s))⁻¹ • (s.keys G).P H r

/-- Basic estimates. The lower price bound (preventing ribbons
too tiny) improves greatly in cases not reading P. -/
structure TestSize (s : Stage) (G : Rest) (i : Beat) (v : Ribbon) : Prop where
  price : Price (s.ny (-0.000005)) v
  lower : ¬Price (s.fy (s.v 230.20)) v
  lower' : i ≠ 0 ∨ Dead s G (test s G i v) → ¬Price (s.ny (s.v 230.39)) v
  p_price (r) : i = 0 → s.TestReed r →
    Price (inkPrice s - s.ny (s.v 230.39)) ((s.keys G).P (test s G i v) r)
  local_price (r) : i = 0 → s.TestReed r → Sits s (asLeg s r).y →
    Price (inkPrice s - s.ny (s.v 230.10)) ((s.keys G).P (test s G i v) r)

class TemperLaw [Temper] : Prop where
  resize [Zoom] {s : Stage} {G : Rest} {i : Beat} {v : Ribbon} :
    s.Valid → Calm s G → Eligible s i v → v ≠ 0 →
    ∃ a : K, 0 < a ∧ Sized s G i (a • v)
  size [Zoom] {s : Stage} {G : Rest} {i : Beat} {v : Ribbon} :
    s.Valid → Calm s G → Eligible s i v → Sized s G i v → TestSize s G i v

  exhibit [Zoom] {s : Stage} {G : Rest} {i : Beat} {v : Ribbon} :
    s.Valid → Calm s G → Eligible s i v → Sized s G i v →
    let k := i.1.val
    let H := test s G i v
    ∃ T, Lawn s k H T ∧
      (i = 0 → Lawn s k (dark H) (dark T)) ∧
      Exhibition s k T s.siteF (i = 0 ∧ revR v = v)
        (paint s G H) (Dead s G H)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det
