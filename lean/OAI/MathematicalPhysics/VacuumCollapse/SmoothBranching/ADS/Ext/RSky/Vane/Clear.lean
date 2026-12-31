module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Vane.Top
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Lamp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSkyCart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor.Shed

/-!
# Bridge openings for the optical normalization

Vocabulary. Bundles the facts about launches (`Vane.Launches`)
and about the optical graph on exposed positions (`Vane.Clear`)
that will be used to import the legacy solution at the high end
and handle each fresh strip on the way down (ADS roptic).

Coordinates for positions as in `Vane` (time, longitude,
rescaled radius, latitude). Momenta dual to **ordinary** polar
coordinates. The graph itself in Cartesian coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Vane

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Harbor

variable [Request] [Design] [Forecast] [Block] [Zoom]

def phase (y : Slip) (v : K) : K := if y.age = 0 then v else 0

variable [Bell] [AlmanacTables]

def tick (p : Port) (y : Slip) : K := if y.age.val ≤ 20 then p.step else p.period

/-- To ordinary polar position. -/
def full (p : Port) (z : KV 4) : KV 4 :=
  Function.update z 2 (3 + p.s * z 2)

def worldPt (p : Port) (z : KV 4) (k : KV 3) : Plate.Pt K :=
  Plate.toCart (full p z,k)

def Test (p : Port) (a : Hall K) (z : KV 4) (k : KV 3) : Prop :=
  ExactPrice 0 k ∧ a.Cone a.eta (worldPt p z k).1 (worldPt p z k).2

/-- Localization of polar momenta on probes for the aperture work. -/
def Halo (k : KV 3) : Prop :=
  |k 0 + 0.24| ≤ 0.0001 ∧ |k 1| ≤ 0.0001 ∧
    |(|k 2|) - K.sqrt (1 - 0.24^2)| ≤ 0.0001

variable [Shed] [Lamp]

/-- Metric of the port, polar, with shifted time in year zero. -/
def sun (p : Port) (y : Slip) (v : K) (z : KV 4) :=
  chart AxK.polar p.shed (AxK.shiftT (phase y v / p.slow) z)

def energy (p : Port) (y : Slip) (v : K) (z : KV 4) (k : KV 3) : K :=
  OpticK.root (sun p y v (full p z)) k

structure Launches (b : Vane) (p : Port) (y y' : Slip) : Prop where
  hub : ∀ v, b.hub v = Lamp.k p.world y' (phase y v)
  d : b.d = p.d
  dw : b.dw = p.dw
  μ : b.μ = p.slow
  τ : b.τ = tick p y
  now : b.now = y
  next : b.next = y'
  quality : b.Quality
  rule : b.Rule p.s (sun p y)

/-- Accuracy, time symmetry and width through apertures. -/
structure Clear (b : Vane) (p : Port) (y y' : Slip) (a : Hall K) (H : Plate.Family K) : Prop
    extends Launches b p y y' where
  close (v z k) : b.Needed 53.6 v z → Test p a z k →
    Price (y.x * c 135) (H v (worldPt p z k) - energy p y v z k)
  closer (v z k) : b.Needed 0.01 v z → Test p a z k →
    Price (y.f * c 135) (H v (worldPt p z k) - energy p y v z k)
  pure (v z k) : b.Needed 0 v z → Test p a z k →
    H v (worldPt p z k) = energy p y v z k
  period (v z k j) : b.Needed 53.6 v z → Test p a z k → IntK j →
    H v (worldPt p (AxK.shiftT (j*b.τ) z) k) = H v (worldPt p z k)
  probes (v : K → K) (z : K → KV 4) (k : K → KV 3) :
    (fun u => (v u, z u)) ∈ b.probes → Arc k →
    (∀ u ∈ delta, Test p a (z u) (k u) ∧ Halo (k u) ∧ High b.fee (k u - k 0)) →
    Arc (fun u => H (v u) (worldPt p (z u) (k u)))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Vane
