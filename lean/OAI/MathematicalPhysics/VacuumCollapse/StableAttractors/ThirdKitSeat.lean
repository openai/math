module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Def
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzFrame
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdTransmitOptic

/-!
# Gates in the nominal layout

A seat consists only of a center and a coframe for the abstract port diagram;
no higher-order data. In particular the positioning uses the unchirped label.
See InstalledSeat for final placement.
For the coordinates in actual propagated optics see Third.Tune.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

/-- Proper orthochronous orthonormal coframe for a temporal metric. -/
structure Coframe (g A : Mat 4) : Prop where
  temporal : Temporal g
  pull : (mink 3).pull A = g
  orient : 0 < A.inv 0 0
  det_pos : 0 < A.det

/-- Minkowski null frame of a port. For a valid label:
columns `(k, e₁, e₂, n)`, where k is metric dual of carrier (`Label.cov`), n is past
null with Minkowski pairing `k·n = 1`. Last three rows of inverse give `Label.proj`. -/
def Label.frame (L : Label) : Mat 4 :=
  Mat.tp ![
    L.freq • X.cons 1 L.dir,
    X.cons 0 L.e₁,
    X.cons 0 L.e₂,
    (2 * L.freq)⁻¹ • X.cons (-1) L.dir
  ]

namespace Kit

/-- Gate event and map to Minkowski coordinates (coframe at `x` when valid). -/
structure Seat where
  x : X 4
  A : Mat 4
deriving Inhabited

/-- A ghost port for the probe (not a wire).
Tying its direction to the gate frame keeps detection kinematics fixed.
Frequency is just for normalization. -/
def ghost : Label where
  dir := ![0, 0, 1]
  freq := 1
  e₁ := ![1, 0, 0]
  e₂ := ![0, 1, 0]

namespace Seat

variable (s : Seat)

/-- Label projection to first order. -/
def proj (L : Label) : Mat 3 4 :=
  L.proj.mm s.A

/-- Carrier covector, in chart coordinates. -/
def cov (L : Label) : X 4 :=
  s.A.tp.mv L.cov

/-- Carrier ray data. -/
def center (L : Label) : Ray.Phase 3 :=
  (X.tail s.x, X.tail (s.cov L))

/-- Label frame, in chart coordinates. -/
def frame (L : Label) : Mat 4 :=
  s.A.inv.mm L.frame

end Seat

end Kit

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
