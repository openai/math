module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Games.Lobby
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Control.Demand
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Polar.Foundation

/-!
# Through-diamond receipt of a pinned increment

Message used in the simultaneous correction at a row of the pinned
laser expansion (PRS III.E). A mean wave increment is returned together
with an incoming phase increment on the overlap. From these the interior
will be able to compute a vertex phase readout satisfying the device
law. It uses:

* the mismatch at the incoming seam between phases returned and offered;
* the short reading through to the focus, including the contribution of
  an axial pole. This is a singular term from the emission itself;
  the pole vanishes on the overlap.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Payload

set_option autoImplicit false

@[expose] public section

noncomputable section

open Ultra Stab Stab.Laser Stab.Port.Control Stab.Laser.Polar.Reef
open Stab.Laser.GlobalK hiding Slot Receipt Exchange Delivery Mediates
open scoped Topology FastInstances

/-- Returned singular solution near the focus, with emission density.
The inhomogeneous regular forcing `f` is the one offered by the interior.
The aperture parameters are expressed in zoom coordinates here. -/
structure Visit (H : Harbor) (T : ℝ) (δ r : Hy ℝ)
    (f w p : Hy MeanFn) (Z : Hy Density) : Prop where
  regular : Games.TameOn H.ω.sub (H.q.c.diamond (15 * H.L)) w
  axis : Polar.Axis H.ω.sub (15 * H.L) (p ∘ H.q.c.chart)
  support : Ev (Function.support p ⊆ H.q.hole)
  tiny (x : Hy (V 4)) : Ev (p x ≠ 0) → Near (𝓝 0) (H.q.c.toChart x)
  emits : Emits H.ω.sub δ r Z
  eqn : Ev (∀ x ∈ H.q.c.diamond T, sp (H.q.c.toChart x) ≠ 0 →
    H.q.c.mean (w + p) x = f x + H.q.emission Z x)
  edible : Ev (∀ l ∈ duty δ r, H.q.Edible (w + p) l)

/-- `ψp` is the interior's provisional phase. `d.ψ` is returned
by the exterior. -/
def receipt (H : Harbor) (δ r : Hy ℝ) (dev : Hy Device) (h : Hy ℝ) : Games.Receipt :=
  fun T f ψp d =>
    Visit H T δ r f d.w d.pole d.z ∧
      Ev (Device.Demands dev h δ r d.z
        ((d.ψ - ψp) ∘ H.q.seam .back + H.q.readShort (d.w + d.pole)))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Payload
