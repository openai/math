module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.VerticalPacketOperators
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Leibniz
import OAI.Analysis.AsymptoticField.AnalyticDisc.Family

/-!
# Horizontal motion within a strip

This file defines the per-strip fields and equations. Coordinates
are time `t`, axial coordinate `z`, angle `a` (implicit in packets),
layer parameter `y` (cell index), and across-cell fiber coordinate `q`
in the strip. The radial coordinate is given by the area field
`Y = r²/2`; `p` is pressure in reduced convention.

See Paper II A7.4 `th:A7`. In momentum, we use the differential of pressure
along the graph (fixed `y` and `q`) with a radial acceleration correction,
exactly as there. And as there particles can change `q` along their paths.
In fact the choice of gauge `w = dq/dt` on wake strips will be crucial:
to work with ordered smooth graphs even in the presence of folds relative
to incoming particle labels.

We calculate as if the cell index `y` were continuous. To get physical
fields we will take only the discrete cells starting at multiples of η.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField Packet
open scoped FastPack

variable [Scale]

/-- Motion in one strip (one of several `q` intervals per cell). -/
abbrev Lane := (Qpkt × Qpkt) × Qpkt × Qpkt

namespace FastPack
fast_stage Lane
end FastPack

namespace Lane

variable (l : Lane)

/-- Axial velocity, in boosted frame. -/
abbrev u := l.1.1

/-- Angular velocity. -/
abbrev v := l.1.2

/-- Fiber component of velocity, `dq/dt`. -/
abbrev w := l.2.1

/-- Mass per unit parameter height, per `dz da dq`. Here `dq` is taken
positive, no matter whether `q` is oriented upwards or downwards. -/
abbrev m := l.2.2

/-- Axial flux. -/
def j : Qpkt := l.m * l.u

/-- Material derivative. -/
def D (f : Qpkt) : Qpkt :=
  dt f + l.u * dz f + l.v * da f + l.w * dq f

/-- Radial acceleration divided by radius. -/
def rr (Y : Qpkt) : Qpkt :=
  let inv := Ring.inverse (2 * Y)
  l.D (l.D Y) * inv - (l.D Y * inv) ^ 2 - l.v ^ 2

/-- Radial pressure increment density, raw (unreduced). -/
def g (Y : Qpkt) : Qpkt := -(l.m * l.rr Y)

/-- Given the shape and pressure, solve the horizontal system.

`gz`: axial pressure derivative (input `p` already in reduced
convention: `red` takes a scaled axial derivative on the mean). -/
structure Equations (Y p : Qpkt) : Prop where
  continuity : dt l.m + dz l.j + da (l.m * l.v) + dq (l.m * l.w) = 0
  axial : l.D l.u + gz p + l.rr Y * dz Y = 0
  angular : l.D (2 * Y * l.v) + da p + l.rr Y * da Y = 0
  collar : ∀ k x, x ∈ qSlab.dom → x.2 ∈ qBand.rims → l.w k x = 0

/-! ### Radial identities

That `rr` coincides with radial acceleration divided by radius via
material derivative of the radial velocity ratio.
-/

/-- Radial velocity divided by radius. -/
def W (Y : Qpkt) : Qpkt := l.D Y * Ring.inverse (2 * Y)

lemma D_add (f g : Qpkt) : l.D (f + g) = l.D f + l.D g := by
  simp only [D, map_add, mul_add]
  rw [add_add_add_comm (dt f), add_add_add_comm (dt f + _), add_add_add_comm (dt f + _ + _)]

lemma D_mul (f g : Qpkt) : l.D (f * g) = l.D f * g + f * l.D g :=
  have ht : Leibniz (dt : Qpkt → Qpkt) := pd_mul _
  ((ht.axpy (pd_mul _) l.u).axpy da_mul l.v).axpy (pd_mul _) l.w f g

lemma D_star (f : Qpkt) : (star l).D (star f) = star (l.D f) := by
  have hq : dq (star f) = star (dq f) := pd_star ..
  rw [D, pd_star, pd_star, da_star, hq, D]
  simp only [star_add, star_mul']
  rfl

lemma W_star (Y : Qpkt) : (star l).W (star Y) = star (l.W Y) := by
  rw [W, D_star, W, star_mul', ← Ring.inverse_star, star_mul', star_ofNat]

variable {Y : Qpkt}

lemma mul_W (hY : ‖2 * Y - 1‖ < 1) : (2 * Y) * l.W Y = l.D Y := by
  rw [W, mul_left_comm, Ring.mul_inverse_cancel _ (near_unit hY), mul_one]

lemma rr_eq (hY : ‖2 * Y - 1‖ < 1) :
    l.rr Y = l.D (l.W Y) + (l.W Y) ^ 2 - l.v ^ 2 :=
  Leibniz.radial l.D_mul _ _ _ (l.D_add Y Y) (near_unit hY) rfl

end Lane
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
