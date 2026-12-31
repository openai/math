module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KV.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Collar.CommonEmptyGeoCollar

/-!
# Infinitesimal AdS symmetries on the stereographic disk

In compact coordinates. All field formulas extend smoothly across
the wall. We record exact expressions in the FG collar (in particular
the radial parity there) and identify the generators acting by translations
in a Minkowski diamond.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KV

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped Matrix ContDiff

def pos (p : V 4) : V 3 :=
  sph.factor (sp p) • sp p

/-- Disk-coordinate Killing field of the physical metric. -/
def field (b : ChargeVec) (p : V 4) : V 4 :=
  let t := p 0
  let x := sp p
  tx (b.1 + b.coeff' t ⬝ᵥ pos p)
    (crossProduct b.2.1 x + ((1 + x ⬝ᵥ x) / 2) • b.coeff t - (b.coeff t ⬝ᵥ x) • x)

/-- Infinitesimal scale factor for the compact metric and defining function. -/
def rate (b : ChargeVec) (p : V 4) : ℝ :=
  -(b.coeff (p 0) ⬝ᵥ pos p)

/-- FG radial slot divided by radial coordinate. -/
def depth (b : ChargeVec) (t : ℝ) (w : V 3) : ℝ :=
  -(b.coeff t ⬝ᵥ w)

/-- FG tangential slots. -/
def slide (b : ChargeVec) (y t : ℝ) (w : V 3) : V 3 :=
  let r := (1 - y ^ 2 / 4) / Collar.co y
  (b.1 + r * (b.coeff' t ⬝ᵥ w)) • w + crossProduct b.2.1 w +
    r⁻¹ • (b.coeff t + depth b t w • w)

/-- Translations of a wall-centered Minkowski diamond. -/
def trans (v : V 3) : ChargeVec :=
  (v 0, ![v 2, -v 1, 0], ![v 1, v 2, 0], ![0, 0, -v 0])

def numer (p : V 4) : V 4 :=
  ![Real.sin (p 0), pos p 0, pos p 1, defZ p]

def scale (p : V 4) : ℝ :=
  Real.cos (p 0) - pos p 2

class DiskAPI : Prop where
  contDiff_field (b) : ContDiff ℝ ∞ (field b)
  contDiff_rate (b) : ContDiff ℝ ∞ (rate b)
  field_period (b p) : field b (p + tx (2 * Real.pi) 0) = field b p
  rate_period (b p) : rate b (p + tx (2 * Real.pi) 0) = rate b p
  dz_field (b p) : fderiv ℝ defZ p (field b p) = rate b p * defZ p
  lie_field (b p) : lie bg (field b) p = (2 * rate b p) • bg p
  field_pt (b) {y : ℝ} (hy : |y| < 2) {w : V 3} (hw : w ⬝ᵥ w = 1) (t) :
    field b (Collar.pt y t w) =
      Collar.frame y w *ᵥ tx (y * depth b t w) (slide b y t w)
  slide_even (b y t w) : slide b (-y) t w = slide b y t w
  dscale (v p) :
    fderiv ℝ scale p (field (trans v) p) = rate (trans v) p * scale p
  dnumer (v p) :
    fderiv ℝ numer p (field (trans v) p) =
      rate (trans v) p • numer p + scale p • ![v 0, v 1, v 2, 0]
  dcoord (v) {p} (hp : scale p ≠ 0) :
    fderiv ℝ (fun y => (scale y)⁻¹ • numer y) p (field (trans v) p) =
      ![v 0, v 1, v 2, 0]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KV
