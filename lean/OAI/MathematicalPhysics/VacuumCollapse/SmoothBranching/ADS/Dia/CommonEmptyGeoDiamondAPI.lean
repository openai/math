module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyRotation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyGeoAmbient
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Poincaré diamonds

Coordinate conventions of ADS. Write `p = (t,q)`, `q = (u,v,w,z)` for a point
of Einstein's static universe (`z` the real quaternion component). The two
coordinate systems we use are:

* central (`b = false`): `X = (sin t, u,v,w)/(cos t + z)`;
* wall-centered (`b = true`): `X = (sin t, u,v,z)/(cos t − w)`.

In each case if Ω is the denominator then
`compact = Ω² (dX)ᵀ η dX`, with η mostly plus as usual. In particular
in wall diamonds the physical metric takes the form
`(X 3)⁻² (dX)ᵀ η dX`.

Coordinates cover the flat space exactly once for `|t| ≤ π` and `Ω > 0`.
We use formulas also where Ω negative, still using `lor = Ω dX`. In
wall diamonds we record the specialization to

* stereographic (disk) model;
* the cylinder wall itself (`X 3 = 0`);
* FG collar frames (`Collar.frame`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Dia

set_option autoImplicit false

@[expose] public section
noncomputable section

open Matrix MeasureTheory Set
open scoped ContDiff Real Matrix.Norms.Elementwise Topology

/-! ## Cylinder -/

/-- Fourth spatial coordinate of sphere, recentered. -/
def axis (b : Bool) (q : V 4) : ℝ :=
  if b then -q 2 else q 3

/-- Three sphere coordinates used in the numerator. -/
def side (b : Bool) (q : V 4) : V 3 :=
  arr3 (q 0) (q 1) (if b then q 3 else q 2)

def assemble (b : Bool) (v : V 3) (a : ℝ) : V 4 :=
  arr4 (v 0) (v 1) (if b then -a else v 2) (if b then v 2 else a)

def scale (b : Bool) (p : ESU) : ℝ :=
  Real.cos p.1 + axis b p.2.1

def numer (b : Bool) (p : ESU) : V 4 :=
  vecT (Real.sin p.1) (side b p.2.1)

def coord (b : Bool) (p : ESU) : V 4 :=
  (scale b p)⁻¹ • numer b p

/-- Scale gradient (covector) in the cylinder frame. -/
def gradScale (b : Bool) (p : ESU) : V 4 :=
  vecT (-Real.sin p.1) (fun i => axis b (S3.basisAt p.2 (Pi.single i 1)))

def jacNum (b : Bool) (p : ESU) : Mat 4 4 :=
  Collar.block (Real.cos p.1) 0 0 (Matrix.of fun i j =>
    side b (S3.basisAt p.2 (Pi.single j 1)) i)

/-- Ω dX, mapping compact frame components to flat frame components. -/
def lor (b : Bool) (p : ESU) : Mat 4 4 :=
  jacNum b p - vecMulVec (coord b p) (gradScale b p)

def lorInv (b : Bool) (p : ESU) : Mat 4 4 := ESU.eta * (lor b p)ᵀ * ESU.eta

/-- The time cosine numerator in terms of flat coordinates. -/
def quad (X : V 4) : ℝ :=
  (1 + X ⬝ᵥ ESU.eta *ᵥ X) / 2

def factor (X : V 4) : ℝ :=
  (√(X 0 ^ 2 + quad X ^ 2))⁻¹

def stamp (X : V 4) : ℝ :=
  2 * Real.arctan (X 0 / ((factor X)⁻¹ + quad X))

/-- Principal diamond parametrization. -/
def embed (b : Bool) (X : V 4) : ESU :=
  (stamp X, sph.toSph (factor X • assemble b (sp X) (1 - quad X)))

/-- Shift to opposite diamond (antipode of all four spatial coordinates). -/
def antipode (p : ESU) : ESU := (p.1 + π, -p.2)

/-! ## Disk and collar (wall diamond) -/

def dscale (x : V 4) : ℝ := Real.cos (x 0) - sph.factor (sp x) * x 3

def dnumer (x : V 4) : V 4 :=
  ![Real.sin (x 0), sph.factor (sp x) * x 1, sph.factor (sp x) * x 2, defZ x]

def dcoord (x : V 4) : V 4 := (dscale x)⁻¹ • dnumer x

def dlor (x : V 4) : Mat 4 4 :=
  lor true (ESU.stereo.symm x) * Hyp.coframe x

def dembed (X : V 4) : V 4 := ESU.stereo (embed true X)

/-- Domain of validity of `dembed` (includes the whole closed upper half-space). -/
def valid (X : V 4) : Prop := 1 + factor X * X 3 ≠ 0

/-- Compact-to-flat frame change from the FG collar frame (no factor `co`). -/
def collarLor (y t : ℝ) (w : V 3) : Mat 4 4 :=
  dlor (Collar.pt y t w) * Collar.frame y w

/-- Shift that stays on same side of wall. -/
def wind (x : V 4) : V 4 := tx (x 0 + π) (-sp x)

def windJac : Mat 4 4 := Collar.border (-1)

/-- Reversal of flat radial coordinate. -/
def mirror : Mat 4 4 := Matrix.diagonal (arr4 1 1 1 (-1))

def radial : Mat 4 4 := Matrix.diagonal (arr4 (-1) 1 1 1)

/-! ## Wall -/

def wallScale (p : cyl) : ℝ := dscale (cylMap p)

def wallMap (p : cyl) : V 3 := imQ (dcoord (cylMap p))

def wallEmbed (Y : V 3) : cyl :=
  let x := dembed (packQ Y 0)
  (x 0, sph.toSph (sp x))

/-- Ω dY for wall collar frame. -/
def wallLor (p : cyl) : Mat 3 3 :=
  (collarLor 0 p.1 p.2.1).submatrix Fin.castSucc Fin.succ

/-- Preferred components to wall collar frame components. -/
def wallCo (p : cyl) : Mat 3 3 :=
  (Collar.invFrame 0 p.2.1 * jac cyl (flat 4) cylMap p).submatrix Fin.succ id

def wallEta : Mat 3 3 := Matrix.diagonal (arr3 (-1) 1 1)

def wallWind (p : cyl) : cyl := (p.1 + π, -p.2)

/-! ## Volume conventions -/

/-- Coordinate region for disk integrals. -/
def slab : Set (V 4) := {x | x 0 ∈ Ioc 0 (2*π) ∧ 0 < defZ x}

def upper : Set (V 4) := {X | 0 < X 3}

def wallVol : Measure cyl := (volume.restrict (Ioc 0 (2*π))).prod area2

/-- Jacobian determinant of flat-to-disk map. -/
def density (X : V 4) : ℝ :=
  factor X ^ 4 / sph.factor (sp (dembed X)) ^ 3

/-! ## API -/

class API : Prop where
  -- Cylinder inverse formulas
  factor_pos (X : V 4) : 0 < factor X
  stamp_mem (X : V 4) : |stamp X| < π
  embed_val (b : Bool) (X : V 4) :
    (embed b X).2.1 = factor X • assemble b (sp X) (1 - quad X)
  sin_stamp (X : V 4) : Real.sin (stamp X) = factor X * X 0
  cos_stamp (X : V 4) : Real.cos (stamp X) = factor X * quad X
  z_embed (X : V 4) : ESU.z (embed true X) = factor X * X 3
  scale_embed (b : Bool) (X : V 4) : scale b (embed b X) = factor X
  coord_embed (b : Bool) (X : V 4) : coord b (embed b X) = X
  embed_coord {b : Bool} {p : ESU} (hp : 0 < scale b p) (ht : |p.1| ≤ π) :
    embed b (coord b p) = p
  principal {b : Bool} {p : ESU} (hp : 0 < scale b p) :
    ∃ k : ℤ, p = ESU.shift (k * (2*π)) (embed b (coord b p))
  factor_coord {b : Bool} {p : ESU} (hp : scale b p ≠ 0) :
    factor (coord b p) = |scale b p|
  quad_coord {b : Bool} {p : ESU} (hp : scale b p ≠ 0) :
    scale b p * quad (coord b p) = Real.cos p.1
  dense (b : Bool) : Dense {p | scale b p ≠ 0}

  -- Point symmetries
  scale_antipode (b : Bool) (p : ESU) : scale b (antipode p) = - scale b p
  coord_antipode (b : Bool) (p : ESU) : coord b (antipode p) = coord b p
  lor_antipode (b : Bool) (p : ESU) : lor b (antipode p) = - lor b p

  scale_mirror (p : ESU) : scale true (ESU.mirror p) = scale true p
  coord_mirror (p : ESU) : coord true (ESU.mirror p) = mirror *ᵥ coord true p

  -- Cylinder derivatives and Lorentz frame
  contDiff_factor : ContDiff ℝ ∞ factor
  cd_embed (b : Bool) : Cd (flat 4) ESU ∞ (embed b)
  cm_scale (b : Bool) : Cm ESU ∞ (scale b)
  cm_numer (b : Bool) : Cm ESU ∞ (numer b)
  cm_gradScale (b : Bool) : Cm ESU ∞ (gradScale b)
  cm_jacNum (b : Bool) : Cm ESU ∞ (jacNum b)
  cmAt_coord {b : Bool} {p : ESU} (hp : scale b p ≠ 0) :
    CmAt ESU ∞ (coord b) p
  cmAt_lor {b : Bool} {p : ESU} (hp : scale b p ≠ 0) :
    CmAt ESU ∞ (lor b) p

  E_scale (b : Bool) (p : ESU) (i : Fin 4) :
    Ederiv i (scale b) p = gradScale b p i
  E_numer (b : Bool) (p : ESU) (i : Fin 4) :
    Ederiv i (numer b) p = (jacNum b p).col i
  jac_coord {b : Bool} {p : ESU} (hp : scale b p ≠ 0) :
    jac ESU (flat 4) (coord b) p = (scale b p)⁻¹ • (lor b p * ESU.coframe p)
  E_coord {b : Bool} {p : ESU} (hp : scale b p ≠ 0) (i : Fin 4) :
    Ederiv i (coord b) p = (scale b p)⁻¹ • (lor b p).col i
  jac_embed (b : Bool) (X : V 4) :
    ESU.coframe (embed b X) * jac (flat 4) ESU (embed b) X =
      factor X • lorInv b (embed b X)

  lor_orth {b : Bool} {p : ESU} (hp : scale b p ≠ 0) :
    (lor b p)ᵀ * ESU.eta * lor b p = ESU.eta
  lor_lorInv {b : Bool} {p : ESU} (hp : scale b p ≠ 0) :
    lor b p * lorInv b p = 1
  lorInv_lor {b : Bool} {p : ESU} (hp : scale b p ≠ 0) :
    lorInv b p * lor b p = 1
  det_lor {b : Bool} {p : ESU} (hp : scale b p ≠ 0) : (lor b p).det = 1
  time_lor {b : Bool} {p : ESU} (hp : 0 < scale b p) : 0 < lor b p 0 0

  -- Bounds
  factor_le (X : V 4) : factor X * (1 + ‖X‖) ≤ 4
  inv_factor_le (X : V 4) : (factor X)⁻¹ ≤ 10 * (1 + ‖X‖)^2
  lor_bound (b : Bool) (p : ESU) : ‖lor b p‖ ≤ 1 + ‖coord b p‖

  -- Disk correspondence
  scale_stereo (x : V 4) : scale true (ESU.stereo.symm x) = dscale x
  numer_stereo (x : V 4) : numer true (ESU.stereo.symm x) = dnumer x
  coord_stereo (x : V 4) : coord true (ESU.stereo.symm x) = dcoord x

  valid_of_nonneg {X : V 4} (hx : 0 ≤ X 3) : valid X
  isOpen_valid : IsOpen {X | valid X}
  valid_dcoord {x : V 4} (hx : 0 < dscale x) : valid (dcoord x)

  dembed_time (X : V 4) : dembed X 0 = stamp X
  stereo_dembed {X : V 4} (hx : valid X) : ESU.stereo.symm (dembed X) = embed true X
  dcoord_dembed {X : V 4} (hx : valid X) : dcoord (dembed X) = X
  dembed_dcoord {x : V 4} (hx : 0 < dscale x) (ht : |x 0| ≤ π) :
    dembed (dcoord x) = x
  dprincipal {x : V 4} (hx : 0 < dscale x) :
    ∃ k : ℤ, x = dembed (dcoord x) + tx (k * (2*π)) 0

  dscale_dembed {X : V 4} (hx : valid X) : dscale (dembed X) = factor X
  defZ_dembed {X : V 4} (hx : valid X) : defZ (dembed X) = factor X * X 3
  dcoord_last {x : V 4} (hx : dscale x ≠ 0) :
    dscale x * dcoord x 3 = defZ x
  factor_dcoord {x : V 4} (hx : dscale x ≠ 0) : factor (dcoord x) = |dscale x|
  ddense : Dense {x | dscale x ≠ 0}

  -- Disk derivatives
  contDiff_dscale : ContDiff ℝ ∞ dscale
  contDiff_dnumer : ContDiff ℝ ∞ dnumer
  contDiffAt_dcoord {x : V 4} (hx : dscale x ≠ 0) : ContDiffAt ℝ ∞ dcoord x
  contDiffAt_dlor {x : V 4} (hx : dscale x ≠ 0) : ContDiffAt ℝ ∞ dlor x
  contDiffAt_dembed {X : V 4} (hx : valid X) : ContDiffAt ℝ ∞ dembed X

  /-- The product extends from the punctured region. -/
  smooth_lor_num : ∃ L : V 4 → Mat 4 4, ContDiff ℝ ∞ L ∧
    ∀ x, dscale x ≠ 0 → dscale x • dlor x = L x

  jac_dcoord {x : V 4} (hx : dscale x ≠ 0) :
    jacmat dcoord x = (dscale x)⁻¹ • dlor x
  dlor_orth {x : V 4} (hx : dscale x ≠ 0) :
    (dlor x)ᵀ * ESU.eta * dlor x = bg x
  det_dlor {x : V 4} (hx : dscale x ≠ 0) :
    (dlor x).det = sph.factor (sp x) ^ 3
  det_dcoord {x : V 4} (hx : dscale x ≠ 0) :
    (jacmat dcoord x).det = sph.factor (sp x) ^ 3 / dscale x ^ 4
  jac_dembed {X : V 4} (hx : valid X) :
    jacmat dembed X = factor X • (dlor (dembed X))⁻¹
  det_dembed {X : V 4} (hx : valid X) :
    (jacmat dembed X).det = density X

  -- Winding and FG parity
  wind_wind (x : V 4) : wind (wind x) = x + tx (2*π) 0
  contDiff_wind : ContDiff ℝ ∞ wind
  jac_wind (x : V 4) : jacmat wind x = windJac
  defZ_wind (x : V 4) : defZ (wind x) = defZ x
  dscale_wind (x : V 4) : dscale (wind x) = - dscale x
  dcoord_wind (x : V 4) : dcoord (wind x) = mirror *ᵥ dcoord x
  dlor_wind {x : V 4} (hx : dscale x ≠ 0) :
    dlor (wind x) * windJac = - (mirror * dlor x)

  dscale_pt_neg {y : ℝ} (hy : |y| < 2) (t : ℝ) {w : V 3} (hw : w ⬝ᵥ w = 1) :
    dscale (Collar.pt (-y) t w) = dscale (Collar.pt y t w)
  dcoord_pt_neg {y : ℝ} (hy : |y| < 2) (t : ℝ) {w : V 3} (hw : w ⬝ᵥ w = 1) :
    dcoord (Collar.pt (-y) t w) = mirror *ᵥ dcoord (Collar.pt y t w)
  collarLor_neg {y : ℝ} (hy : |y| < 2) {t : ℝ} {w : V 3} (hw : w ⬝ᵥ w = 1)
      (hs : dscale (Collar.pt y t w) ≠ 0) :
    collarLor (-y) t w = mirror * collarLor y t w * radial

  -- Wall
  dcoord_cylMap (p : cyl) : dcoord (cylMap p) = packQ (wallMap p) 0
  dembed_wall (Y : V 3) : dembed (packQ Y 0) = cylMap (wallEmbed Y)
  factor_wallMap {p : cyl} (hp : wallScale p ≠ 0) :
    factor (packQ (wallMap p) 0) = |wallScale p|
  wallScale_wallEmbed (Y : V 3) : wallScale (wallEmbed Y) = factor (packQ Y 0)
  wallMap_wallEmbed (Y : V 3) : wallMap (wallEmbed Y) = Y
  wallEmbed_wallMap {p : cyl} (hp : 0 < wallScale p) (ht : |p.1| ≤ π) :
    wallEmbed (wallMap p) = p

  wallScale_wind (p : cyl) : wallScale (wallWind p) = - wallScale p
  wallMap_wind (p : cyl) : wallMap (wallWind p) = wallMap p
  wallLor_wind {p : cyl} (hp : wallScale p ≠ 0) : wallLor (wallWind p) = wallLor p
  wallDense : Dense {p | wallScale p ≠ 0}

  cm_wallScale : Cm cyl ∞ wallScale
  cmAt_wallMap {p : cyl} (hp : wallScale p ≠ 0) : CmAt cyl ∞ wallMap p
  cmAt_wallLor {p : cyl} (hp : wallScale p ≠ 0) : CmAt cyl ∞ wallLor p
  cd_wallEmbed : Cd (flat 3) cyl ∞ wallEmbed

  collarLor_wall {p : cyl} (hp : wallScale p ≠ 0) (t : ℝ) (v : V 3) :
    collarLor 0 p.1 p.2.1 *ᵥ tx t v = packQ (wallLor p *ᵥ v) t
  wallLor_orth {p : cyl} (hp : wallScale p ≠ 0) :
    (wallLor p)ᵀ * wallEta * wallLor p = Collar.tang 0 p.2.1
  det_wallLor {p : cyl} (hp : wallScale p ≠ 0) : (wallLor p).det = -1
  wallLor_bound {p : cyl} (hp : wallScale p ≠ 0) :
    ‖wallLor p‖ + ‖(wallLor p)⁻¹‖ ≤ 1000 * (1 + ‖wallMap p‖)

  wallCo_mul (p : cyl) (v : V 3) :
    Collar.frame 0 p.2.1 *ᵥ tx 0 (wallCo p *ᵥ v) =
      jac cyl (flat 4) cylMap p *ᵥ v
  det_wallCo_ne (p : cyl) : (wallCo p).det ≠ 0
  jac_wallMap {p : cyl} (hp : wallScale p ≠ 0) :
    jac cyl (flat 3) wallMap p = (wallScale p)⁻¹ • (wallLor p * wallCo p)

  -- Volume
  integral_disk {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      {F : V 4 → E} (hi : IntegrableOn F slab)
      (hw : ∀ x, 0 < defZ x → F (wind x) = F x) :
    IntegrableOn (fun X => density X • F (dembed X)) upper ∧
    (∫ x in slab, F x) = (2:ℝ) • ∫ X in upper, density X • F (dembed X)

  integral_wall {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      {F : cyl → E} (hi : Integrable F wallVol) (hw : ∀ p, F (wallWind p) = F p) :
    Integrable (fun Y => factor (packQ Y 0) ^ 3 • F (wallEmbed Y)) ∧
    (∫ p, F p ∂wallVol) = (2:ℝ) • ∫ Y, factor (packQ Y 0) ^ 3 • F (wallEmbed Y)

export API
  (factor_pos stamp_mem embed_val sin_stamp cos_stamp z_embed scale_embed coord_embed
   embed_coord principal factor_coord quad_coord dense scale_antipode coord_antipode
   lor_antipode scale_mirror coord_mirror contDiff_factor cd_embed cm_scale cm_numer
   cm_gradScale cm_jacNum cmAt_coord cmAt_lor E_scale E_numer jac_coord E_coord jac_embed
   lor_orth lor_lorInv lorInv_lor det_lor time_lor factor_le inv_factor_le lor_bound scale_stereo
   numer_stereo coord_stereo valid_of_nonneg isOpen_valid valid_dcoord dembed_time stereo_dembed
   dcoord_dembed dembed_dcoord dprincipal dscale_dembed defZ_dembed dcoord_last factor_dcoord
   ddense contDiff_dscale contDiff_dnumer contDiffAt_dcoord contDiffAt_dlor contDiffAt_dembed
   smooth_lor_num jac_dcoord dlor_orth det_dlor det_dcoord jac_dembed det_dembed wind_wind
   contDiff_wind jac_wind defZ_wind dscale_wind dcoord_wind dlor_wind dscale_pt_neg dcoord_pt_neg
   collarLor_neg dcoord_cylMap dembed_wall factor_wallMap wallScale_wallEmbed wallMap_wallEmbed
   wallEmbed_wallMap wallScale_wind wallMap_wind wallLor_wind wallDense cm_wallScale cmAt_wallMap
   cmAt_wallLor cd_wallEmbed collarLor_wall wallLor_orth det_wallLor wallLor_bound wallCo_mul
   det_wallCo_ne jac_wallMap integral_disk integral_wall)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Dia
