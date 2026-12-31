module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Band.Stall
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.Stage
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SkylineLaw
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChargingGeometry.ChargingGeometryRay


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.LayerCharging
open Analysis.AsymptoticField Skyline
open scoped FastPack

variable [Scale]

section
variable [MovingLoop]
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Frame X] {a : Tile X}

/-- Time differentiation as a density. -/
def PiT : TrigonometricField a →L[𝓒] TrigonometricField a :=
  TrigonometricField.dt + (strain : TrigonometricField a) • ContinuousLinearMap.id 𝓒 _

theorem PiT_apply (f : TrigonometricField a) : PiT f = TrigonometricField.dt f + strain * f := rfl

end

variable [Params] [FarApart]

/-- Base momentum solver (properties: `MalletLaw`). -/
class Mallet where
  /-- Inputs: calibration constant `c`, Hamiltonian coefficients `h`. -/
  tap : Block → Strip → 𝓡 → Co Plain → Blank
  /-- For comparison of baseline widths. -/
  nominal : Block → Strip → Plain
  /-- A smooth extension of the leading geodesic from day regions. -/
  pp : Block → Strip → Plain

export Mallet (tap)

namespace Blank

variable [MovingLoop]

/-- Momentum residual without transverse drift. -/
def residual (z : Blank) (h : Co Plain) : Plain :=
  PiT z.ub + stride (Co.flux h z.ub)

/-- Transverse drift. The scale here cancels the floor scale in `low`. -/
def wind (z : Blank) (h : Co Plain) : Plain :=
  -(ns (-20000) • z.residual h) * Ring.inverse z.low

/-- Acceptable inputs. -/
structure Fed (slow : Bool) (r : ℝ) (c : 𝓡) (h : Co Plain) : Prop where
  rate_one : 1 ≤ r
  rate_le : r ≤ ‖Bc‖
  clear : Co.All (Clear slow r) h
  norm : ‖h‖ ≤ scalePowerNorm (-0.84)
  cal : ‖c - 1‖ ≤ scalePowerNorm (-0.84)

variable [Skyline]

/-- Extra conditions for actual solutions. -/
structure Audit (b : Block) (i : Strip) (h : Co Plain) (z : Blank) : Prop where
  tiny {x} : x ∈ plain.dom → Corridor b i x.2 →
    Co.All (fun f => ‖dqP f x‖ ≤ scalePowerNorm (-70)) h
  flux {x} : x ∈ plain.dom → (Corridor b i x.2 ∨ Skyline.thread b i x.2 = 0) →
    dqP (Co.flux h z.ub) x = Co.vel h z.ub x * dqP z.ub x

variable [Mallet]

/-- Additional conclusions on audited solutions. -/
structure Verified (slow : Bool) (r : ℝ) (b : Block) (i : Strip)
    (h : Co Plain) (z : Blank) : Prop where
  low_pos {x} : x ∈ plain.dom → 0 < cre (z.low x)
  low_lower {x} : x ∈ plain.dom → scalePowerNorm (-20010) ≤ ‖z.low x‖
  low_jet {x} : x ∈ plain.dom → JetBound (plainCap slow r x) z.low x ‖z.low x‖
  low_rel {x} : x ∈ plain.dom →
    ‖z.low x - Mallet.nominal b i x‖ ≤ scalePowerNorm (-0.83) * ‖z.low x‖
  low_unit : IsUnit z.low
  slope_lower {x} : x ∈ plain.dom → Corridor b i x.2 →
    scalePowerNorm (-10) ≤ ‖dqP z.ub x‖
  vacuum {x} : x ∈ plain.dom → Skyline.thread b i x.2 = 0 → dqP z.ub x = 0

  wind_clear : Clear slow r (z.wind h)
  wind_bound : ‖z.wind h‖ ≤ scalePowerNorm 20
  wind_zero {x} : x ∈ plain.dom →
    (day b i x.2 ≠ 0 ∨ night b i x.2 ≠ 0 ∨ 2 / 3 ≤ Frame.t x) → z.wind h x = 0

  momentum : z.residual h + z.wind h * dqP z.ub = 0
  continuity : PiT z.low + stride (Co.vel h z.ub * z.low) +
    dqP (z.wind h * z.low) = 0

variable [Layout] [ChargingGeometry.Selected] [ChargingGeometry.Ray]

/-- Properties available even on non-audited solutions. The fluxes are
at **fixed** passive labels. Here all widths are per unit cell coordinate,
so in particular `low` would be multiplied by `eta` in strip equations. -/
structure Result (slow : Bool) (r : ℝ) (b : Block) (i : Strip) (c : 𝓡)
    (h : Co Plain) (z : Blank) : Prop where
  fed : Fed slow r c h
  ub_clear : Clear slow r z.ub
  k_clear : Clear slow r z.k
  low_clear : Clear slow r z.low

  ub_bound {x} : x ∈ plain.dom → ‖z.ub x‖ ≤ max 1 ‖lab b i x.2‖
  ub_dilute {x} : x ∈ plain.dom →
    ‖z.ub x‖ ≤ max 1 (‖lab b i x.2‖ / ‖MovingLoop.len (Frame.t x)‖)
  k_bound : ‖z.k‖ ≤ 1
  k_pos {x} : x ∈ plain.dom → 0 < cre (z.k x)
  k_lower {x} : x ∈ plain.dom → scalePowerNorm (-4) ≤ ‖z.k x‖
  k_dilute {x} : x ∈ plain.dom → Frame.t x ≤ ChargingGeometry.join →
    ‖MovingLoop.g (point x)‖ * ‖z.k x‖ ≤ ChargingGeometry.diskCost
  low_bound : ‖z.low‖ ≤ scalePowerNorm (-19990)

  residual_zero {x} : x ∈ plain.dom →
    (day b i x.2 ≠ 0 ∨ night b i x.2 ≠ 0 ∨ 2 / 3 ≤ Frame.t x) → z.residual h x = 0

  ub_close {x} : x ∈ plain.dom →
    (day b i x.2 ≠ 0 ∨ 2 / 3 ≤ Frame.t x) →
    ‖z.ub x - ChargingGeometry.Ray.P (lab b i x.2) (point x)‖ ≤
      scalePowerNorm (-0.84) * max 1 ‖ChargingGeometry.Ray.P (lab b i x.2) (point x)‖
  vel_close {x} : x ∈ plain.dom →
    (day b i x.2 ≠ 0 ∨ 2 / 3 ≤ Frame.t x) →
    ‖Co.vel h z.ub x - ChargingGeometry.Ray.P (lab b i x.2) (point x)‖ ≤
      scalePowerNorm (-0.84) * max 1 ‖ChargingGeometry.Ray.P (lab b i x.2) (point x)‖
  k_close {x} : x ∈ plain.dom →
    (day b i x.2 ≠ 0 ∨ 2 / 3 ≤ Frame.t x) →
    ‖z.k x - ChargingGeometry.Ray.J (lab b i x.2) (point x)‖ ≤
      scalePowerNorm (-0.84) * ‖ChargingGeometry.Ray.J (lab b i x.2) (point x)‖
  low_day {x} : x ∈ plain.dom → day b i x.2 = 1 →
    z.low x = (c ^ 2 * ns (-20000)) • z.k x
  k_continuity {x} : x ∈ plain.dom →
    (day b i x.2 ≠ 0 ∨ 2 / 3 ≤ Frame.t x) →
    PiT z.k x + stride (Co.vel h z.ub * z.k) x = 0

  ub_mass {t y q} : t ∈ hours.dom → y ∈ yBand.dom → q ∈ qBand.dom →
    (day b i q ≠ 0 ∨ 2 / 3 ≤ t) → 1 < ‖lab b i q‖ →
    intervalIntegral 0 1 (fun x => MovingLoop.g (t, x) • z.ub (((t, x), y), q)) =
      cOfReal (c ^ 2 * lab b i q * MovingLoop.len ChargingGeometry.calm)
  k_mass {t y q} : t ∈ hours.dom → y ∈ yBand.dom → q ∈ qBand.dom →
    (day b i q ≠ 0 ∨ 2 / 3 ≤ t) →
    intervalIntegral 0 1 (fun x => MovingLoop.g (t, x) • z.k (((t, x), y), q)) =
      cOfReal (MovingLoop.len ChargingGeometry.calm)

  ub_night {x} : x ∈ plain.dom → night b i x.2 ≠ 0 → ‖z.ub x‖ ≤ scalePowerNorm (-0.84)
  ub_join {x} : x ∈ plain.dom → night b i x.2 ≠ 0 → gamma b i x.2 = 0 →
    Frame.t x = ChargingGeometry.join → z.ub x = 0
  ub_flat {y q} : y ∈ yBand.dom → q ∈ qBand.dom →
    night b i q ≠ 0 → gamma b i q = 0 →
    (∀ p ∈ skin.dom, dqP (Co.flux h z.ub) ((p, y), q) =
      Co.vel h z.ub ((p, y), q) * dqP z.ub ((p, y), q)) →
    ∀ p ∈ skin.dom, dqP z.ub ((p, y), q) = 0

  verify : Audit b i h z → Verified slow r b i h z

end Blank

variable [MovingLoop] [Layout] [Skyline] [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Mallet]

class MalletLaw : Prop where
  result (b i) {slow r c h} : Blank.Fed slow r c h →
    Blank.Result slow r b i c h (tap b i c h)

  disc (b i) {slow r} {c : 𝓡 → 𝓡} {h : 𝓡 → Co Plain} :
    Disc c → Disc h → (∀ z, ‖z‖ < 1 → Blank.Fed slow r (c z) (h z)) →
    Blank.Disc (fun z => tap b i (c z) (h z))

  /-- Locality across strip faces (where one of the two masks is always 1). -/
  congr {slow r c h} {slow' r' h'} {b i y q} {b' i' y' q'} :
    Blank.Fed slow r c h → Blank.Fed slow' r' c h' →
    y ∈ yBand.dom → q ∈ qBand.dom → y' ∈ yBand.dom → q' ∈ qBand.dom →
    ¬ Corridor b i q →
    lab b i q = lab b' i' q' →
    day b i q = day b' i' q' →
    night b i q = night b' i' q' →
    wideDay b i q = wideDay b' i' q' →
    gamma b i q = gamma b' i' q' →
    (∀ p ∈ skin.dom,
      Co.map (fun f => f ((p, y), q)) h = Co.map (fun f => f ((p, y'), q')) h') →
    ∀ p ∈ skin.dom,
      (tap b i c h).ub ((p, y), q) = (tap b' i' c h').ub ((p, y'), q') ∧
      (tap b i c h).k ((p, y), q) = (tap b' i' c h').k ((p, y'), q') ∧
      (tap b i c h).low ((p, y), q) = (tap b' i' c h').low ((p, y'), q')

  pp_clear (b i) : Clear true 1 (Mallet.pp b i)
  pp_eq {b i x} : x ∈ plain.dom → day b i x.2 ≠ 0 →
    Mallet.pp b i x = ChargingGeometry.Ray.P (lab b i x.2) (point x)
  pp_slope {b i x} : x ∈ plain.dom → day b i x.2 ≠ 0 →
    dqP (Mallet.pp b i) x =
      cOfReal (dirDerivWithin Set.univ 1 (lab b i) x.2 *
        ChargingGeometry.Ray.J (lab b i x.2) (point x))

  wind_disc {z : 𝓡 → Blank} {h : 𝓡 → Co Plain} {slow r b i} :
    Blank.Disc z → Disc h →
    (∀ x, ‖x‖ < 1 → Blank.Verified slow r b i (h x) (z x)) →
    Disc (fun x => (z x).wind (h x))

/-!
## Particle stability across clear stretches

Paper II A4.10. API for variation bounds in the stretches where momentum
is a coordinate, using approximate path stability on the imposed geometry.
-/

/-- Velocity in material and strip coordinates before introducing gratings. -/
def Blank.drift (z : Blank) (h : Co Plain) (y : 𝓡)
    (t : 𝓡) (p : 𝓡 × 𝓡) : 𝓡 × 𝓡 :=
  (cre (Co.vel h z.ub (((t, p.1), y), p.2)) / MovingLoop.g (t, p.1),
   cre (z.wind h (((t, p.1), y), p.2)))

class DriftLaw : Prop where
  /-- Stability up to time 0.85, for paths in the strictly clear set. -/
  clearBound {slow r b i c h z y} :
    Blank.Result slow r b i c h z → Blank.Audit b i h z → y ∈ yBand.dom →
    qBand.ClearBound hours.dom {q | day b i q = 0 ∧ night b i q = 0}
      (z.drift h y) (scalePowerNorm 1000)

end HarmonicTransfer.LayerCharging

end

end OAI.MathematicalPhysics.NavierStokes
