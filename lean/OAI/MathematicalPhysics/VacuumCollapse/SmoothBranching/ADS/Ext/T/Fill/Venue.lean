module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Zoom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot.Spot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloAir
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloDawn
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWardenHealthy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.WardenRepair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWardenTaut
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Guarantee

/-!
# Entering an annulus

Access to the reference metric field and to its correction incorporating
the quiet collar. For each annulus we use:

* a fixed field (the venue) through the iteration, including the
  private disk hard part where applicable,
* a stationary, vacuum field on the collar (the quiet band of the
  annulus), including at the preliminary stage with temporary depth origin,
* control through the collar, and in particular the drift guarantee
  for resetting between these fields.

See ADS `dann` (annular data) and `tglide`. All statements here
are at one step (or at dawn, main lane).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Stage Silo Glide
open scoped ContDiff Matrix Matrix.Norms.Elementwise

/-! ## Fixed metric -/

section

variable [Zoom]

/-- The conditions just on the venue; independent of which precise
annulus we use. Includes exact axial periods for the private disks; as
with time, we formulate this over K with integer multiples. -/
structure Firm (w : ℝ) (l : Lane) (mz : K) (v : Cloth K) (raw : Hy (Cloth ℝ)) : Prop where
  width : UniformZ w v
  wholes (x) : Wholesome 1e-6 (v x)
  time {t} (ht : IntK (t / (2 * K.pi))) (x) : v (AxK.shiftT t x) = v x
  axial {z} (hz : IntK (mz * z / (2 * K.pi))) (x) :
    v (AxK.rot z x) = AxK.rotM z * v x * (AxK.rotM z)ᵀ
  toric (hl : l = .main) (x) : AxK.ToricAt v x
  rev (hl : l = .main) (x) : AxK.ReversibleAt v x
  mink (x) (hr : 4 ≤ Hall.radius x) : v x = keta 4
  models : ModelsOn v raw Set.univ
  tame : TameZ raw (Set.univ : Set (KV 4))
  smooth : Ev (ContDiff ℝ ∞ raw)
  time_raw : Ev (∀ x, raw (Ax.shiftT (2 * Real.pi) x) = raw x)

theorem Firm.symm {w : ℝ} {l : Lane} {mz : K} {v : Cloth K} {raw : Hy (Cloth ℝ)}
    (h : Firm w l mz v raw) (x : KV 4) : (v x).IsSymm := (h.wholes x).symm

end

/-! ## Collar data -/

variable [Request] [Design] [Forecast] [Block]

/-- Generous width cost for the stationary annulus. Includes loss incurred
using the main iteration outcome to prepare the satellite disks. -/
def cost (l : Lane) : ℝ :=
  1e50 * (if l = .main then (s 581 : ℝ) else (s 476 : ℝ))

open Classical in
def costNow [Script] [Zoom] [Desk] [Desk.Compact] [Scenario] : ℝ :=
  if Desk.Late then 0 else cost Scenario.lane

def bill (l : Lane) : ℝ :=
  1.71 * (l.startWt * firstMenu.ratio) * firstMenu.K

/-- Availability of the annulus and fixed field at a step, with the start price
conclusion requested only when early. Drift control is needed even at late
steps when the fixed scales may no longer be tiny. -/
structure Upon [Zoom] (w : ℝ) (early : Prop) (h : Hall K) (v : Cloth K)
    (raw : Hy (Cloth ℝ)) : Prop extends Firm w h.lane h.mz v raw where
  regular : h.ann.Regular w
  vacuum (x) (hq : h.ann.Quiet (h.ann.pitch x)) :
    EE.Spot.ricci h.ann.gCart x = h.lam • h.ann.gCart x
  ticket : early → ∀ x, h.ann.Quiet (h.ann.pitch x) → Price (bill h.lane) (h.ann.gCart x - v x)
  drift : Drift v (fun _ => repairK h.ann v)
    (h.d ^ (if h.lane = .main then s 660 else s 561))
  level (n : ℕ) (hn : n ≤ 6) (x) (hq : h.ann.Quiet (h.ann.pitch x))
    (hs : Fin n → KV 4) (unit : ∀ j i, |hs j i| ≤ 1) :
    |iterZ n h.level x hs| ≤ (h.d ^ s 632)⁻¹
  disk (hl : h.lane ≠ .main) (x) (hx : 0 < h.level x) :
    2 < Hall.radius x ∧ Hall.radius x < 4
  reef (x) (hx : h.ann.Near (h.ann.pitch x)) : |h.R x - 0.005| ≤ 0.00001
  nudge (hl : h.lane = .main) (x) (lo : -0.1 ≤ h.off x) (hi : h.off x ≤ 0.049) :
    h.floor x ≤ 0.049 ∧ h.d ^ s 640 < h.level x ∧ |h.R x - 0.005| ≤ 0.00001

/-! ## Guarantees -/

variable [Aperture] [Vista]

class DawnHub [Early] : Prop where
  holds : Upon (cost .main) True dawnHallK dawnVenueK dawnVenue

open Stage.Scenario
open Calendar (slip)
attribute [local instance] Scenario.calendar

class Entry [Script] : Prop where
  holds [Zoom] [Desk] [Desk.Compact] [Scenario] :
    Upon costNow (¬ Desk.Late) hall venue point.venue
  budget [Zoom] [Desk] [Desk.Compact] [Scenario] [Bell] [AlmanacTables] (i : ℤ)
    (hi : Calendar.Run i) : costNow ≤ fee (slip i).x (slip i).page
  gap [Zoom] [Desk] [Desk.Compact] [Scenario] [Bell] [AlmanacTables] (i : ℤ)
    (hi : Calendar.Run i) : 1e6 * ((slip i).oldX ^ 10)⁻¹ < hall.ann.a * hall.ann.quiet / 3
  charge [Zoom] [Desk] [Desk.Compact] [Scenario] [Bell] [AlmanacTables] (i : ℤ)
    (hi : Calendar.Run i) (h : (slip i).age = 0) :
    bill hall.lane = 1.71 * (slip i).f * (slip i).page.K

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill
