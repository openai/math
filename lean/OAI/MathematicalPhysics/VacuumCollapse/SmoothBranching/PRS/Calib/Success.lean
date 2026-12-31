module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Calib.Fit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Signal.Packet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.OutwardHouseBoilerPof
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Manifest.Edges
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Circuit.Badge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Way.Warranty
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlBankZoom

/-!
# Design certificate

Ordinary warranties for each segment, jointly preparing
the macro problem along a raw path.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Calib

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Cyl Filter Stab.Port
open scoped ContDiff

/-- Segment data accompanying a calibration: jet targets, damping speed, and
bounds accompanying various protocols. -/
structure High where
  j : ℕ → ℕ
  waveJets : ℕ → ℕ
  speed : ℕ → ℝ
  δ : ℕ → ℝ
  airCost : ℕ → ℝ
  wayCost : ℕ → ℝ
  fee : ℕ → ℝ

/-- The ordinary warranty we require. This is designed for application at large
frequency and arbitrarily late segments; importantly the tolerances are independent
of that frequency, and the assertion remains robust when mixing two nearby stations.
This is used in connecting different laser constructions. -/
structure Success (c : Calib) (h : High) (k : ℕ) (a : Road) (m : Manifest) : Prop where
  match_node : c.nodes.Match a.schedule Node.shift
  match_wage : c.wage.Match a.schedule (fun _ => id)
  high : Tendsto h.j atTop atTop
  high_wave : Tendsto h.waveJets atTop atTop
  speed_hi (n : ℕ) : 100 ≤ h.speed n
  δ_pos (n : ℕ) : 0 < h.δ n
  δ_le {n n' : ℕ} (hl : n ≤ n'+1) (hr : n' ≤ n+1) : h.δ n ≤ m.δ n'
  D_cont (n : ℕ) : Continuous (c.D n)
  D_join (n : ℕ) : c.D (n+1) 0 = c.D n 1 / 4
  D_large (n : ℕ) (t : unitInterval) :
    Real.exp (100 * max (h.speed n) (m.toll n)) ≤ c.D n t
  tol_pos (n : ℕ) : 0 < c.tol n
  w_pos (n : ℕ) : 0 < c.w n
  knob_pos (n : ℕ) : 0 < c.knob n
  w_le (n : ℕ) : c.w n ≤ 1 / (n+1:ℝ)
  knob_le (n : ℕ) : c.knob n ≤ c.w n ^ 4 / (n+1:ℝ)
  way {n : ℕ} {t : unitInterval} {s : Site} :
    c.Fits k a m n t s →
    Way.Warranty (h.δ n) (h.wayCost n) (Flight.cap (k+n)) (h.j n) s.way
  tiny {n : ℕ} {t : unitInterval} {s : Site} :
    c.Fits k a m n t s → IsCd ∞ s.g → IsCd ∞ s.T →
    s.way.TinyWarranty s.T n (h.j n)
  air {n : ℕ} {t : unitInterval} {s : Site} :
    c.Fits k a m n t s → IsCd ∞ s.g → IsCd ∞ s.T → ∀ b : Bool,
    Signal.Air (h.j n) (h.waveJets n) (h.airCost n) (h.speed n)
        (gout b s.g) (Boiler.Pof b s.g s.T)
  echo {n : ℕ} {t : unitInterval} {s : Site} :
    c.Fits k a m n t s → IsCd ∞ s.g → IsCd ∞ s.T → ∀ (b : Bool) (x : V 4),
    Boiler.Pof b s.g s.T (x + tx s.period 0) = Boiler.Pof b s.g s.T x
  link {n : ℕ} {t : unitInterval} {s : Site} :
    c.Fits k a m n t s → IsCd ∞ s.g → IsCd ∞ s.T →
    (∀ i, s.has i → 10 ≤ s.wait i) →
    Circuit.Badge n t (h.j n) (c.D n t) (h.fee n) s

/-- Preparation along the whole road, after increasing spans if necessary. -/
class API : Prop where
  choose : ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ a : Road, a.Good k →
    ∃ S : Schedule, (∀ n, a.pitch n ∣ S.ticks n) ∧
    ∀ m : Manifest, Manifest.Edges k (a.reschedule S) m →
      ∃ c h, Success c h k (a.reschedule S) m

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Calib
