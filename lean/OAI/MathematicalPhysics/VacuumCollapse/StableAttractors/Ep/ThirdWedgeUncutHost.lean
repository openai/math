module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondESetup
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutNice
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeRims
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonScales
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SecondFoundryDistrict
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.LinOrbit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneMessage
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Def

/-!
# Output specifications: global geometry and macro estimates (EUncut)

These are facades for using the uncut solution via its rough bounds. More
derivatives away (inverse-subpower distance) from the marked ray are also
supplied here. The alignment chart is part of the output; the
estimates in this file are in **Eulerian** coordinates, unless noted.

* `MapBook`: the chart
* `HostBook`: low field, host predictor
* `UBook`: actual field, incl ribbon rough bounds
* `UVacuum`: equations
* `UCouple`: comparison (stability or smoothing)

They work the same for raw and nice (including *globally extended*
host). Wedge through drum 95 defined by **raw** alignment map, even for nice.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

@[expose] public section
noncomputable section

open Wedge Cyl ER

variable [Epoch]

/-- Negligible jet. -/
structure Evap {E F ι : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ∞) (f : ℋ (E → F)) (x : ℋ E) : Prop where
  uc : UCAt k f x
  bound (w : List ι) : w.length ≤ k → K.Negl (pds w f x)

/-- Full-space low order for comparison to station. -/
def kHost := 30 * root / 100

variable (k : ℋ Knob)

/-- Eulerian wedge, via raw alignment. -/
def EuInside (x : ℋ (X 4)) : Prop :=
  Ev (chartInvOn k x ∈ (drum 95).wedge)

/-- In the Eulerian wedge with inverse-subpower separation from the ray in aligned. -/
def EuMacro (x : ℋ (X 4)) : Prop :=
  EuInside k x ∧ K.Lo 0 ‖(drum 95).rel (chartInvOn k x)‖

/-- The maps respect both rates, with the key rate saving for high derivatives:
the first derivative is itself order one at speed `RI`. See also Drift.raise_iso
(so similarly at every larger speed) in Calc.Reprice and Drift.fits_inv in Calc.Implicit. -/
structure MapSpeed (φ : ℋ (X 4 → X 4)) (x : ℋ (X 4)) : Prop where
  low : ordinary.Drift kHost φ x (fun _ => 1) 1
  high : K.g.Drift ⊤ φ x (fun _ => RI) RI⁻¹

/-- Frame `z` and alignment maps `φ` (aligned to Eulerian), `ψ` (inverse). -/
structure MapBook (z : ℋ (ℝ → Source.Frame cfg)) (φ ψ : ℋ (X 4 → X 4)) : Prop where
  near : Ev (Nearby fun t => (z t).1)
  valid : Ev (∀ t, (z t).1.Valid)
  left : Ev (Function.LeftInverse ψ φ)
  right : Ev (Function.RightInverse ψ φ)
  periodic : Ev (Function.Periodic z Δ)
  periodic_chart : Ev (Cyl.Periodic (φ - id) Δ)
  periodic_inv : Ev (Cyl.Periodic (ψ - id) Δ)
  low (x : ℋ ℝ) : ordinary.Sym kHost z x (fun _ => 1) 1
  high (x : ℋ ℝ) : K.g.Sym ⊤ z x (fun _ => RI) 1
  close (x : ℋ ℝ) :
    K.g.Sym ⊤ (z - station.frame) x (fun _ => RI) (H.val ^ (-0.55 : ℝ))
  speed_chart (x : ℋ (X 4)) : MapSpeed φ x
  low_chart (x : ℋ (X 4)) : ordinary.Sym kHost (φ - id) x (fun _ => 1) 1
  high_chart (x : ℋ (X 4)) : K.g.Sym ⊤ (φ - id) x (fun _ => RI) 1
  close_chart (x : ℋ (X 4)) :
    K.g.Sym ⊤ (φ - station.orbit.phi) x (fun _ => RI) (H.val ^ (-0.55 : ℝ))
  speed_inv (x : ℋ (X 4)) : MapSpeed ψ x
  low_inv (x : ℋ (X 4)) : ordinary.Sym kHost (ψ - id) x (fun _ => 1) 1
  high_inv (x : ℋ (X 4)) : K.g.Sym ⊤ (ψ - id) x (fun _ => RI) 1
  close_inv (x : ℋ (X 4)) :
    K.g.Sym ⊤ (ψ - station.orbit.psi) x (fun _ => RI) (H.val ^ (-0.55 : ℝ))

/-- Host estimates, including the gate prediction: in macro, station approximation
with a sharper error if we include the gate response (read any station linear response
to `readMail` and scale by `readGain`). -/
structure HostBook (G : ℋ TenF) : Prop where
  periodic : Ev (Cyl.Periodic G Δ)
  regular : ∃ C : ℝ, Ev (Ray.Regular (tensor G) C)
  low (x : ℋ (X 4)) : ordinary.Sym kHost G x (fun _ => 1) 1
  close_tube (x : ℋ (X 4)) : Ev (x ∈ Cyl.tube 1) →
    K.g.Sym kHost (G - station.g .inner) x (fun _ => 1) (H.val ^ (-0.55 : ℝ))
  close_tensor (x : ℋ (X 4)) :
    K.g.Sym kHost (tensor G - stationI) x (fun _ => 1) (H.val ^ (-0.55 : ℝ))
  high {x : ℋ (X 4)} : EuMacro k x → K.g.Sym ⊤ G x (fun _ => RI) 1
  high_close {x : ℋ (X 4)} : EuMacro k x →
    K.g.Sym ⊤ (G - station.g .inner) x (fun _ => RI) (H.val ^ (-0.55 : ℝ))
  predict {r : ℋ (Aug.Run cfg ℝ)} :
    Ev (station.orbit.LinOrbit (0, readMail k.2, 0) r) →
    ∀ {x : ℋ (X 4)}, EuMacro k x →
      K.g.Sym ⊤ (G - station.g .inner - readGain • r.g) x
        (fun _ => RI) (H.val ^ (-0.72 : ℝ))

/-- Total uncut field `U` and comparison with host `G`. Despite its name,
`low_noise` bounds wave contribution (or total minus host after smoothing),
*not* the noise in the equation. -/
structure UBook (G U : ℋ TenF) : Prop where
  periodic : Ev (Cyl.Periodic U Δ)
  regular : Ev (Ray.Regular (tensor U) (H.val ^ 10))
  compact : ∃ C : ℝ, Ev (∀ x, temporalSize (tensor U x) ≤ C)
  low (x : ℋ (X 4)) : K.g.Sym kHost U x (fun _ => H.val ^ 4) 1
  low_noise (x : ℋ (X 4)) :
    K.g.Sym kHost (U - G) x (fun _ => H.val ^ 4) (H.val ^ (-0.75 : ℝ))
  high {x : ℋ (X 4)} : EuMacro k x → K.g.Sym ⊤ U x (fun _ => H.val ^ 4) 1

/-- Reduced equation, constraint and Ricci negligible to order `n`. -/
structure UVacuum (U : ℋ TenF) (x : ℋ (X 4)) (n : ℕ∞) : Prop where
  acc : Evap n ((station.law .inner).F U) x
  vec : Evap n ((station.law .inner).C U) x
  ric (y : ℋ (X 4)) : Evap n (ric (Gate.physical (tensor U) y)) x

/-- Geometry, host and total field estimates, and vacuum (basic and macro). -/
structure UView (z : ℋ (ℝ → Source.Frame cfg)) (φ ψ : ℋ (X 4 → X 4)) (G U : ℋ TenF) :
    Prop where
  maps : MapBook z φ ψ
  host : HostBook k G
  u : UBook k G U
  vacuum {x : ℋ (X 4)} : EuInside k x → UVacuum U x (kHost - 5 : ℕ)
  vacuum_high {x : ℋ (X 4)} : EuMacro k x → UVacuum U x ⊤

/-- For comparing, takes **differences**, not absolute fields. -/
structure UCouple (dz : ℋ (ℝ → Source.Frame cfg)) (dφ dψ : ℋ (X 4 → X 4)) (dG dU : ℋ TenF) :
    Prop where
  frame (t : ℋ ℝ) : Evap ⊤ dz t
  chart (x : ℋ (X 4)) : Evap ⊤ dφ x
  inv (x : ℋ (X 4)) : Evap ⊤ dψ x
  host (x : ℋ (X 4)) : Evap kHost dG x
  u (x : ℋ (X 4)) : Evap kHost dU x
  host_high {x : ℋ (X 4)} : EuMacro k x → Evap ⊤ dG x
  u_high {x : ℋ (X 4)} : EuMacro k x → Evap ⊤ dU x

/-- Uncut metric at the given knob, raw and nice, including smoothing accuracy and
stability under negligible knob changes. Valid for knobs on the unit ball (`uncutBook`). -/
structure UncutBook : Prop where
  raw : UView k (uframeOn k) (chartOn k) (chartInvOn k) (gHostOn k) (gUOn k)
  nice : UView k (uframeNiceOn k) (chartNiceOn k) (chartInvNiceOn k)
    (gHostNiceOn k) (gUNiceOn k)
  smooth_uframe : Ev (COn ⊤ (uframeNiceOn k) Set.univ)
  smooth_chart : Ev (COn ⊤ (chartNiceOn k) Set.univ)
  smooth_chartInv : Ev (COn ⊤ (chartInvNiceOn k) Set.univ)
  smooth_gHost : Ev (COn ⊤ (gHostNiceOn k) Set.univ)
  smooth_gU : Ev (COn ⊤ (gUNiceOn k) Set.univ)
  smooth : UCouple k
    (uframeNiceOn k - uframeOn k)
    (chartNiceOn k - chartOn k)
    (chartInvNiceOn k - chartInvOn k)
    (gHostNiceOn k - gHostOn k)
    (gUNiceOn k - gUOn k)
  stable {l : ℋ Knob} : Ev (‖l‖ ≤ 1) → K.Negl (k - l) →
    UCouple k
      (uframeOn k - uframeOn l)
      (chartOn k - chartOn l)
      (chartInvOn k - chartInvOn l)
      (gHostOn k - gHostOn l)
      (gUOn k - gUOn l)
  stable_nice {l : ℋ Knob} : Ev (‖l‖ ≤ 1) → K.Negl (k - l) →
    UCouple k
      (uframeNiceOn k - uframeNiceOn l)
      (chartNiceOn k - chartNiceOn l)
      (chartInvNiceOn k - chartInvNiceOn l)
      (gHostNiceOn k - gHostNiceOn l)
      (gUNiceOn k - gUNiceOn l)
  /-- Smoothing of the host is accurate to all orders even closer to the ray. -/
  host_visible {x : ℋ (X 4)} : EuInside k x → (¬ K.Negl ‖(drum 95).rel (chartInvOn k x)‖) →
    Evap ⊤ (gHostNiceOn k - gHostOn k) x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
