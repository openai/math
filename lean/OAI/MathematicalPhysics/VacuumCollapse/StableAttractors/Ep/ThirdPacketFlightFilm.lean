module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketFilm
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketLow
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutDrafts
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.FifthLineDamp

/-!
# Branch geometry on the optical axis and detector flights

Along these trajectories the Eulerian norms that witness the structural
damping of the c and x blocks can be pulled with subpower cost. The
physical block has neutral central transport after unit rate adjustment.
Along the axis we also give a periodic reference matrix and quantify
alignment of the low geometry.

`FlightFilm` class; `Ep.flightFilm : Usually Ep.FlightFilm`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false
open scoped Accelerate

@[expose] public section
noncomputable section

open Fifth Packet PS ER
open scoped Matrix.Norms.Elementwise

def axisEvent (t : ℝ) : X 4 := X.cons t Cyl.focus

def axisCov : X 3 := X.cons (-1) 0

/-- On the axis with unit standard frequency. -/
def axisPole (t : ℝ) : Z4 := (axisEvent t, axisCov)

variable [Epoch]

/-- On the axis with exact exponential frequency evolution. -/
def axisPoint (t : ℝ) : Z4 := (axisEvent t, X.cons (-Real.exp (-κ*t)) 0)

section
variable [Cur]

/-- Use regular part to get exact alignment on the axis. -/
def axisGlass : Glass :=
  viewGlass (gPartOn tuned) (frozen 0)

/-- Axis reference matrix in adjusted normalization (`turn − I`). -/
def axisMatrix : ℝ → Matrix BIndex BIndex ℝ := axisGlass.central axisPoint

def probePoint (j : Fifth.Probe) (t : ℝ) : Z4 :=
  (Ray.event t (probeRay j t), (probeRay j t).2)

end

/-- Neighborhood condition for applications on the axis (t variable).
Larger radius scale than a patch with scope p or q. -/
def AxisBox (t : ℋ ℝ) (x : ℋ (X 4)) : Prop :=
  K.Bd (-0.8*l) (x - axisEvent t)

/-- Pointing along the axis (ordinary limit; negative longitudinal). -/
def AxisDirected (ξ : ℋ (X 3)) : Prop :=
  Cv (‖ξ‖⁻¹ • ξ) axisCov

/-- Local input condition (the weights may vary from box to box). -/
def AxisLow (t : ℋ ℝ) (c : ℝ) (f : ℋ LF) : Prop :=
  ∀ x : ℋ (X 4), AxisBox t x → K.Sym z (-c) f (chart x)

/-- Absolute coordinates on an axis patch. -/
structure AxisPatch (t : ℋ ℝ) {r : ℝ} (P : Patch ⟨K, r⟩) : Prop where
  freq : q ≤ r
  slope : z ≤ P.d
  center : AxisBox t P.z.1
  dir : AxisDirected P.z.2

/-- Entries for the absolute glass near the axis with such LF. -/
structure AxisContent (t : ℋ ℝ) (f : ℋ LF) : Prop where
  field (x : ℋ (X 4)) : AxisBox t x → K.Sym z 0 (glass f).film x
  time : Ev (∀ x, (glass f).j x 0 = dtCov)
  valid (w : ℋ Z4) : AxisBox t w.1 → AxisDirected w.2 → Glass.Valid (glass f) w
  drift (x : ℋ (X 4)) : AxisBox t x →
    K.Mag 0 (((glass f).wave x).p.d 0)
  fits {r : ℝ} {P : Patch ⟨K, r⟩} : AxisPatch t P → P.Fits (glass f)

/-- Patch validity, central damping and alignment properties. -/
class FlightFilm : Prop extends FilmKit where
  -- Absolute aligned coordinates near axis: cap, validity etc.,
  -- using local LF regularity.
  axis_work {t : ℋ ℝ} {x : ℋ (X 4)} : AxisBox t x → Ev (chart x ∈ work 20)
  axis_diff {t : ℋ ℝ} {f : ℋ LF} {c : ℝ} (hf : AxisLow t c f) {x : ℋ (X 4)}
      (hx : AxisBox t x) :
    K.Sym z (-c) ((glass f).film - (glass 0).film) x
  axis_content {t : ℋ ℝ} {f : ℋ LF} {c : ℝ} (hf : AxisLow t c f) (hc : 0 < c) :
    AxisContent t f
  axis_plot {t : ℋ ℝ} {x : ℋ (X 4)} (hx : AxisBox t x) {f : ℋ (ℝ → LF)}
      (hp : K.Plot .arc (fun s => f s (chart x))) :
    K.Plot .arc (fun s => (glass (f s)).film x)
  axis_arc {t : ℋ ℝ} {r : ℝ} {P : Patch ⟨K, r⟩} (hp : AxisPatch t P)
      {f : ℋ (ℝ → LF)} {c : ℝ}
      (hf : ∀ s : ℋ ℝ, K.Bd 0 s → AxisLow t c (f s)) (hc : 0 < c)
      (hplot : ∀ x : ℋ (X 4), AxisBox t x → K.Plot .arc (fun s => f s (chart x))) :
    P.Arc (fun s => glass (f s))
  axis_clean {t : ℋ ℝ} {r : ℝ} {P : Patch ⟨K, r⟩} (hp : AxisPatch t P)
      {f : ℋ LF} {c m : ℝ} (hf : AxisLow t c f) (hc : 0 < c)
      (he : EulerClean 20 m f) :
    P.Clean m (glass f)

  -- Central leg: alignment up to errors, and periodic reference transport.

  /-- Low contact read matches the target to the indicated precision. -/
  axis_read {t : ℋ ℝ} {f : ℋ LF} (hf : AxisLow t (100*p) f) :
    K.Bd (-2*p) (Source.read cfg (fun u => -(glass f).ham (FVec.testAt (axisEvent t) u))
      - (Source.target cfg rates).1)
  axis_turn {t : ℋ ℝ} {f : ℋ LF} (hf : AxisLow t (100*p) f) :
    K.Bd (-2*p) ((glass f).turn (axisPole t) - 1 - axisMatrix t)
  axis_sym (t : ℋ ℝ) :
    K.Sym z 0 axisMatrix t
  axis_periodic :
    Ev (Function.Periodic axisMatrix Δ)
  axis_damped {s t : ℋ ℝ} (hw : K.Bd 0 (t-s)) :
    Damped axisGlass axisPoint s t

  -- Near axis in vertex-centered coordinates.
  print_axis {r : ℝ} {P : Patch ⟨K, r⟩} (hr : q ≤ r) (hd : z ≤ P.d)
      (hx : K.Bd (-0.8*l) (X.tail P.z.1)) (hdir : AxisDirected P.z.2)
      (a : ℋ Bool) :
    PrintPatch 20 a P
  print_valid (a : ℋ Bool) {w : ℋ Z4}
      (hx : K.Bd (-0.8*l) (X.tail w.1)) (hdir : AxisDirected w.2) :
    PrintValid a w

  -- Probe, also centered.

  /-- Probe damping on any inner segment. -/
  probe_damped (i : ℋ ℤ) (e : ℋ Fifth.Probe) {s t : ℋ ℝ}
      (hs : Ev (s ∈ interior (probeWindow e))) (ht : Ev (t ∈ interior (probeWindow e))) :
    Damped (printGlass false i 0) (probePoint e) s t
  probe_patch (e : ℋ Fifth.Probe) {t : ℋ ℝ} (ht : Ev (t ∈ probeWindow e))
      {P : Patch qScope} (hd : z ≤ P.d)
      (hx : K.Bd (-0.01*q) (P.z.1 - (probePoint e t).1))
      (hdir : Cv (‖P.z.2‖⁻¹ • P.z.2 - ‖(probePoint e t).2‖⁻¹ • (probePoint e t).2) 0) :
    PrintPatch 55 false P ∧
      ((¬ K.Lo 0 (max 0 (t - probeEnd))) → PrintPatch 20 false P)
  probe_valid (e : ℋ Fifth.Probe) {t : ℋ ℝ} (ht : Ev (t ∈ probeWindow e))
      {w : ℋ Z4} (hx : K.Bd (-0.01*q) (w.1 - (probePoint e t).1))
      (hdir : Cv (‖w.2‖⁻¹ • w.2 - ‖(probePoint e t).2‖⁻¹ • (probePoint e t).2) 0) :
    PrintValid false w

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
