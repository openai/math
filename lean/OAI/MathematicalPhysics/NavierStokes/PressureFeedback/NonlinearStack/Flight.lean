module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.SingleAngleApertures
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Waves

/-!
# Flight through the single-angle apertures

Geometry data for computing the wave response (Paper III RF.e2).

This describes all slots, including the final slot restricted to
the zero probe mode. Thus, gates can include the probe shifts there.
The nominal velocity in the final slot means the frozen velocity
without seed.

* `Path` works through the aperture geometry, potentially in
  a relative frame; see also `Tread`.
* `Ready` describes such a flight in the absolute workspace
  for computing the forward solution.
* `Flat`, `Single`: hypotheses at an ordinary pivot (see `Single`).
* `early`, `late`: response waves.
* See `Ascent` (qualitative) and `Fare` (costs and assembly)
  for the wave response theorems.
-/

open OAI.Analysis.AsymptoticField.GaugeSpace OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.NonlinearStack

open Analysis.AsymptoticField SymbolAlgebra DifferentialLayer Matrix
open scoped FastCol Matrix.Norms.Elementwise

set_option autoImplicit false

variable [Scale] {I : Type} [Fintype I] [DecidableEq I]
variable {J : ℕ} {w : World I}

/-- Flight data for wave response. -/
structure Flight (w : World I) (J : ℕ) where
  F : Node J → DifferentialLayer.Defo w.Sym
  cup : Slot J → SingleAngleGeometry w
  m : Slot J → DifferentialLayer.Vec w.Sym

theorem Score.Cost.raise {s : Score w J} {i a gap b}
    (hc : s.Cost i a gap) (l : a ≤ b) : s.Cost i b gap :=
  { hc with
    nn := hc.nn.trans l
    fast := fun k j e => (hc.fast k j e).trans (Real.exp_le_exp.mpr l) }

namespace Flight

variable (b : Flight w J) (s : Score w J)

def X (i) := (b.cup i).X (b.m i)
def frame : DifferentialLayer.Frame w.Sym J := ⟨b.F, b.X, b.m⟩
abbrev v (i) := (b.cup i).v (b.m i)

/-- Instantaneous Darboux apertures, no jumps between slots.
Here `zero` refers to the tangential representative of beta, which
must represent beta on active apertures. -/
structure Path : Prop where
  launch (i) : SingleAngleGeometry.Launch s i (b.m i)
  cup (i) : (b.cup i).Good s i
  zero (i) : (b.cup i).small = 0
  suits (i) : (b.cup i).Suits s i (b.F i.castSucc)
  link (i : Slot J) :
    b.F i.succ = b.F i.castSucc + (b.cup i).offset (b.m i)

/-- Stroke of the reference cup. For an actual path use also
`SingleAngleGeometry.move`: these match when the cup uses the actual parent. -/
def stroke (i : Slot J) (x : Venue I) : Stroke :=
  (b.cup i).stroke (b.m i) x

abbrev entry [p : Params] : ℝ := p.B 812.8
abbrev centerFee [p : Params] : ℝ := p.B 812.82

variable [p : Params]

structure Ticket : Prop where
  k (i) : (Gauge.norm _).vec.B (b.cup i).k entry
  P (i) : (Gauge.norm _).mat3.B (b.cup i).P entry
  m (i) : (Gauge.norm _).vec.B (b.m i) entry

/-- Root requirements (for the absolute frame). -/
structure Root (F : DifferentialLayer.Defo w.Sym) : Prop where
  pref : DifferentialLayer.DPred (s.stack.pref 0) F
  det : F.1.det = 1
  bound : (Gauge.norm _).defo.B F entry

/-- Score requirements. The final gates here close off probe
oscillations; no such restrictions on nonzero probe-mode calculations. -/
structure Solo (probe : I) : Prop where
  ok : s.OK
  last : s.slot probe = Fin.last J
  quiet (x : Venue I) : x.1 ∈ w.W → ∀ a, x ∈ s.gate (Fin.last J) (Pi.single probe a)
  da (k) : ‖w.da k‖ ≤ Real.exp entry
  wave (k) : (Gauge.norm _).vec.B (s.wave k) entry
  cost (i) : s.Cost i entry (p.B 824)
  dual (i) : s.Dual i entry
  short : J ≤ 40

/-- Geometry assumptions for forward calculation. The cups here
reference the actual parent deformation everywhere. -/
structure Ready (probe : I) : Prop where
  path : b.Path s
  actual (i) : (b.cup i).F = b.F i.castSucc
  ticket : b.Ticket
  root : Root s (b.F 0)
  solo : Solo s probe

/-- The basic properties of the frozen frame in a flight. -/
structure CenterFacts (probe : I) : Prop where
  child (i : Slot J) : (s.cell i).fChild (b.F i.castSucc) (b.v i) = b.F i.succ
  zero (i : Slot J) : (s.cell i).fRes (b.F i.castSucc) 0 (b.m i) (b.X i) = 0
  F (j) : DifferentialLayer.DPred (s.stack.pref j) (b.F j)
  X (i : Slot J) : DifferentialLayer.SPred (s.stack.pref i.succ) (b.X i)
  F_quiet (j) : DifferentialLayer.DPred (A.Indep probe) (b.F j)
  X_quiet (i) : DifferentialLayer.SPred (A.Indep probe) (b.X i)
  det (j) : (b.F j).1.det = 1
  F_le (j) : (Gauge.norm _).defo.B (b.F j) centerFee
  X_le (i) : (Gauge.norm _).state.B (b.X i) centerFee

end Flight

/-!
## Ordinary pivot estimate at a single angle

For stability against the actual stack we need this estimate
throughout the angle lanes even where the aperture is closed.
Thus we ask for the flat tangential beta there as well.
-/

namespace Flight

/-- Flat tangential beta through all angles, at a fixed label. -/
def Flat (b : Flight w J) (s : Score w J) (i : Slot J) (k : I) (x : AsymptoticVector3) : Prop :=
  ∀ t ∈ w.U, ∀ θ, ∀ v r : AsymptoticVector3,
    w.pathV (x, θ) (s.wave k) t ⬝ᵥ v = 0 →
    w.pathV (x, θ) (s.wave k) t ⬝ᵥ r = 0 →
    v ⬝ᵥ (w.pathM (x, θ) (DifferentialLayer.beta (b.F i.castSucc)) t *ᵥ r) = 0

/-- There's only one angle (one carrier), or one and the probe
(requesting the ordinary estimate on probe-independent fields). -/
structure Single (s : Score w J) (probe : I) (i : Slot J) (k : I)
    (accept : DifferentialLayer.State w.Sym → Prop) : Prop where
  ne : k ≠ probe
  slot : s.slot k = i
  one (j) : s.slot j = i → j = k ∨ j = probe
  quiet : s.slot probe = i → ∀ Z, accept Z → DifferentialLayer.SPred (A.Indep probe) Z

end Flight

/-!
## Flight response

Wave response in the single-angle parts of the hierarchy.

* The early solution goes all the way forward. Velocity formula,
  preservation of linearized beta and of trace, intrinsic stroke rule.
* The late solution propagates final data back to the root.
* Budget and assembly (using a crossing in the final cell).
-/

namespace Flight

open FirstVariation

variable (b : Flight w J) (s : Score w J)

/-! ### Forward path -/

/-- Allowed variations at a node. -/
structure Varies (i) (dF : DifferentialLayer.Defo w.Sym) : Prop where
  pref : DifferentialLayer.DPred (s.stack.pref i) dF
  beta : Cell.linBeta (b.F i) dF = 0
  trace : (dF.1 * (b.F i).1.adjugate).trace = 0

def variation (i : Slot J) (dF : DifferentialLayer.Defo w.Sym) : DifferentialLayer.State w.Sym :=
  (b.cup i).undo (b.m i) (-((s.cell i).lin (b.F i.castSucc) (b.v i) dF 0 0 0))

/-- Outward variation from `dF` at the root. -/
def early (dF : DifferentialLayer.Defo w.Sym) : Early w.box J :=
  let d : Node J → DifferentialLayer.Defo w.Sym := Fin.induction dF fun i h =>
    (s.cell i).linChild (b.F i.castSucc) (b.v i) h (b.variation s i h).1
  ⟨d, fun i => b.variation s i (d i.castSucc)⟩

/-- Relative deformation variation, to test a stress. -/
def test (e : Early w.box J) (j : Node J) (x : Venue I) : 𝓡 → AsymptoticMatrix3 :=
  w.pathM x ((e.F j).1 * (b.F j).1.adjugate)

abbrev driveFee [p : Params] : ℝ := p.B 812.85
abbrev earlyFee [p : Params] : ℝ := p.B 812.87

structure EarlyFacts (probe : I) (e : Early w.box J) : Prop where
  varies (j) : b.Varies s j (e.F j)
  X (i : Slot J) : DifferentialLayer.SPred (s.stack.pref i.succ) (e.X i)
  F_quiet (j) : DifferentialLayer.DPred (A.Indep probe) (e.F j)
  X_quiet (i) : DifferentialLayer.SPred (A.Indep probe) (e.X i)
  carry (i : Slot J) {x} : x.1 ∈ w.W → Set.EqOn (b.test e i.succ x)
    ((b.stroke i x).carry w.start (b.test e i.castSucc x)) w.U

/-! ### Return -/

def send (i : Slot J) (T : DifferentialLayer.Mat3 w.Sym) :=
  ((b.cup i).via (b.m i) T).map (s.cell i).avg

def respond (i : Slot J) (T : DifferentialLayer.Mat3 w.Sym) :=
  (((b.cup i).seat (b.m i) (b.F i.castSucc)).shift (s.cell i) T).2

/-- Return wave. Here `lX` is at the final slot;
`lS` is the stress returned from there (already through the final slot). -/
def late (lX : DifferentialLayer.State w.Sym) (lS : DifferentialLayer.Mat3 w.Sym) : Late w.box J :=
  let T : Slot J → DifferentialLayer.Mat3 w.Sym :=
    Fin.reverseInduction lS fun i => b.send s i.castSucc
  ⟨Fin.lastCases lX (fun i => b.respond s i.castSucc (T i.succ)), T⟩

abbrev lateFee [p : Params] : ℝ := p.B 812.99

structure LateFacts (probe : I) (l : Late w.box J) : Prop where
  X (i : Fin J) : DifferentialLayer.SPred (s.stack.pref i.castSucc.succ) (l.X i.castSucc)
  S (i : Slot J) : DifferentialLayer.MPred (s.stack.pref i.castSucc) (l.S i)
  X_quiet (i : Fin J) : DifferentialLayer.SPred (A.Indep probe) (l.X i.castSucc)

variable [Params]

/-- Cost requirements at the final slot. -/
structure LastFee (probe : I) (lX : DifferentialLayer.State w.Sym) (lS : DifferentialLayer.Mat3 w.Sym)
    (rise : Rise) (σ : ℝ) : Prop where
  quiet : DifferentialLayer.SPred (A.Indep probe) lX
  X_le : (A.amp (after rise)).state.B lX (σ + lateFee)
  S_le : (A.amp (after rise)).mat3.B lS (σ + lateFee)

end Flight
end PressureFeedback.NonlinearStack

end

end OAI.MathematicalPhysics.NavierStokes
