module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Late
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Slot.AssemblyCoordinates
public import OAI.Analysis.AsymptoticField.UltrametricContinuousFunctions
public import OAI.Analysis.AsymptoticField.AnalyticDisc.RestrictedRegularity
public import OAI.Analysis.Harmonic.SolidHarmonic.VJet.NearlyInternalJet
public import OAI.Analysis.AsymptoticField.Step
import OAI.Analysis.AsymptoticField.AnalyticDisc.Family
import OAI.Analysis.AsymptoticField.DirectionalJets


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.Harmonic.SolidHarmonic OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer

open Analysis.AsymptoticField
open scoped FastNormed FastCol FastVJet

variable [Scale]

namespace Slot

/-!
## Port transfer formulas

Spatial maps for A17; see `Slot.AssemblyCoordinates` for fields. Arguments `s` are
**parent slot time**, `b` is the layer velocity at that time in slot
coordinates (so argument of `b` is a point in the lab frame).
-/

variable [p : Params]

/-- Radius for reading multipoles of layer velocity. -/
abbrev readRad := ns (p.S 1150)

/-- Regular jet delivered by the parent layer velocity,
including the frame boost. Jet in child units (normalized radius `Rc`,
i.e. radius 1 in terminal units). Read well inside the cavity. -/
def inhale (d : ℕ) (s : 𝓡) (b : AsymptoticVector3 → AsymptoticVector3) :=
  VJet.cin d (1 / 8) 1 (fun X => Nscl⁻¹ • (b (lab (term s) X) + boost))

/-- Singular jet of layer velocity itself, normalized at unit radius. -/
def exhale (d : ℕ) (b : AsymptoticVector3 → AsymptoticVector3) :=
  VJet.cout d readRad 1 b

variable {d : ℕ}

/-- Transfer regular port from parent to child (`A17:T`). -/
def down (s : 𝓡) := VJet.cdown (d := d) Nscl (Rc⁻¹ • center s)

/-- Transfer singular port from child to parent (re-centered; `A17:S`). -/
def up (s : 𝓡) := VJet.cup (d := d) Nscl (center s)

/-!
### Higher ports

Convention for further assemblies (Papers III and IV): regular
and singular ports **both** normalized at `Rc`, moved to a higher
degree than for the Paper II match.
-/

abbrev highPort := p.K 1070

/-- Singular jet of layer velocity, normalized at Rc. -/
def exhaleR (d : ℕ) (b : AsymptoticVector3 → AsymptoticVector3) :=
  VJet.cout d readRad Rc b

/-- Like `up`, singular ports normalized at `Rc`. -/
def upR (s : 𝓡) :=
  VJet.cup (d := d) Nscl (Rc⁻¹ • center s)

def singFieldR (s : 𝓡) (j : Col (VJet d)) (x : AsymptoticVector3) : AsymptoticVector3 :=
  Nscl • VJet.couter j ((Nscl / Rc) • (x - center s))

/-! ### Final warp -/

/-- Identity through .001, then slowing to a halt by .0015. -/
def freeze (x : 𝓡) : 𝓡 := intervalIntegral 0 x fun y => cstep (3 - 2000 * y)

/-- The final warp of time in singular histories: after reaching sufficient
depth, suppress still finer transfers. -/
def warp (s : 𝓡) :=
  phi^[Ex.depth] (freeze (psi^[Ex.depth] s))

/-- Warp mismatch allowed on the final tiny suffix. -/
abbrev warpError := scalePowerNorm (-(p.B 1089))

end Slot

namespace Match

open Slot

/-!
## Two-way port match: trial histories

All times here are slot times. Ports normalized as in Paper II A17
(radius `Rc` on regular, radius 1 on singular).
-/

open scoped BoundedContinuousFunction

/-- Ambient space for matching histories, sup norm. -/
abbrev History (Y : Type) [NormedAddCommGroup Y] := 𝓡 →ᵇ Y

namespace History

variable {Y : Type} [NormedAddCommGroup Y]
variable [NormedSpace 𝓡 Y]

theorem disc_iff [CompleteSpace Y] [IsUltrametricDist Y] (f : 𝓡 → History Y) :
    Disc f ↔ ∀ s, Disc (fun z => f z s) :=
  disc_iff_family (f := f) (BoundedContinuousFunction.evalCLM 𝓡)
    (fun _ _ => BoundedContinuousFunction.norm_le_of_nonempty)

theorem _root_.OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Asymptotic.Disc.history_eval
    [IsUltrametricDist Y]
    {f : 𝓡 → History Y} (hf : Disc f) (s) :
    Disc (fun z => f z s) :=
  hf.map (BoundedContinuousFunction.evalCLM 𝓡 s)

end History

/-- History of velocity jets (same coefficient type for regular or singular port). -/
abbrev Port (d : ℕ) := History (Col (VJet d))

variable {d : ℕ}

/-- Directions of unit cost for rate `r`. -/
abbrev steps (r : ℝ) : Set 𝓡 := {v | ‖v‖ ≤ r⁻¹}

/-- Constraints on a history: domain, support onset, rate, amplitude. -/
structure Allowed {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
    [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    (f : 𝓡 → Y) (dom : Set 𝓡) (start : 𝓡) (rate : 𝓡 → ℝ) (amp : ℝ) : Prop where
  reg : RegularOn f dom
  early : ∀ {s}, s ≤ start → f s = 0
  jet : ∀ {s}, s ∈ dom → JetBound (steps (rate s)) f s amp

namespace Allowed
variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
  {f : 𝓡 → Y} {dom : Set 𝓡} {start : 𝓡} {rate : 𝓡 → ℝ} {amp : ℝ}

theorem norm (h : Allowed f dom start rate amp) {s} (hs : s ∈ dom) :
    ‖f s‖ ≤ amp := (h.jet hs).norm

theorem zero (ha : 0 ≤ amp) :
    Allowed (fun _ => (0 : Y)) dom start rate amp :=
  ⟨.const _, fun _ => rfl, fun _ => (JetBound.const _).mono (by rwa [norm_zero])⟩

end Allowed

/-- Amplitude allowed for the late regular inputs. -/
abbrev retAmp := scalePowerNorm (-2.25)

/-- Amplitude allowed for the predicted slow emission. -/
abbrev emitAmp := scalePowerNorm (-0.79)

/-- Amplitude allowed for extra singular input in the suffix. -/
abbrev extraAmp := scalePowerNorm (-1.60)

/-- Slow rate of predicted emission in slot units. -/
abbrev emitRate := Real.exp (0.3 * Ex.T)

/-- Slow inputs to the source solve (before the suffix impulse). -/
abbrev Slow (d : ℕ) := Port d × Port d × Port d

namespace Slow

/-- Late regular incident on layer (`L`). -/
abbrev ret (x : Slow d) := x.1

/-- Slower continuation from left cut (`Lpre`). -/
abbrev pre (x : Slow d) := x.2.1

/-- Child's predicted singular port (`O`), read in child time:
at parent time `s` we use `x.emit (psi s)`. -/
abbrev emit (x : Slow d) := x.2.2

variable [Params]

structure OK (x : Slow d) : Prop where
  ret : Allowed x.ret Set.univ onset rhoS retAmp
  pre : Allowed x.pre Set.univ onset rhoPre retAmp
  emit : Allowed x.emit Set.univ 0 (fun _ => emitRate) emitAmp
  seam : ∀ {s}, Early (term s) → x.pre s = x.ret s

theorem ok_zero : OK (0 : Slow d) :=
  ⟨.zero (Real.exp_pos _).le, .zero (Real.exp_pos _).le, .zero (Real.exp_pos _).le,
   fun _ => rfl⟩

end Slow

/-- Rapid inputs for the last impulse solve. -/
abbrev Kick (d : ℕ) := Port d × Port d

namespace Kick

/-- Extra regular incident on suffix (`w`). -/
abbrev ret (x : Kick d) := x.1

/-- Extra singular input from child on suffix (`q`), indexed by
**parent** slot time already (not yet scaled or re-centered spatially). -/
abbrev emit (x : Kick d) := x.2

variable [Params]

structure OK (x : Kick d) : Prop where
  ret : Allowed x.ret collar kick rapid retAmp
  emit : Allowed x.emit collar kick rapid extraAmp
  outside : ∀ {s}, s ∉ collar → x.ret s = 0 ∧ x.emit s = 0

theorem ok_zero : OK (0 : Kick d) :=
  ⟨.zero (Real.exp_pos _).le, .zero (Real.exp_pos _).le, fun _ => ⟨rfl, rfl⟩⟩

end Kick

/-- Trial inputs at A17. -/
abbrev Trial (d : ℕ) := Slow d × Kick d

namespace Trial

abbrev slow (x : Trial d) := x.1
abbrev fast (x : Trial d) := x.2

variable [Params]

structure OK (x : Trial d) : Prop where
  slow : x.slow.OK
  fast : x.fast.OK

theorem ok_zero : OK (0 : Trial d) := ⟨Slow.ok_zero, Kick.ok_zero⟩

end Trial

/-! ## Matches -/

variable [p : Params]

/-- Estimated readout data used for the two-way match.
Think of the source as having prepared a chosen regular port;
now we measure emission and corrections.
-/
structure Readouts (d : ℕ) where
  /-- Singular readout before final impulse (`E`). -/
  emission : 𝓡 → Col (VJet d)
  /-- Change in regular readout from final impulse (`F`), indexed by
  **child slot time**. -/
  regular : 𝓡 → Col (VJet d)
  /-- Change in singular readout from final impulse (`G`). -/
  singular : 𝓡 → Col (VJet d)

/-- Estimate for singular readout before final impulse. Loose bounds on the
jets themselves: we recover by interpolation. -/
structure Emits (e : 𝓡 → Col (VJet d)) : Prop where
  reg : RegularOn e collar
  early : ∀ {s}, s ≤ 0 → e s = 0
  norm : ∀ {s}, s ∈ collar → ‖e s‖ ≤ scalePowerNorm (-0.82)
  change : ∀ {s}, s ∈ collar → onset ≤ s → ‖e s - e onset‖ ≤ scalePowerNorm (-1.7)
  before : ∃ b, ∀ s ≤ onset, JetBound (steps emitRate) e s b
  after : ∃ b, ∀ s ∈ collar, onset < s → JetBound (steps (rhoS s)) e s b

structure ChangeOK (f : 𝓡 → Col (VJet d)) (start : 𝓡) (bound : ℝ) : Prop where
  reg : RegularOn f collar
  early : ∀ {s}, s ≤ start → f s = 0
  norm : ∀ {s}, s ∈ collar → ‖f s‖ ≤ bound
  jet : ∃ b, ∀ s ∈ collar, start < s → JetBound (steps (rapid s)) f s b
  der : ∀ s ∈ collar, ‖deriv f s‖ ≤ scalePowerNorm 8

structure Readouts.OK (r : Readouts d) : Prop where
  emission : Emits r.emission
  regular : ChangeOK r.regular onset (scalePowerNorm (-2.3))
  singular : ChangeOK r.singular kick (scalePowerNorm (-1.7))

/-- Singular readout after final impulse. -/
def Readouts.outgoing (r : Readouts d) (s) := r.emission s + r.singular s

/-- Actual singular port (used through matching collar, also read just
beyond it as a child input). -/
def Trial.sing (x : Trial d) (s) := x.slow.emit s + x.fast.emit (phi s)

omit p in
theorem Trial.sing_psi (x : Trial d) (s) :
    x.sing (psi s) = x.slow.emit (psi s) + x.fast.emit s := by
  rw [sing, phi_psi]

/-- Singular port before warp. Argument `e` is the layer's actual readout. -/
def preWarp (e j : 𝓡 → Col (VJet d)) (s : 𝓡) := e s + up s (j (psi s))

/-- The singular equation, exact with a warp replacing the final truncation.
Equality on open collars (or through closed endpoints with regularity)
applies also in any number of derivatives. -/
structure Warped (e j : 𝓡 → Col (VJet d)) : Prop where
  reg : RegularOn j (phi ⁻¹' collar)
  reg_pre : RegularOn (preWarp e j) collar
  exact_warp : ∀ s, phi s ∈ collar → j s = preWarp e j (warp s)
  through : ∀ s, s ≤ phi^[Ex.depth] 0 → j s = preWarp e j s
  error : ∀ s, s ≤ last → ‖j s - preWarp e j s‖ ≤ warpError
  der : ∀ s, phi s ∈ collar → ‖deriv j s‖ ≤ scalePowerNorm 12
  der_pre : ∀ s ∈ collar, ‖deriv (preWarp e j) s‖ ≤ scalePowerNorm 12
  jet_pre : ∀ s ∈ collar, JetBound (steps (max (scalePowerNorm 4) (rapid s))) (preWarp e j) s emitAmp

/-- Regular correction match, singular match, derivative bounds
(independent of warp depth). -/
structure Trial.Matches (x : Trial d) (r : Readouts d) : Prop where
  ok : x.OK
  reg : ∀ s ∈ collar, x.slow.ret s + x.fast.ret s =
    r.regular s + down (phi s) (x.fast.ret (phi s))
  warped : Warped r.outgoing x.sing
  der_ret : ∀ s ∈ collar, ‖deriv (x.fast.ret : 𝓡 → _) s‖ ≤ scalePowerNorm 12
  der_emit : ∀ s ∈ collar, ‖deriv (x.fast.emit : 𝓡 → _) s‖ ≤ scalePowerNorm 15

section Parameters
variable {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]

/-- The estimated readout calculation, including disc preservation. -/
structure Oracle (U : Set X) (r : X × Trial d → Readouts d) : Prop where
  ok : ∀ x ∈ U, ∀ y : Trial d, y.OK → (r (x, y)).OK
  rig_emission : ∀ s ∈ collar, RigOn (fun x => (r x).emission s) (U ×ˢ {y | y.OK})
  rig_regular : ∀ s ∈ collar, RigOn (fun x => (r x).regular s) (U ×ˢ {y | y.OK})
  rig_singular : ∀ s ∈ collar, RigOn (fun x => (r x).singular s) (U ×ˢ {y | y.OK})

/-- Disc-preserving simultaneous match for all parameters in `U`. -/
structure Solution (U : Set X) (r : X × Trial d → Readouts d) (f : X → Trial d) : Prop where
  spec : ∀ x ∈ U, (f x).Matches (r (x, f x))
  rig : RigOn f U

end Parameters

end Match
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
