module

public import OAI.Analysis.Harmonic.SolidHarmonic.VJet.NearlyInternalJet
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.CtrlDefs
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.LocalCoordinatesAndGeometricData
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Pose
public import OAI.Analysis.AsymptoticField.Signature.Sig.Schedule
public import OAI.Analysis.AsymptoticField.StepCount

/-!
# Program for a step in tip packing

The imposed step on its own, before coupling to any induced dynamics.

* `PrescribedStep` is an imposed motion, accompanied by its command.
* `Suits`: posedness and symmetry guarantees, cf. Paper II `A5:time`.
  Including a universal tester clause: turning the program doesn't
  change endpoint response (imposed motion removed).
* `TrimProgram`: adjustment at stage junction, cf. `A5:trim`.
  We add idle constraints (to preserve low spatial rate at zero setting),
  and the specification as a whole gives a plotted endpoint control
  with quantitative higher order error.

Execution theorems for ordinary stretches and trim steps are in Conclusion.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Signature
open OAI.Analysis.Harmonic.SolidHarmonic
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Tip

open Analysis.AsymptoticField Set Function
open scoped FastCol

variable [Scale]

/-- A step's imposed motion and its command in normalized time 0 → 1. -/
structure PrescribedStep where
  p : 𝓡 → AsymptoticVector3 → AsymptoticVector3
  cmd : 𝓡 → Col (VJet 2)

namespace PrescribedStep

section

variable [params : Params] (f : PrescribedStep)

/-- Workspace and regularity caps. Pose and
signature conditions are not included; see the complete specification later. -/
structure Cab : Prop where
  reg : Regular (uncurry f.p)
  regular_cmd : Regular f.cmd
  joint z :
    JetBound {v | ‖v‖ ≤ te (-1)} (fun x : 𝓡 × AsymptoticVector3 => f.p x.1 x.2 - x.2) z (te 1)
  rate_cmd t : JetBound {v | ‖v‖ ≤ te (-1)} f.cmd t (te 1)
  start {t} : t ≤ 0 → f.p t = id
  stop {t} : 1 ≤ t → f.p t = f.p 1
  quiet {t} : t ∉ Ioo (0 : 𝓡) 1 → f.cmd t = 0
  wave t x : ‖f.p t x‖ ≤ cabin →
    HasDerivAt (fun s => f.p s x) (VJet.ceval (f.cmd t) (f.p t x)) t

/-- Uniform near-internality of a family of steps. -/
structure NITracks {J : Type} {J₀ : ℕ → Type} [Model J J₀] (S : Set J) (F : J → PrescribedStep) :
    Prop where
  ni_p : NearlyInternalOn (fun x : J × 𝓡 × AsymptoticVector3 => (F x.1).p x.2.1 x.2.2) (S ×ˢ univ)
  ni_cmd : NearlyInternalOn (fun x : J × 𝓡 => (F x.1).cmd x.2) (S ×ˢ univ)

end

namespace NITracks
variable {J K : Type} {J₀ K₀ : ℕ → Type} [Model J J₀] [Model K K₀]
  {S : Set J} {D : Set K} {F : J → PrescribedStep}

theorem app (h : NITracks S F) {u : K → J} {t : K → 𝓡} {x : K → AsymptoticVector3}
    (nu : NearlyInternalOn u D) (nt : NearlyInternalOn t D)
      (nx : NearlyInternalOn x D) (mu : MapsTo u D S) :
    NearlyInternalOn (fun z => (F (u z)).p (t z) (x z)) D :=
  h.ni_p.comp (nu.prod (nt.prod nx)) (fun _ hz => ⟨mu hz, trivial⟩)

theorem cmd (h : NITracks S F) {u : K → J} {t : K → 𝓡}
    (nu : NearlyInternalOn u D) (nt : NearlyInternalOn t D) (mu : MapsTo u D S) :
    NearlyInternalOn (fun z => (F (u z)).cmd (t z)) D :=
  h.ni_cmd.comp (nu.prod nt) (fun _ hz => ⟨mu hz, trivial⟩)

theorem comp (h : NITracks S F) {u : K → J} (nu : NearlyInternalOn u D) (mu : MapsTo u D S) :
    NITracks D (fun z => F (u z)) where
  ni_p := h.ni_p.compLeft nu mu
  ni_cmd := h.ni_cmd.compLeft nu mu

end NITracks

/-- A plotted variation of program. -/
structure Variation (f : 𝓡 → PrescribedStep) : Prop where
  plot t : PosePlot (fun z => (f z).p t)
  disc t x : Disc (fun z => (f z).p t x)
  cmd t : Disc (fun z => (f z).cmd t)

theorem Variation.const (f : PrescribedStep) : Variation (fun _ => f) :=
  ⟨fun _ => .const _, fun _ _ => .const _, fun _ => .const _⟩

/-!
## Stable symmetry guarantee for a Trek

Symmetry is phrased universally, by testing with any admissible removed
dynamics.
-/

section
variable [Params]

/-- A tester is a system of removed dynamics whose evolution depends
on the instantaneous imposed pose, preserves nearly internal
families and admissible plot families, and gains a small power in
a state box. See the signature solver. Multiply RHS by the whole-step time
before using here. -/
structure Tester {X Y : Type} {X₀ Y₀ : ℕ → Type} [Model X X₀] [Model Y Y₀]
    [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    (r : ℝ) (S : Set X) (B : (X → Y) → Prop) (δ : 𝓡)
    (F : (AsymptoticVector3 → AsymptoticVector3) → Sig.Op X Y) : Prop where
  box : Sig.LocalBox S B
  gain : Sig.Gain δ
  bound : ‖δ‖ ≤ te (-0.001)
  small : ∀ ⦃p⦄, Pose r p → ∀ ⦃u⦄, B u → B (δ⁻¹ • F p u)
  ni : ∀ ⦃Z : Type⦄ ⦃Z₀ : ℕ → Type⦄ [Model Z Z₀] ⦃D : Set Z⦄
    ⦃p : Z → AsymptoticVector3 → AsymptoticVector3⦄ ⦃u : Z → X → Y⦄,
    (∀ z ∈ D, Pose r (p z)) → NearlyInternalOn (uncurry p) (D ×ˢ univ) →
    (∀ z ∈ D, B (u z)) → NearlyInternalOn (uncurry u) (D ×ˢ S) →
    NearlyInternalOn (fun x => F (p x.1) (u x.1) x.2) (D ×ˢ S)
  plot : ∀ ⦃p u⦄, (∀ z, ‖z‖ < 1 → Pose r (p z)) → PosePlot p →
    (∀ z, ‖z‖ < 1 → B (u z)) → Sig.Plot S u →
    Sig.Plot S (fun z => F (p z) (u z))

section
variable {r : ℝ} {X Y : Type} {X₀ Y₀ : ℕ → Type} [Model X X₀] [Model Y Y₀]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
  {S : Set X} {A : (X → Y) → Prop} {δ : 𝓡} {F : Map3 → Sig.Op X Y}

theorem Tester.evo {p : 𝓡 → Map3} {I : Set 𝓡} (h : Tester r S A δ F)
    (hp : ∀ t, Pose r (p t)) (np : NearlyInternal (uncurry p)) (hi : Sig.TimeSet I) :
    Sig.Evo S A I δ (fun t => F (p t)) where
  box := h.box
  gain := h.gain
  time := hi
  small t _ := h.small (hp t)
  ni := by
    intro Z Z₀ _ D t u _ nt mu nu
    exact h.ni (p := fun z => p (t z)) (fun _ _ => hp _)
      (np.after (nt.liftLeft.prod NearlyInternalOn.id.snd)) mu nu
  plot t _ _ m := h.plot (fun _ _ => hp t) (PosePlot.const _) m

end

/-- All solutions along these two paths with common initial value agree at time b,
for every tester. Only depends on paths on the unit interval. -/
def SameAt (r : ℝ) (b : 𝓡) (p q : 𝓡 → Map3) : Prop :=
  ∀ ⦃X Y : Type⦄ ⦃X₀ Y₀ : ℕ → Type⦄ [Model X X₀] [Model Y Y₀]
    [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]
    ⦃S : Set X⦄ ⦃A : (X → Y) → Prop⦄ ⦃δ : 𝓡⦄ ⦃F : Map3 → Sig.Op X Y⦄,
    Tester r S A δ F → ∀ ⦃a u v⦄,
    Sig.Solution S A (Icc 0 1) (fun t => F (p t)) a u →
    Sig.Solution S A (Icc 0 1) (fun t => F (q t)) a v →
    EqOn (u b) (v b) S

/-- The program is suitable for one packed stretch or trim step. -/
structure Suits (r : ℝ) (f : PrescribedStep) : Prop extends Cab f where
  support x : 1 < ‖x‖ → f.p 1 x = x
  equiv (g : O2) x : f.p 1 (g.act x) = g.act (f.p 1 x)
  pose : ∀ t, Pose r (f.p t)
  symm : ∀ g : O2, SameAt r 1 f.p (fun t => conjugate g (f.p t))

end

/-!
## Idle decomposition

For a trim step with amplitudes zero, we need symmetry at the boundaries
of many subpieces. Unlike the full endpoints, these can have azimuthal
displacement.
-/

/-- Local alias, for trim-specific extensions via field notation. -/
abbrev Count := StepCount

/-- A positive NI timeline on [0,1] indexed by Col integers, with
durations at most 1/n (in norm). -/
structure Grid where
  n : Count
  t : 𝓡 → 𝓡
  start : t 0 = 0
  stop : t n = 1
  step i : i ∈ n.idx → t i < t (i + 1)
  ni : NearlyInternalOn t n.times
  range {i} : i ∈ n.times → t i ∈ Icc (0 : 𝓡) 1
  cost i : i ∈ n.idx → ‖t (i + 1) - t i‖ ≤ ‖(n : 𝓡)⁻¹‖

structure AxialTwist (p : AsymptoticVector3 → AsymptoticVector3) : Prop where
  rotates x : ∃ θ, p x = O2.rotate θ x
  commutes φ x : p (O2.rotate φ x) = O2.rotate φ (p x)

variable [Params]

structure IdleOn (r : ℝ) (f : PrescribedStep) (g : Grid) : Prop where
  twist : ∀ i ∈ g.n.times, AxialTwist (f.p (g.t i))
  slow : ∀ i ∈ g.n.idx, ∀ t ∈ Icc (g.t i) (g.t (i + 1)),
    Pose 1 (f.p t ∘ invFun (f.p (g.t i)))
  symm : ∀ i ∈ g.n.times, ∀ φ : 𝓡,
    SameAt r (g.t i) f.p (fun t => conjugate (O2.proper φ) (f.p t))

def Idle (r : ℝ) (f : PrescribedStep) : Prop := ∃ g, IdleOn r f g

/-!
## Low-rate transport lemma: conclusion

On a trim step which is still idle, despite potentially high spatial
rate twists, we have to propagate low spatial rate of the boundary
graphs. Here is the geometric statement behind that: for the
purpose of plane transport, one can replace the frame motion across the
step by a low spatial rate map.

Specifically, any point in the chart of the initial frame, when mapped
by id+G and viewed in the final frame, has the same
height.
-/

def LowExit (y₀ y₁ : AsymptoticVector3 → AsymptoticVector3) : Prop :=
  ∃ G : AsymptoticVector3 → AsymptoticVector3, Regular G ∧
    (∀ x, JetBound {v | ‖v‖ ≤ ‖farScale‖} G x (de (-1.77))) ∧
    ∀ x : AsymptoticVector3, ∃ x' : AsymptoticVector3, x' 2 = x 2 ∧
      x' + y₁ x' = x + y₀ x + G (x + y₀ x)

/-!
## Programming a trim step

The program takes normalized discrepancy functions on two planes
and an amplitude. Plane labels: true = +.97, false = −.97. Horizontal
length unit `C`. Plane disk `x ⬝ᵥ x ≤ 1` in these units.
-/

abbrev trimRate (R : ℝ) := R ^ (1024 : ℕ)

def Active (R : ℝ) (a : 𝓡) (w : Height) : Prop :=
  ‖a‖ ≤ de (-0.86) ∧ ∀ b, Actuator R (w b)

/-- Effect of a trim, including workspace-program bounds relative to idle. -/
structure TrimSpec (C : 𝓡) (R : ℝ) (idle : PrescribedStep) (a : 𝓡) (w : Height) (f : PrescribedStep) :
    Prop extends Suits (trimRate R) f where
  endpoint x : ‖f.p 1 x - x‖ ≤ ‖a‖ ^ 2 * pe 1
  vertical (b : Bool) (x : AsymptoticVector2) : x ⬝ᵥ x ≤ 1 →
    let y := atGuide C b x
    ‖f.p 1 y 2 - y 2 - a ^ 2 * w b x‖ ≤ ‖a‖ ^ 3 * pe 1
  path_eq : a = 0 → f = idle
  motion (t x) : ‖f.p t x - idle.p t x‖ ≤ de (-0.75)
  wave_small t : ‖f.cmd t - idle.cmd t‖ ≤ de (-0.75)

structure TrimProgram (C : 𝓡) (R : ℝ) (F : 𝓡 → Height → PrescribedStep) : Prop where
  idle : Idle (trimRate R) (F 0 0)
  play {a w} : Active R a w → TrimSpec C R (F 0 0) a w (F a w)
  even {a w} : Active R a w → (F (-a) w).p 1 = (F a w).p 1
  parity {a w} : Active R a w → SameAt (trimRate R) 1 (F (-a) w).p (F a w).p
  variation {a : 𝓡 → 𝓡} {w : 𝓡 → Height} :
    (∀ z, ‖z‖ < 1 → Active R (a z) (w z)) → Disc a → (∀ b x, Disc (fun z => w z b x)) →
    Variation (fun z => F (a z) (w z))

end PrescribedStep

end HarmonicTransfer.Tip

end

end OAI.MathematicalPhysics.NavierStokes
