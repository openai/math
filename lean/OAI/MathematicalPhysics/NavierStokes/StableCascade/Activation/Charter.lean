module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Activation.Passport
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Palisade
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.DelayedFeedbackStatement

/-!
# Charter of the activated chamber

On raw inputs near a scale representative of a pass, the chamber
runs with charges, through two orders. Even with extra inputs
for deployment:

* two slips `e,j`, even with large amplification;
  the variation may have an independent such error;
* two small extra winds `m,n` (mists; very small curl needed
  on the core, besides a global price); a second slot
  is included for comparing runs (Paper V).

Paper IV, §GI (coarse calls), §RC.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.Activation

open Analysis.AsymptoticField PhysicalCascade Main Set Chamber Cage
open scoped FastVector

variable [Scale] [Params] [Screens]

namespace R

abbrev space (i) := (high 927 i)⁻¹
abbrev cap := high 929
abbrev blast (i : ℕ) := Real.exp (cash 291.7 i)
abbrev whisper (i : ℕ) := (Real.exp (big 700 i ^ (1e-7 : ℝ)))⁻¹

/-- Supplementary slots to adjust separately. -/
structure Extra where
  e : R3 → R3
  j : R3 → R3
  m : Movie
  n : Movie

structure Extra.OK [Almanac] (s : Extra) (i : ℕ) : Prop where
  e : Slip i s.e
  j : Slip i s.j
  m : Mist i s.m
  n : Mist i s.n

abbrev Super (i) := Inp i × ℝ × ℝ × ℝ × ℝ

def Extra.error (s : Extra) {i} (z : Super i) :=
  blast i • (z.2.1 • s.e + z.2.2.1 • s.j)

def Extra.wind (s : Extra) {i} (z : Super i) :=
  z.2.2.2.1 • s.m + z.2.2.2.2 • s.n

variable [Downbeat] [Cloud] {i : ℕ}

/-- Additional wind load. -/
def plus (l : Load) (m : Movie) := l + Load.mk 0 0 m

/-- Quadratic coefficient from the speed-viscosity pair. -/
def ddload (d : AmbientField.Raw.WEnv i) : Load :=
  .mk (fun t => vpow (-2) i * (rate d t * d.2.1)) 0 0

/-- Canonical full-life movie. -/
def run (x : Inp i) (e : R3 → R3) (m : Movie) :=
  (plus (load x.2) m).run (AmbientField.P i) 0.18 (curl x.1 + e)

@[simp] lemma initial (x : Inp i) (e : R3 → R3) (m : Movie) :
    run x e m 0.18 = curl x.1 + e := chamberSpeed_initial

/-- Canonical proxy. -/
def tape (i : ℕ) (w : Movie) : Fax i :=
  CavityDisplay.shelf (AmbientField.P i) (r i) _ ((window i).indicator w)

/-- Variation size bill. -/
structure Paid (i : ℕ) (u : Movie) : Prop where
  div : ∀ t ∈ life i, coordDivergence (u t) = 0
  cost : ∀ t ∈ life i, bcNorm 20 (u t) ≤ cap i

/-- Continuity rate from a late slice with no further variation. -/
def Returns (i : ℕ) (d : Load) (u : Movie) : Prop :=
  ∀ s ∈ rest i,
    (∀ t ∈ Icc s (lastTime i), d.H t = 0 ∧ d.ν t = 0 ∧ d.σ t = 0) →
    ∀ τ : ℝ, whisper i ≤ τ → (∀ x, ‖u s x‖ ≤ τ) →
    ∀ t ∈ Icc s (lastTime i), ∀ x, ‖u t x‖ ≤ cap i * τ ^ (1e-20 : ℝ)

variable [Tests.Cuts] [Almanac] [Castle]

/-- Rates even with extra inputs. Through-tail charge here on
the primal movie only, but with extra room. -/
structure Sustained (i : ℕ) (l : Load) (w : Movie) : Prop where
  sol : Chamber.Sol (AmbientField.P i) l w (life i)
  fee : Fee i w l
  div : ∀ t ∈ life i, coordDivergence (w t) = 0
  tail : ∀ t ∈ life i, Tail i t 0.34 0.0134 (w t)
  bill : ∀ t ∈ life i, bcNorm m (l.H t) ≤ cap i
  flying : Flying i w

/-- A few extra derivatives available on the dry run (without mist). -/
def Dawn (i : ℕ) (l : Load) : Prop :=
  ∀ t ∈ life i, bcNorm (m + 10) (l.H t) ≤ cap i

structure Granted (x d : Inp i) (e j : R3 → R3) (m n : Movie) : Prop where
  runs : Sustained i (plus (load x.2) m) (run x e m)
  dry : Dawn i (load x.2)
  chords : ∃ u v,
    Chamber.Quadratic (AmbientField.P i) (plus (load x.2) m) (run x e m)
      (plus (dload x.2 d.2) n) u (ddload d.2) v (life i) ∧
    u 0.18 = curl d.1 + j ∧ v 0.18 = 0 ∧ Paid i u ∧ Paid i v ∧
    Returns i (plus (dload x.2 d.2) n) u

/-- Freedom of a raw ball, also for perturbations of wake/viscosity
etc.; tangent at any point therein. In particular permits chord
testing with slightly smaller radii. -/
structure Clearance (x : Inp i) : Prop where
  rich {s : Extra} {y d : Super i} :
    s.OK i → ‖y - (x, 0)‖ ≤ space i → ‖d‖ ≤ space i →
    Granted y.1 d.1 (s.error y) (s.error d) (s.wind y) (s.wind d)

end R

variable [Downbeat] [Cloud] [Tests.Cuts] [Almanac] [Castle]

open R

class Charter [Width] [Script] [Nominal] [ReturnCalibration.Coupon]
    [ReturnCalibration.Coins] : Prop where
  book {g z a} {x : ∀ i, Inp i} :
    Pass g z a → Represents x a → (Ev i, Clearance (x i))

/-!
Like `Chronicle` but no dot; keep full primal rates and allow
some mist at cost of slight inaccuracy of the proxy tape.
-/

class Recovery [Engine] : Prop where
  works {a} {x : ∀ i, Inp i} {e : RepresentativeSequence (R3 → R3)}
    {m : RepresentativeSequence Movie} :
    Engine.run.Ok a → Represents x a → (Ev i, Slip i (e i)) →
    (Ev i, Mist i (high 954.5 i • m i)) →
    (Ev i, Sustained i (plus (load (x i).2) (m i)) (run (x i) (e i) (m i)) ∧
      Dawn i (load (x i).2)) ∧
    ∃ b : CapsuleExposure.Fax.X, Represents (fun i => tape i (run (x i) (e i) (m i))) b ∧
      ‖b - Engine.run.out a‖ ≤ (Budget.fee 954)⁻¹

end StableCascade.Activation

end

end OAI.MathematicalPhysics.NavierStokes
