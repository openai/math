module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectPastTubeStabilityTests
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Stability.Bank
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.ProfileStation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectPastTubeWardLines
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.WardReduction

/-!
# Stability of the tube solution

This file specifies the main theorems for the stability proof
(the a priori estimate and its use to prevent exit).
See ADS, atube.

* The actual solution close to the parametrix qualifies as a
  `Backdrop`: a leading-order description of its waves.
* Instability would give a variation subject to bounds (a `Trial`).
* Two engines to improve the bounds:
  * Negative norm argument. Has to treat even low frequencies and
    see the structure of the effective source.
  * Energy argument. Has to cope with the fast waves via trilinear
    estimates. Some input from the negative norm analysis (low
    frequencies again) is already needed at this step.
* Top derivatives: linearized problem with admissible forcing.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Stability

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Ultra Filter CEFE Topology
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise Fleet

sb_fix_matrix

/-! ## Backdrop -/

/-- Collection of leading waves for one sheet. The coframe modes
are for the amplitude in its gradient (i.e. including the imaginary
frequency factor). -/
structure Verse where
  l : Score
  a : Hard Pot
  e : Hard Legs

def Verse.cymbal (v : Verse) := buzz v.l v.a
def Verse.drum (v : Verse) := buzz v.l v.e

section
variable [Setup] [Pick]

structure Sung (s : Bool) (v : Hy Verse) : Prop where
  score : Scored v.l
  potential : Singing s (optic s) v.l v.a
  coframe : Singing s (optic s) v.l v.e
  polar (k : Hy Charge) : Ev (k ∈ v.l.keys) →
    Shrill s 1 (fun x => mapC (Wave.kin (frame x) (optic s x)) (v.a k x))
  torsion (k : Hy Charge) : Ev (k ∈ v.l.keys) →
    Shrill s 1 (fun x => mapC (wedgeK (optic s x)) (v.e k x) +
      (refSol x).I.Ω • mapC (Sym.torsionSrc (frame x)) (v.a k x))

structure Played (u : HF Split) (v : Hy (Bool → Verse)) : Prop where
  sung (s : Bool) : Sung s (v s)
  potential : ∃ f : HF Pot, Cold 0 f ∧
    Thin 1 1 ((Split.a ∘ u - f) - ∑ s, (v s).cymbal)
  da (i : Fin 4) : Gain (Peak slab) 0 (barLen • pd i (Split.a ∘ u) -
    ∑ s, fun x => optic s x i • trill (v s).l (v s).a x)
  de (i : Fin 4) : Gain (Peak slab) 0 (pd i (Split.e ∘ u) - pd i (Split.e ∘ refSol) -
    ∑ s, fun x => optic s x i • (v s).drum x)

/-- What is needed for stability, of the field around which we
linearize.

* Even differentiated waves have leading descriptions. The waves
  locate sharply, and there is precision in describing the
  undifferentiated potential.
* `sharp`: smooth approximation to the coframe, capturing the smooth
  soft part, needed in the last step of the negative argument only.
-/
structure Backdrop (u : HF Split) : Prop where
  peak : Peak slab 0 u
  grad : Peak slab (-2) (parts u)
  residual : Ghost (Peak active) (T u)
  residualGrad : Ghost (Peak active) (parts (T u))
  tractor : Peak slab 1.9 (Split.I ∘ u - Split.I ∘ refSol)
  connection : Peak slab 1.9 (Split.U ∘ u - Split.U ∘ refSol)
  coldI : Cold 0 (Split.I ∘ u - Split.I ∘ refSol)
  coldU : Cold 0 (Split.U ∘ u - Split.U ∘ refSol)
  coldB : Cold 0 (Split.b ∘ u - Split.b ∘ refSol)
  second : Peak slab (-2) (parts (parts (Split.e ∘ u)))
  sharp : ∃ e : HF Legs,
    Evenly 4 1.8 (e - Split.e ∘ refSol) ∧ Peak slab 2 (Split.e ∘ u - e)
  waves : ∃ v : Hy (Bool → Verse), Played u v

end

class BackdropAPI : Prop where
  backdrop [Setup] [Ready] [Pick]
      {p u : HF Split} (hp : Pad p)
      (close : Ghost (Evenly 2) (u-p))
      (residual : Ghost (Peak active) (T u))
      (residualGrad : Ghost (Peak active) (parts (T u))) :
    Backdrop u

/-! ## Trials -/

def soundboard (u v : Fld Split) : Fld (Tri HP) :=
  edge₂ (fun x => kinetic (u x).e (v x).a)

section
variable [Setup]

/-- Test variation v about u. Boot bounds include a selection of
negative norm estimates.

We allow a kinetic forcing of size zero; this is what arises at
the top order. -/
structure Trial [Pick] (u v : HF Split) : Prop where
  quiet : Ev (Quiet v)
  known : Ev (known.EqOn v 0)
  gauge : Ev (slab.EqOn (longitudinal v) 0)
  pot : Sea 0 (Split.a ∘ v)
  b : Sea 1 (Split.b ∘ v)
  tractor : Sea 2 (Split.I ∘ v)
  connection : Sea 2 (Split.U ∘ v)
  negA : Cash 1 2 (Split.a ∘ v)
  negB : Cash 1 2 (Split.b ∘ v)
  source : Sea 0 (Res.H ∘ linT u v)
  cleanE : Ghost Sea (Res.E ∘ linT u v)
  cleanF : Ghost Sea (Res.F ∘ linT u v)
  cleanG : Ghost Sea (Res.G ∘ linT u v)

/-- Improved bounds. -/
structure Wins (v : HF Split) : Prop where
  pot : Gain Sea 0 (Split.a ∘ v)
  b : Gain Sea 1 (Split.b ∘ v)
  tractor : Gain Sea 2 (Split.I ∘ v)
  connection : Gain Sea 2 (Split.U ∘ v)
  negA : Gain (Cash 1) 2 (Split.a ∘ v)
  negB : Gain (Cash 1) 2 (Split.b ∘ v)

/-- At order zero we get approximate solutions of the full
linearized system. -/
abbrev ExactTest (u v : HF Split) : Prop :=
  Ghost Sea (linT u v)

end

/-! ## Negative argument -/

def hank [Setup] [Load] (s : Bool) (q : Fld ℝ) : Fld (Tri HP) :=
  fun x i => (0, q x • Lines.whole s x i)

class NegativeAPI : Prop where
  /-- Structure of the kinetic effective source. Needed for energy,
  in particular frequency analysis at frequencies between about
  w⁻¹ and w⁻². -/
  peeled [Setup] [Ready] [Pick] {u v : HF Split}
      (h : Backdrop u) (t : Trial u v) (x : ExactTest u v) :
    ∃ q : Hy (Bool → Fld ℝ),
      Cash 1 1.8 (soundboard refSol v - ∑ s, hank s (q s)) ∧
      (∀ s, Sea 0 (q s)) ∧
      ∀ s, ∀ c : ℝ, c < 1 → Ghost (Surf (outskirts s c)) (q s)

  /-- Once the energy argument succeeds, can improve *all* bounds. -/
  improve [Setup] [Ready] [Pick] {u v : HF Split}
      (h : Backdrop u) (t : Trial u v) (x : ExactTest u v)
      (g : Gain Sea 0 (Split.a ∘ v)) :
    Wins v

/-! ## Energy tests -/

def kineticGroup (v : Fin 4 → Fld Split) (x : V 4) : Frm Pot :=
  fun i => (v i x).a

structure Quartet [Setup] [Pick] (u : HF Split) (v : Hy (Fin 4 → Fld Split)) : Prop where
  trial (i : Fin 4) : Trial u (v i)
  closed : Ev (edge₁ (kineticGroup v) = 0)

section
variable [Setup]

def parade [Pick] [UIdx] : Receiver (V 4) :=
  mean.test (fun x => (wt incline (x 0) ^ 2 - wt incline topTime ^ 2) * (frame x).det)

def loudness [UIdx] (v : Fld Split) := mass incline (Split.a ∘ v)

def flare [Pick] [UIdx] (v : Fld Split) : ℝ :=
  mean (fun x => wt incline (x 0)^2 * flux (frame x) (v x).a (v x).a)

end

class TestsAPI : Prop where
  positive [Setup] [Ready] [Pick] {u v : HF Split}
      (h : Backdrop u) (t : Trial u v) :
    ∃ c : ℝ, 0 < c ∧ Favor (flare v - c * loudness v ^ 2)

  one [Setup] [Ready] [Pick] {u v : HF Split}
      (h : Backdrop u) (t : Trial u v) :
    Gain Size 0 (parade (fun x =>
      testOne (frame x) (refSol x).I (u x).a (v x).a (v x).a))

  grad [Setup] [Ready] [Pick] {u v : HF Split}
      (h : Backdrop u) (t : Trial u v)
      {z : Hy (Fin 4 → Fld Split)} (q : Quartet u z) (i : Fin 4) :
    Gain Size 0 (parade (fun x =>
      testGrad (pd i (Split.e ∘ u) x - pd i (Split.e ∘ refSol) x) (kineticGroup z x) (v x).a))

  two [Setup] [Ready] [Pick] {u v : HF Split}
      (h : Backdrop u) (t : Trial u v) (ex : ExactTest u v) :
    Gain Size 0 (parade (fun x => pair22 (edge₁ (Split.a ∘ u) x) (v x).ell))

/-! ## Energy argument -/

/-- Principal part of the kinetic forcing from a commutator. -/
def squeal (u : Fld Split) (i : Fin 4) (v : Fin 4 → Fld Split) : Fld (Tri HP) :=
  fun x => d₂ (fun j => kinetic (pd i (Split.e ∘ u) x) (v j x).a)

/-- Admissible kinetic forcing. -/
inductive Allow [Setup] [Pick] (u : HF Split) (A : Hy ℝ) : HF (Tri HP) → Prop
  | small {f : HF (Tri HP)} (h : Gain Sea 0 f) : Allow u A f
  | comm {z : Hy (Fin 4 → Fld Split)} (q : Quartet u z)
      (h : ∀ j, loudness (z j) ≲ A) (i : Fin 4) :
      Allow u A (squeal u i z)
  | congr {f g : HF (Tri HP)} : Allow u A f → Ev (f=g) → Allow u A g
  | neg {f : HF (Tri HP)} : Allow u A f → Allow u A (-f)
  | add {f g : HF (Tri HP)} : Allow u A f → Allow u A g → Allow u A (f+g)

class EnergyAPI : Prop where
  base [Setup] [Ready] [Pick] {u v : HF Split}
      (h : Backdrop u) (t : Trial u v) (x : ExactTest u v) :
    Gain Sea 0 (Split.a ∘ v)

  top [Setup] [Ready] [Pick] {u v : HF Split}
      (h : Backdrop u) (t : Trial u v)
      (e : Gain Sea 2 (Split.e ∘ v))
      (s : Allow u (loudness v) (Res.H ∘ linT u v)) :
    Gain Sea 0 (Split.a ∘ v)

/-! ## Preventing exit -/

class WallAPI : Prop where
  wall [Setup] [Ready] [Pick] {k : ℕ} (hk : 20 ≤ k)
      {p : HF Split} (hp : Pad p)
      {δ : Hy ℝ} (hδ : Ev (0 < δ)) (ht : Tiny δ)
      {v : HF Split} (hv : Ev (Quiet v)) (hvK : Ev (known.EqOn v 0))
      (hg : Ev (slab.EqOn (longitudinal v) 0))
      (hr : Tiny (burden k (δ⁻¹ • (T (p+v) - T p)))) :
    Ev (burden k v ≠ δ)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Stability
