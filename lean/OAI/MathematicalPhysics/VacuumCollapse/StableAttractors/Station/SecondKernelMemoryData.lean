module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondKernelReading
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondKernelForce
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailHistory
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailDeck
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady

/-!
# History estimates

Linear augmented solutions on bounded inputs. All evolutions here are
on the full ball; later we will evaluate on decks.
We package the low regularity estimates needed both for upgrade on a
deck and for the low-regularity test-reading bounds there. See
`Memory` (`Good.memory`) for the proof.

`high` selects two levels:
* cheaper inputs (through `r+1000`), snapshot estimates at work;
* or inputs through forceReg, snapshot estimates at workHi.
In both cases, slots and field on spacetime are estimated through c.W.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station

set_option autoImplicit false

public section
noncomputable section

open Kernel Veil ER Set Tail Wedge Aug

@[expose] section

variable {c : Source.Config} (s : Station c)

/-- Exponential envelope, referenced to a local echo time `τ`. -/
def frostWeight (η τ : ℝ) : ℝ → ℝ := fun t => Real.exp (-η * (t-τ))

/-- Subtract final unstable coefficient. -/
def colder (f : TenF) : Run c ℝ :=
  s.orbit.ret f - s.orbit.continued (s.orbit.retU f)

/-- Subtract continuation through an intermediate seam projection. -/
def cooler (f : TenF) (n : ℤ) : Run c ℝ :=
  s.orbit.ret f - s.orbit.continued ((s.orbit.act ^ (-n)) (s.orbit.seamU (s.orbit.ret f) n))

/-- Solution with low bounds on a time set. -/
structure Kept (G : Gauge) (I : ℋ (Set ℝ)) (w : ℋ (ℝ → ℝ))
    (f : ℋ TenF) (x : ℋ (Run c ℝ)) : Prop where
  past : Ev (Past I)
  lin : Ev (s.orbit.Lin univ (.ofForce f) x)
  slots (t : ℋ ℝ) : Ev (t ∈ I) → G.Sym c.W x.slots t 1 (w t)
  g (y : ℋ Pt) : Ev (y ∈ s.orbit.lab I) → G.Sym c.W x.g y 1 (w (y 0))

/-- With additionally snap bounds at work/workHi. -/
structure Retained (G : Gauge) (I : ℋ (Set ℝ)) (w : ℋ (ℝ → ℝ)) (high : Bool)
    (f : ℋ TenF) (x : ℋ (Run c ℝ)) : Prop extends s.Kept G I w f x where
  snap (t : ℋ ℝ) : Ev (t ∈ I) →
    SnapBd G (if high then workHi c else work c) (s.orbit.slice t)
      (s.orbit.linSnap (.ofForce f) x t).ofReal (w t)

/-- Retarded forces with uniform bounds at the selected level. -/
structure Payable (c : Source.Config) (G : Gauge) (high : Bool) (f : ℋ TenF) : Prop where
  ret : Ev (Retarded c f)
  bd : ∃ M : ℋ ℝ, G.Dom M 1 ∧ Ev (CBd (if high then forceReg c else c.r + 1000) f M)

/-- Spectral memory bounds. In particular, we can check
uniform history bounds by estimating only the unstable seam coordinates. -/
structure Memory : Prop where
  /-- Global continuation has arbitrarily slow past growth. -/
  continued {G : Gauge} {b : ℋ s.U} (hb : G.Dom b 1) (T : ℝ) {η} (he : 0 < η) :
    s.Retained G (Iio T) (frostWeight η 0) true 0 (s.orbit.continued b)
  /-- Past-starting retarded response. -/
  ret {G high} {f : ℋ TenF} (hf : Payable c G high f) (a : ℝ)
      (ha : Ev (During (Ici a) f)) (T : ℝ) :
    s.Retained G (Iio T) 1 high f (s.orbit.ret f)
  /-- Bounded unstable coordinates suffice for bounded history. -/
  bounded {G high} {f : ℋ TenF} (hf : Payable c G high f)
      (hu : ∀ n : ℋ ℤ, G.Dom (s.orbit.seamU (s.orbit.ret f) n) 1) :
    s.Retained G univ 1 high f (s.orbit.ret f)

  /-- Subtraction at seam n gives controlled past growth, and
  stays bounded through each fixed additional duration. -/
  cooler {G high} {f : ℋ TenF} (hf : Payable c G high f) (n : ℋ ℤ) (T : ℝ) {η} (he : 0 < η) :
    s.Retained G (Iio (T+n*s.L)) (frostWeight η (n*s.L)) high f (s.cooler f n)
  /-- Ultimate subtraction for a compact-time forcing gives exponential
  decay with controlled past growth. -/
  decay : ∃ ε > 0, ∀ {η}, 0 < η → η ≤ ε → ∀ {G high} {f : ℋ TenF}, Payable c G high f →
    ∀ a b : ℝ, Ev (During (Icc a b) f) →
      s.Retained G univ (frostWeight η 0) high f (s.colder f)

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station
