module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CloseInlet
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.ReductionWheel
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CovSpectrum
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CovPlane
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Poly.Base
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Stat.Noise

/-!
# The statistical proposition before noise selection

A family of scripts, one per macro parameter and noise. For a fixed macro
parameter, typical noise gives `Works` even at adaptive inputs. We also ask
for unconditional features such as continuity on a noise ball and a polynomial
structure. This will allow selection of successful scripts continuously over
the macro parameter disk.

See [V] D0.3 (especially the moderate residual identity: here the `defect`
passes if it is small modulo L of small). `Coh.Result`: pre-selection theorem,
strengthening `RawStats` with a bound on the number of noises. After selection
see `Ready` in Program.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First

set_option autoImplicit false

@[expose] public section
noncomputable section

open Stat
open Poly renaming Map → Deg

/-- Three fields from one realization of the noise (and one macro parameter).
`shadow` is at *normalized* order-one size. -/
structure Script where
  /-- Input-independent shadow for short-line estimates. -/
  shadow : Met
  /-- Hard wave, approximated by the shadow divided by frequency. -/
  a : Inlet → Met
  /-- Whole wave to insert in the vacuum ansatz. -/
  wave : Inlet → Met

/-- Pointwise packing, for polynomial/continuity conditions. -/
def Script.read (b : Script) (p : Inlet) : Met × Met × Met :=
  (b.shadow, b.a p, b.wave p)

section

variable [Cut] [Trial]

/-- Vacuum metric linearization at macro, including cap. -/
def waveLin (u : X 4) (y : Met) : Met :=
  let w := wheel u
  Tay.L w.g w.g y + (anchor u).B (Red.dD w.g y w.S)

/-- Moderate residual. Gas variation uses metric only through the upper cutoff. -/
def defect (u : X 4) (p : Inlet) (y : Met) : Met :=
  let w := wheel u
  let z := y + p.sum
  Red.G w + Red.dG w p.cell + waveLin u y + Tay.Q w.g z z + Tay.T w.g z z z

/-- Quadratic metric Taylor coefficient of the negative cap stress,
before applying the outer B. -/
def capQuad (u : X 4) (a : Met) : Vec :=
  let w := wheel u
  let y := Red.dD w.g a w.S
  (fun x => - ((w.g x).inv.mm (a x)).mv (y x)) -
    Red.dD w.g a ((anchor u).B y)

end

attribute [local instance] Run.curr

variable [Cut] [Run]

/-- Realized statistical conclusions at one macro parameter and input:
* moderate residual tests (including cap quadratic);
* short-line moments;
* amplitude estimates with packet condition. Unlike [V] D0.3 we make
  no lower band request (in particular “hard wave” above refers to its role).
  The later closure argument will need only the upper bounds. -/
structure Works (u : ℋ (X 4)) (b : ℋ Script) (p : ℋ Inlet) : Prop where
  wave : Pass (wheel u).g (defect u p (b.wave p))
  cap : PassCap (capQuad u (b.a p))
  line : Spectrum.GoodLine N (spectrum (wheel u)) b.shadow
  shadow : Cost 0 1 .sup 0 b.shadow
  match_a : ∃ e < (0 : ℝ), Cost 0 1 .sup e (freq • (b.a p) - b.shadow)
  tail : Cost 0 1 .sup (-1.55) (b.wave p - b.a p)

/-- Candidate scripts indexed by macro parameter and noise.
For deterministic regularity, we test noises up to radius `freq` (open).
Continuity is pointwise. -/
structure Raw (q : ℋ (X 4 → Set Inlet))
    (I : ℋ Type) [∀ [Cur], Fintype I] (n : ℕ)
    (s : ℋ (X 4 → (I → ℝ) → Script)) : Prop where
  deg_input : Ev (∀ u ∈ cube, ∀ z, Deg n (s u z).read)
  deg_noise : Ev (∀ u ∈ cube, ∀ p ∈ q u, Deg n fun z => (s u z).read p)
  cont : Ev (ContinuousOn (fun t => (s t.1.1 t.2).read t.1.2)
    (inletGraph q ×ˢ {z | ‖z‖ < freq}))
  regular {u : ℋ (X 4)} {z : ℋ (I → ℝ)} {p : ℋ Inlet} :
    Ev (u ∈ cube) → Ev (‖z‖ < freq) → Ev (p ∈ q u) →
      Packet 0 1 (s u z).shadow ∧ Packet 0 1 ((s u z).a p) ∧
      Packet 0 1 ((s u z).wave p) ∧
      Ev ((s u z).shadow.Symm ∧ ((s u z).a p).Symm ∧ ((s u z).wave p).Symm)
  realized {u : ℋ (X 4)} : Ev (u ∈ cube) →
    ∀ᶠ (z : ℋ (I → ℝ)) in safe N I, ∀ p : ℋ Inlet,
      Ev (p ∈ q u) → Works u (s u z) p

/-- Raw statistical proposition, before simultaneous choice over the macro parameter. -/
def RawStats : Prop :=
  ∀ q : ℋ (X 4 → Set Inlet), Admits (fun u => (wheel u).g) q →
    ∃ (I : ℋ Type) (_ : ∀ [Cur], Fintype I) (n : ℕ)
      (s : ℋ (X 4 → (I → ℝ) → Script)), Raw q I n s

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First
