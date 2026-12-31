module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.Run
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Rim.Processor

/-!
# Rebasing at inherited packets

The old theater `a` has packets of one sibling (`side`).
The new theater `w` inherits them, now with a sibling family of additional packets in
the geometry, and possibly slightly different background. In both we turn on
only the inherited packets. The additional packets here are passive.

Under this change of theaters we want to transfer entire sequences
of exterior histories (formal WKB expansions) with as little change
as possible to both the fields and the shifts with order.

Use `Pact` inductively. Given related histories at order n, if the
old one advances with muffling to order n+1, we prepare the new one too for order n+1;
to complete the advance one needs to make a final phase change. Thus one has the chance
to match to an interior solution as part of each step.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Rest.Solder

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Cyl Ultra Optic
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open Stab.Laser Stab.Laser.GlobalK Games WJ

/-- Outer diamond of interest. -/
def pod (s : Site) (i : UnitID) := s.diamond i (15 * Way.L)

/-- Relation of apertures. Writing `s` for the new site, `t` for the old one. -/
structure Layout (s t : Site) (side : Bool) : Prop where
  ext : s.exterior ⊆ t.exterior
  passive {i} (hi : s.has i) (hp : ¬ t.has i) : pod s i ⊆ t.exterior \ t.aperture
  aperture : t.aperture ⊆ s.aperture
  carrier : Set.EqOn s.carrier t.carrier t.aperture
  owned {z} : z ∈ t.aperture ↔ z ∈ s.aperture ∧
    ∃ c y i l, s.way.On c i l y ∧ putAt c y = z ∧ i.sib = side
  active {i} (hi : t.has i) : pod s i ∩ s.aperture ⊆ t.aperture

variable (w a : Theater) (side : Bool)

/-- A new and an old history are suitably close. The old oscillations
on the new exterior are confined to the old aperture (where the carriers agree), on which
also phase corrections agree; and globally only negligible corrections
were made to the mean metric increment.

Thus one can compare the physical predictions. -/
structure Linked (y x : Hist Film) : Prop where
  tail : Tail w 2 (fun b => (y b).g - (x b).g)
  wave : Ev (∀ b, (y b).v = (x b).v)
  phase : Ev (∀ b, Set.EqOn (y b).p (x b).p a.site.aperture)
  silent : Ev (∀ b, ∀ z ∈ a.site.exterior, z ∉ a.site.aperture → ∀ θ, (x b).v (z, θ) = 0)
  active : Ev (∀ b i, a.site.has i → Set.EqOn (y b).g (x b).g (pod w.site i))

abbrev Right (n : ℕ) (x : Hist Film) := Ready w .run (Gain.tip side) n .a 0 (twice x)
abbrev Change (n : ℕ) (x : Hist Film) := Shift w .run n (twice x)

/-- The eikonal equation at order n on the given subset of the exterior. -/
def eik (n : ℕ) (Ω : Hy (Set (V 4))) (u : Hist Film) :=
  Ev (∀ ℓ i z, z ∈ Ω → (source w .run n 0 (twice u) ℓ i).2.1 z = 0)

def tweak (p : PhaseFn) : Film := Film.mk 0 p 0 0 0 0

/-- Preparation `u` for advancing from `y`, in step with an old advance
from `x` to `x'`. In particular:
* eikonal equation ready at order n on the old aperture,
* passive-diamond solution data through order n to prescribe for the
  plain interior wave system,
* only negligible corrections on top of the old metric-mean shift. -/
structure Coat (n : ℕ) (y x x' u : Hist Film) : Prop extends Linked w a u x' where
  shift : Change w n (u - y)
  adjust : Tail w n (fun b => ((u b).g - (y b).g) - ((x' b).g - (x b).g))
  form : Form w .run (w.site.lantern (Gain.tip side)) 0 (twice u)
  accuracy : Accuracy w .run n n 0 (twice u)
  owned : eik w n a.site.aperture u
  passive : Ev (∀ i, w.site.has i → ¬ a.site.has i → ∀ z ∈ pod w.site i,
    (∀ b, (u b).p z = (y b).p z) ∧
    (∀ b, ContDiffAt ℝ ∞ (u b).g z) ∧
    let p := project w.site.mint.par z
    (∀ᶠ b in 𝓝[≠] (0 : ℝ), Bank.Sound p ((u b).g z)) ∧
    Weak (n + 1) (fun b => Bank.form.resid (p, project
      (fun c => j2 ((u b).g ∘ putAt c)) z)))

/-- Inductive invariant and transfer step. Start at n = 2.

`advance` gives a coat and promises that after the phase touch-up,
if the eikonal equation is finalized, so is the whole step. -/
structure Pact (ok : ℕ → Hist Film → Hist Film → Prop) : Prop where
  layout : Ev (Layout w.site a.site side)
  linked {n : ℕ} {y x : Hist Film} : ok n y x → Linked w a y x
  start {y x : Hist Film} : Right w side 2 y → Right a side 2 x → ok 2 y x
  advance {n : ℕ} {y x x' : Hist Film} : 2 ≤ n → ok n y x → Right w side n y → Right a side n x →
    Right a side (n + 1) x' → Change a n (x' - x) → Rim.Muffled a (n + 1) (x' a.scale.a) →
    ∃ u : Hist Film, Coat w a side n y x x' u ∧
      ∀ y' : Hist Film, Change w n (y' - u) →
        Ev (∀ b, ∃ p, y' b = u b + tweak p ∧ Set.EqOn p 0 a.site.aperture) →
        eik w n w.site.aperture y' →
          ok (n + 1) y' x' ∧ Right w side (n + 1) y'

class API : Prop where
  pact {w a : Theater} {side : Bool} : w.Online → a.Online → w.Inherits a side → ∃ ok, Pact w a side ok

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Rest.Solder
