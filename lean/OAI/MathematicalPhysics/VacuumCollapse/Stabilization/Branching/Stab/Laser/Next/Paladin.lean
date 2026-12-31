module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Deck
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Reactor.Reactor
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabWorkshopGridAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Phase.API
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next

/-!
# Wave machinery available on a deck

Deck periods and chamber geometry for continuation; connection with
phase theory, linear wave propagation and qualitative nonlinear inversion.

* `Deck.raw`: actual linearized machine at any dial/state pair.
* `mild`: reference potential replacement, used as a baseline for
  phase theory.
* API: in particular, readiness for qualitative inversion (`Reactor`)
  and **low** estimates for the mild machine: given `Forecast`, we
  have stability in the sense of negative growth rate at wave level one.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Next

open Branching.Ha SmoothBranching.Ha Branching.WJ SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg Branching.Ground SmoothBranching.Ground SmoothBranching.Ultra Set
open scoped Topology Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

namespace Deck

variable (d : Deck)

def cell (ξ : Dial) (u : State) : Reactor.Cell :=
  ⟨d.shop, d.scene ξ, u⟩

def raw (ξ : Dial) (u : State) : Machine SymIx :=
  (d.scene ξ).realMach d.γ 0 0 u

def refLC := d.lc d.ξ d.u

/-- The linearized machine, except using reference potential. -/
def mild (ξ : Dial) (u : State) : Machine SymIx :=
  { d.raw ξ u with
    lc := fun t x =>
      let l := d.lc ξ u t x
      (l.a, l.b, (d.refLC t x).c) }

/-- Qualification for qualitative inversion (still with a stability
question). Also ask for the chamber geometry/test of Reactor to remain
valid around this state. -/
structure Charged (b j : ℕ) (ξ : Dial) (u : State) : Prop where
  hub : Reactor.Hub d.γ d.P (d.cell ξ u) j
  cold : ∀ i : ℕ, 1 ≤ i → i ≤ b → Reactor.Cold d.γ d.P (d.cell ξ u) i
  near : ∃ ε > 0, ∀ (η : Dial) (w : State), w.Per univ →
    (∀ t x, ‖w t x - u t x‖ < ε) → Reactor.Equipped d.γ (d.cell η w)
  works : d.Stable ξ u → Reactor.Working d.γ d.P (d.cell ξ u) j

/-- Geometry and closeness conclusions at the C¹-close state.
This portion does not require time periodicity. -/
structure Current (ξ : Hy Dial) (u : Hy State) : Prop where
  field : Ev (Global 2000000 (d.lc ξ u))
  safe : Ev (∀ x ∈ closure d.active, Safe d.γ (u.uncurry x))
  good : Ev (∀ t x, (d.lc ξ u t x).good)
  principal : principal (d.lc ξ u) - principal d.refLC ≺₀g[Iso 1 univ] 1
  mild : (d.mild ξ u).lc - d.refLC ≺₀g[Iso 0 univ] 1

structure Surface (ξ : Hy Dial) (u : Hy State) : Prop where
  cost (x : Hy Sp) : ‖(d.refLC.uncurry x).c‖ ≲ 1
  substrate (x : Hy Sp) : Phase.Substrate (d.lc ξ u).uncurry x
  rim (x : Hy Sp) :
    Ev (ContDiffAt ℝ 7 d.h x) ∧ ‖d.h x‖ ≲ 1 ∧ ‖WJ.j2 (grad d.h) x‖ ≲ 1
  inside (x : Hy Sp) : Ev (Phase.outer x ≤ d.R ∧ |d.h x| ≤ 1) →
    Phase.Outflow (((d.lc ξ u).uncurry x).a) (grad d.h x) ∧ 1 ≲ ‖sp (grad d.h x)‖
  outside : ∃ δ : ℝ, 0 < δ ∧ ∀ x : Hy Sp, Ev (Phase.outer x ∈ Ioc (d.R - δ) d.R) →
    Ev (d.h x < -1) ∨ Ev (1 < d.h x) ∧ Phase.Outflow (((d.lc ξ u).uncurry x).a) (grad Phase.outer x)

/-- Properties both of the raw and the mild machine. -/
structure Service (l : Machine SymIx) : Prop where
  ready : l.Ready d.shop 1000000 univ
  periodic : l.Periodic d.P
  boot (f v : State) (a b : ℝ) : l.Aligned a → a < b →
    f.Per (Icc a b) → f.Class 1000 (Icc a b) →
    l.Sol d.shop 10000 (Icc a b) f v →
    v.Class 6 (Ioo a b)

structure Ballast (b j : ℕ) (ξ : Hy Dial) (u : Hy State) : Prop where
  charged : Ev (d.Charged b j ξ u)
  current : d.Current ξ u
  surface : d.Surface ξ u
  raw : Ev (d.Service (d.raw ξ u))
  mild : Ev (d.Service (d.mild ξ u))
  brisk : Machine.Brisk (d.mild ξ u) d.shop d.P 1 univ 0

end Deck

class PaladinAPI : Prop where
  delay (d : Deck) (ξ : Dial) (u v : State) :
    d.dF ξ u v 0 = Deck.hit (d.lc ξ u) v + (d.raw ξ u).delay.act v
  current {d : Deck} {q b : ℕ} {ξ : Hy Dial} {u : Hy State}
    (firm : d.Firm q b) (close : d.Close ξ u) (high : Ev (Global W u)) :
    d.Current ξ u
  ballast {d : Deck} {q b j : ℕ} {ξ : Hy Dial} {u : Hy State}
    (firm : d.Firm q b) (lo : W ≤ j) (hi : j ≤ b) (forecast : d.Forecast j ξ u) :
    d.Ballast b j ξ u
  lit {d : Deck} {q b j : ℕ} {ξ : Dial} {u : State} {η : Hy Dial} {w : Hy State}
    (firm : d.Firm q b) (charge : d.Charged b j ξ u)
    (dial : η - ξ ≺₀g[slotsGauge] 1)
    (state : w - u ≺₀g[Iso j univ] 1)
    (per : Ev (w.Per univ)) :
    Reactor.Lit d.γ d.P (d.cell ξ u) j (d.cell η w)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next
