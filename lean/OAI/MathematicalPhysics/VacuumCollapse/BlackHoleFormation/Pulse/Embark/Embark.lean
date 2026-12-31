module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Cargo.Cargo
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Pt
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.StrongNear

/-!
# Collar of the starting face

`Embark` is the cargo together with a collar through the actual geometry
in the old spacetime. We ask for this collar only down to the edge
(the Cauchy horizon), but through margins. The full solution driven by
the later pulses can thus be required to agree with this geometry in
a germ along the face, down to the edge.

`Conv` is the convergence supplied by perturbing the old solution.
High-order convergence near scri can require pulling back by some
large power of w; this is needed in particular for passage from
ideal old solutions to solutions regularized near past timelike infinity.
The collar convergence is only required near scri; farther in it
suffices to have ordinary convergence of the incoming datum.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter AP AP.Scri
open scoped ContDiff Topology

structure Embark extends Cargo where
  u : Pt → State
  S : Beam

namespace Embark
open SmoothBranching

def band (a r : ℝ) : Set ℝ := Icc (a-r) (a+r)

/-- Ribbon along the starting face, down to slightly beyond the edge. -/
def ribbon (e : Embark) (a r : ℝ) : Set Pt :=
  {p | p.v ∈ band a r ∧ p.w ∈ Icc 0 (e.edge (n p.u) + r) ∧ p.u ≠ 0}

structure Good (e : Embark) (k : ℕ) (a r : ℝ) : Prop where
  width : 0 < r
  cargo : e.toCargo.Good k
  live : Live level e.S (band a r)
  equiv : IsEquiv e.u
  cd {p} : p ∈ e.ribbon a r → ContDiffAt ℝ k e.u p
  full {p} : p ∈ e.ribbon a r → FullAt 1 (lapse level) e.u p
  left {p} : p ∈ e.ribbon a r → p.v = a → (e.u p).ψ 4 = e.inlet.left (p.w, p.u)
  bottom {v q} : v ∈ band a r → q ≠ 0 →
    e.u ((v, 0), q) = broadcast 1 level e.S a e.inlet.bill (v,q)
  smooth {q} : q ≠ 0 → ∀ᶠ p in 𝓝 ((a,(0:ℝ)),q), ContDiffAt ℝ ∞ e.u p

structure Conv (k : ℕ) (a : ℝ) (E : ℕ → Embark) (e : Embark) : Prop where
  edge {n} : rad n = 1 → TendsCAt k atTop (fun i => (E i).edge) e.edge n
  left : StrongNear k atTop (fun i => (E i).inlet.left) e.inlet.left
    (Ioc 0 2 ×ˢ {q | q ≠ 0})
  corner : ∃ m : ℕ, 0 < m ∧ Even m ∧
    StrongNear k atTop (fun i => (E i).u ∘ Pt.power m) (e.u ∘ Pt.power m)
      {p | p.v = a ∧ p.w = 0 ∧ p.u ≠ 0}

end Embark

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse
