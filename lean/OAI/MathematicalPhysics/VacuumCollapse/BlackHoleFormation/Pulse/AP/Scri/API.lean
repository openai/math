module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Trace
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.PrepProblem
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends

/-!
# AP scri trace laws

Setting up the notions for integration, equivalence with intrinsic field equations, convergence.
With this interface, null-infinity data for a rectangle reduce to a
lapse profile, a spin-two shear profile, and a few fields at a single cut.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching

open Set
open scoped ComplexConjugate ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
open Filter
open scoped Topology

/-- Extend a field from null infinity constantly in depth. -/
abbrev fill {A : Type*} (s : Sky → A) : Pt → A := fun p => s (p.v, p.u)

/-- Lift a point of null infinity to AP coordinates. -/
abbrev here (p : Sky) : Pt := ((p.1,0), p.2)

/-- Given charges along a domain of null infinity, their evolution law. -/
structure Laws (e : ℝ) (L : Tilt) (S : Beam) (b : Sky → Bill) (p : Sky) : Prop where
  mass : dvS (fun q => (b q).mass) p = flux L S p
  third : dvS (fun q => (b q).third) p =
    source e L S 2 (weyl1 e L S) (fun q => weyl2 e L S q (b q).mass) p
  fourth : dvS (fun q => (b q).fourth) p =
    source e L S 3 (fun q => weyl2 e L S q (b q).mass) (fun q => (b q).third) p

/-- Canonical frame gauge at scri: dyad aligned, real boost part
trivial to first order, radial expansion zero. -/
structure Gauge (s : State) : Prop where
  dyad : s.z 0 = basis 1
  boost : s.k 0 = 0
  expansion : (s.t 1).re = 0

/-- Convergence hypotheses for trace evolution up to a particular point.
Time of the initial slice fixed. Only the limiting lapse needs to be
nonzero at points of the closed interval for these conclusions. -/
structure Ingoing (k : ℕ∞ω) {ι P : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P] (l : Filter ι) (z : P)
    (e : ι → P → ℝ) (e₀ : P → ℝ)
    (L : ι → P → Tilt) (L₀ : P → Tilt)
    (S : ι → P → Beam) (S₀ : P → Beam)
    (a : ℝ) (b : ι → P → Q → Bill) (b₀ : P → Q → Bill) (p : Sky) : Prop where
  order : k ≠ ω
  frame : p.2 ≠ 0
  scale : TendsCAt (k+4) l e e₀ z
  coeff (v) : v ∈ uIcc a p.1 → tilt (L₀ z) (v,p.2) ≠ 0 ∧
    TendsCAt (k+4) l (fun i x => L i x.1 x.2) (fun x => L₀ x.1 x.2) (z,v) ∧
    TendsCAt (k+4) l (fun i x => S i x.1 x.2) (fun x => S₀ x.1 x.2) (z,v,p.2)
  init : TendsCAt (k+4) l (fun i x => b i x.1 x.2) (fun x => b₀ x.1 x.2) (z,p.2)

/-- Properties of the full prescribed trace at a point. -/
structure Sound (e : ℝ) (L : Tilt) (S : Beam) (a : ℝ) (b : Q → Bill) (p : Sky) :
    Prop where
  laws : Laws e L S (pay e L S a b) p
  cdPay : ContDiffAt ℝ ∞ (pay e L S a b) p
  cdTrace : ContDiffAt ℝ ∞ (broadcast e L S a b) p
  eqs : ScriAt e (lapse L) (fill (broadcast e L S a b)) (here p)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri
