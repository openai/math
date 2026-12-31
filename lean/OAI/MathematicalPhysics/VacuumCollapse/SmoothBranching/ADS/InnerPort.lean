module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.HeadlineBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalDev
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius

/-!
# Port through the central slice

Interfaces for inserting the persistent core in the reflecting spacetime, ADl.
We label the later (central) slice by `z` on the unit disk; the small central
part will be in chamber marking. For joining the two constructions we use:

* lower interface, `Shoe`: compactified gauge at that slice,
  with metric and defining function jets and the wall marking of the cut.
  This is how close lower solutions can be specified at the port. For
  inserting in an actual lower solution, agreement of just the physical
  data and marking here suffices (`Shoe.Lower`).
* upper interface, `Roof`: compact development for the folded data, with
  candidate horizon sweeping from the inner edge up to the wall. As a
  guide, it only has to be available at the nominal insertion and does
  not have to support the final smooth continuation. We apply compact
  stability once more before making that join.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

/-- Lower port. Uses a smooth solution germ, but proximity
does not test it beyond its jets. -/
structure Shoe where
  W : Wall (flat 4)
  U : Set (V 4)
  base : sph 2 → ℝ

namespace Shoe
variable (f : Shoe)

def data : Data := f.W.g.data (tx 0)
def ring (θ : sph 2) : cyl := f.W.mark (tx 0 θ.val)

structure Valid : Prop where
  sub : sheet ⊆ f.U
  relOpen : RelOpen f.U tube
  good : f.W.Good ∞ f.U
  temporal : f.W.h.TemporalOn (fun p : V 4 => p 0) sheet
  time : ∀ p ∈ sheet, f.W.h.time p (tx 1 0)
  ring_eq : range f.ring = {q : cyl | q.1 = f.base q.2}

/-- Closeness with exactly the same marked cut. -/
structure Close (f' : Shoe) (j : ℕ) (ε : ℝ) : Prop where
  ring : f'.ring = f.ring
  metric : ∀ p ∈ sheet, jnorm j (f'.W.h.mat - f.W.h.mat) p < ε
  omega : ∀ p ∈ sheet, jnorm j (f'.W.Ω - f.W.Ω) p < ε

structure Lower (X : Universe) (μ : V 3 → X.M) : Prop where
  mg : X.MG
  cd : CdNear (flat 3) X.M ∞ μ disk
  maps : MapsTo μ disk X.U
  injOn : InjOn μ disk
  spacelike : ∀ z ∈ disk, (X.h.first (flat 3) μ z).PosDef
  after : MapsTo μ disk (X.h.chronFuture X.U X.initial)
  boundary : ∀ θ : sph 2, μ θ.val ∈ X.face
  mark : ∀ θ : sph 2, X.mark (μ θ.val) = f.ring θ
  data : EqOn (X.g.data μ) f.data (interior disk)

end Shoe

/-- Upper port. -/
structure Roof where
  W : Wall (flat 4)
  U : Set (V 4)
  T : V 3 → ℝ
  deadline : sph 2 → ℝ

namespace Roof
variable (R : Roof)

def shell (sec : V 3 → ℝ) : Set (V 3) :=
  {z ∈ disk | sec z ≤ rad z}

def K (sec : V 3 → ℝ) : Set (V 4) :=
  {p | sp p ∈ shell sec ∧ p 0 ∈ Icc 0 (R.T (sp p))}

def top (sec : V 3 → ℝ) : Set (V 4) :=
  {p | sp p ∈ shell sec ∧ p 0 = R.T (sp p)}

def ray (p : V 4) : V 4 :=
  -((R.W.h.mat p)⁻¹ *ᵥ jac (flat 4) line (fun x : V 4 => x 0 - R.T (sp x)) p 0)

/-- Upper guide through the wall deadline. The section function `sec`
is separately specified (used with positive, interior values, constant
on rays). Data matched as germs even at the inner edge. Orientation
of the ray at the wall is outward. -/
structure Valid (r : ℕ) (f : Shoe) (sec : V 3 → ℝ) (d : Data) : Prop where
  sub : R.K sec ⊆ R.U
  relOpen : RelOpen R.U tube
  good : R.W.Good r R.U
  temporal : R.W.h.TemporalOn (fun p : V 4 => p 0) (R.K sec)
  time : ∀ p ∈ R.K sec, R.W.h.time p (tx 1 0)
  cd : ∀ z ∈ shell sec, ContDiffAt ℝ r R.T z
  edge : ∀ z ∈ disk, sec z = rad z → R.T z = 0
  pos : ∀ z ∈ disk, sec z < rad z → 0 < R.T z
  null : ∀ p ∈ R.top sec, bil (R.W.h.mat p) (R.ray p) (R.ray p) = 0
  transverse : ∀ p ∈ R.W.face (R.top sec),
    (jac (flat 4) line R.W.Ω p *ᵥ R.ray p) 0 < 0
  data : ∀ z ∈ interior disk, sec z ≤ rad z →
    R.W.g.data (tx 0) =ᶠ[𝓝 z] d
  mark : ∀ θ : sph 2, R.W.mark (tx 0 θ.val) = f.ring θ
  dom : R.W.dom (R.K sec) = {q : cyl | q.1 ∈ Icc (f.base q.2) (R.deadline q.2)}
  dom_top : R.W.dom (R.top sec) = {q : cyl | q.1 = R.deadline q.2}
  deadline_cd : Cd (sph 2) line r R.deadline

end Roof

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
