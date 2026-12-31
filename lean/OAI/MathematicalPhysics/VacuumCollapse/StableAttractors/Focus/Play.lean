module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Image
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Beam
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Equations

/-!
# Wave estimates and pin targets ([V] K1)

Complements the outer expansion, for stabilization and Carve.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false

open ER Veil Aug Wedge Set
open Source (Config)

variable {c : Config}

/-- A target for the pinned linear problem, in lab coordinates.
Can encode also an extra variation of any frozen setting input,
without cascading, i.e., directly at the final freeze stage. -/
structure Target where
  acc : TenF
  frozen : Frozen

/-- The target acceleration in

    linF(p, response) = target + negligible.

Here `linF` includes feedback linearization.
Thus moving the `varF` term to the left would correspond to an extra
settings variation on that side with sign reversed (`r.frozen`
fields with a minus sign). -/
def Target.force (r : Target) (p : Play c) : TenF :=
  r.acc + p.frozen.varF p.g r.frozen 0

def Target.fields (r : Target) (x : Pt) :=
  (r.acc x, r.frozen.a x, r.frozen.lam x, r.frozen.f x)

variable (j : Job c) (K : Scale)
local notation "k" => K.val

/-- Target *data* smooth, subpower, zero through time zero,
supported away from the base source ray. -/
structure Admissible (r : ℋ Target) : Prop where
  smooth : Ev (COn ⊤ r.fields univ)
  cost : ∀ x : ℋ Pt, K.g.Sym ⊤ r.fields x 1 1
  past : Ev (∀ x : Pt, x 0 ≤ 0 → r.fields x = 0)
  clear : ∃ d > 0, Ev (∀ x : Pt, dist x (j.base.ray (x 0)) ≤ d → r.fields x = 0)

/-- Combined measure of frozen settings. -/
def labSet (p : Play c) (x : Pt) :=
  (p.frozen.a x, p.frozen.lam x, p.frozen.f x)

/-- A Carve cap estimate. Specifies a power gain outside radius `2*a^3`.
Radius measured in axis coordinates. -/
def Job.capSize (j : Job c) (i : j.Id) (k' : ℝ) (x : Pt) : ℝ :=
  a k' ^ j.order * if radius ((j.beam i).a.localize x) ≤ 2 * a k' ^ 3 then 1 else
    a k' ^ (1/4 : ℝ)

/-- Estimates on the constructed waves and slow fields.

* Outer expansion
* Also near vertices: lens expansions (in axis coordinates)
  for Training; cap estimates for Carving
* Small drift of the slots and frozen settings
* Unit-cost drift estimate through many orders in the wedge
  near its upper barrier (near source).
-/
structure Estimates (p : ℋ (Play c)) : Prop where
  image : ∃ f : ℋ Image, Resolves j K p f
  slots : ∀ t : ℋ ℝ, K.g.Sym ⊤ (p.slots - j.base.slots) t 1 (j.drift k)
  settings : ∀ x : ℋ Pt, K.g.Sym ⊤ (labSet p - labSet j.base) x 1 (j.drift k)
  lens : j.order = 1 → ∀ i : j.Id,
    ∃ (U : Set Pt) (r : ℋ Lens.Series),
      X.cons (j.tv i) 0 ∈ interior U ∧
      Lens.Spec K U (j.beam i).a j.base.pull p.pull r (Lens.BeamEq j.base.ice j.base.pull)
  cap : 8 ≤ j.order → ∀ i : j.Id, ∀ x : ℋ Pt, Cv x (j.vertex i) →
    K.g.Sym ⊤ (p.pull - j.base.pull) x (fun _ => k) (j.capSize i k x)
  upper : ∃ w < j.D.upper, ∃ d > 0, ∀ x : ℋ Pt,
    Ev (x ∈ j.arena ∧ ‖j.D.rel x‖ ≤ d ∧
       j.D.v x ∈ Icc (barrier j.D.b w (j.D.θ x)) (j.D.hi (j.D.θ x))) →
    K.g.Sym ↑(c.r + 950) (p.pull - j.base.pull) x 1 (j.drift k)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
