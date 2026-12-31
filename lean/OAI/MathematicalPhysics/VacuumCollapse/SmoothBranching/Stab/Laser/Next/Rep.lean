module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Scale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.QForm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoords

/-!
# Exterior laser representatives

Definitions shared around Hn. We extend single-phase WKB representations
from an inner collar into an annulus. `Beam` is ordinary geometry; we only
need finite differentiability here. `Rep` is raw data of such a representation:
slow field, amplitude, phase. `Leads` and `Accurate` give asymptotic conditions,
the latter involving the deleted wave equation and the eikonal equation.

To follow **first variations** through this construction, our certificates
use a pair of representatives with a tiny separation `δ`. Thus we keep track
of `Leads` and the errors in `Accurate` for a difference. This includes the
ordinary case: `δ = 1`, measuring relative to the fixed base.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Next

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open WJ EAlg Ultra Set
open scoped Real Matrix

abbrev Sp := V 4
abbrev Pad := V 4 × ℝ
abbrev TenField := V 4 → Ten ℝ
abbrev Carrier := Pad → Ten ℝ
abbrev Scalar := V 4 → ℝ

def padded (A : Set Sp) : Set Pad := Prod.fst ⁻¹' A

/-- A globally assembled ray mask and base phase; age increases along
the rays in the region of interest, capturing the bounded flight property. -/
structure Beam where
  ρ : Scalar
  φ : Scalar
  age : Scalar
  deriving Inhabited

namespace Beam

variable (b : Beam)

def vec (a : Sp → Mat 4 4) (x : Sp) : Sp :=
  a x *ᵥ grad b.φ x

def core (A : Set Sp) : Set Sp :=
  {x | x ∈ A ∧ b.ρ x < 6}

structure Optical (a : Sp → Mat 4 4) (x : Sp) : Prop where
  null : symb (a x) (grad b.φ x) = 0
  lock : fderiv ℝ b.ρ x (b.vec a x) = 0
  flight : 0 < b.vec a x 0 * fderiv ℝ b.age x (b.vec a x)

structure Valid (A : Set Sp) (a : Sp → Mat 4 4) (P : ℝ) (n : ℕ) : Prop where
  per_ρ : Function.Periodic b.ρ (tx P 0)
  per_φ : Function.Periodic b.φ (tx P 0)
  per_age : Function.Periodic b.age (tx P 0)
  cd_ρ : ∀ x ∈ closure A, ContDiffAt ℝ n b.ρ x
  cd_φ : ∀ x ∈ closure A, ContDiffAt ℝ n b.φ x
  cd_age : ∀ x ∈ closure A, ContDiffAt ℝ n b.age x
  rays : ∀ x ∈ closure A, b.ρ x < 8 → b.Optical a x

end Beam

/-- Equalities here refer only to a domain; invariance of the domain,
where needed, is a hypothesis on its own. -/
def Shifts {X E : Type*} [Add X] (A : Set X) (v : X) (f : X → E) :=
  ∀ x ∈ A, f (x + v) = f x

/-- The three WKB fields. -/
abbrev Rep := TenField × Carrier × Scalar
/-- The pair of WKB residual fields: deleted wave and eikonal. -/
abbrev Defect := Carrier × Scalar

def rest (b : Beam) (u : TenField) : Rep := (u, 0, b.φ)

namespace Rep

variable (r : Rep)

abbrev g := r.1
abbrev amp := r.2.1
abbrev φ := r.2.2

/-- Evaluated field at frequency `K`. -/
def eval (K : ℝ) : TenField :=
  r.g + K⁻¹ • (r.amp ∘ angle r.φ K⁻¹)

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (F : QForm E SymIx)

/-- WKB residuals, taking background parameters as an independent
argument (they can also be generated nonlocally). -/
def defect (K : ℝ) (p : Sp → E) : Defect :=
  (fun z => F.del 1 K⁻¹ (p z.1) (j2 r.g z.1) (jCov r.φ z.1) (jFast r.amp z),
   fun x => symb (F.a (p x, r.g x)) (grad r.φ x))

end

end Rep

structure Rep.Periodic (A : Set Sp) (P : ℝ) (r : Rep) : Prop where
  g : Shifts A (tx P 0) r.g
  amp : Shifts (padded A) (tx P 0, 0) r.amp
  φ : Shifts A (tx P 0) r.φ

structure Shape (b : Beam) (A : Set Sp) (v : Carrier) : Prop where
  periodic : ∀ x ∈ A, Function.Periodic (fun t => v (x,t)) (2 * π)
  support : ∀ x ∈ A, 1 < b.ρ x → ∀ t, v (x,t) = 0

/-! ## Size conventions

Orders are standard here. Use ordinary budgets unless marked negligible.
`Little` bounds include the both-zero case.
-/

section

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

def JB (A : Set X) (n : ℕ) (B : Hy ℝ) (f : Hy (X → E)) :=
  ∀ x : Hy X, Ev (x ∈ A) → JetAt Budget.base n B f x

def Little (A : Set X) (n : ℕ) (B : Hy ℝ) (f : Hy (X → E)) :=
  ∀ x : Hy X, Ev (x ∈ A) → Ev (ContDiffAt ℝ n f x) ∧ jnorm n f x ≺₀ B

def Negl (ω : Scale) (A : Set X) (n : ℕ) (f : Hy (X → E)) :=
  ∀ x : Hy X, Ev (x ∈ A) → Ev (ContDiffAt ℝ n f x) ∧ jnorm n f x ≺[ω.poly] 1

end

structure RepNegl (ω : Scale) (A : Set Sp) (n : ℕ) (r : Hy Rep) : Prop where
  g : Negl ω A n r.g
  amp : Negl ω (padded A) n r.amp
  φ : Negl ω A n r.φ

/-- Leading asymptotics relative to `δ`, with slow column `c` (used with `c`
bounded). The last argument is the *increment* in the representative.
We only need a square-root smallness threshold for both fast variables. -/
structure Leads (ω : Scale) (A : Set Sp) (n : ℕ) (δ : Hy ℝ)
    (c : Hy TenField) (r : Hy Rep) : Prop where
  slow : Little A n (δ * ω.σ) (r.g - (δ * ω.σ) • c)
  amp : Little (padded A) n (δ * Real.sqrt ω.σ) r.amp
  phase : Little A n (δ * Real.sqrt ω.σ) r.φ

/-- Package a representative with the errors under consideration. -/
abbrev Stamp := Rep × Defect × TenField

def stamp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : QForm E SymIx) (K : ℝ) (p : Sp → E) (u : TenField) (r : Rep) : Stamp :=
  (r, r.defect F K p, u - r.eval K)

def rested (b : Beam) (u : TenField) : Stamp := (rest b u, 0, 0)

/-- WKB certificate. In the singleton case use `δ = 1` and
`d = stamp F K p u r - rested b base`. In the variation case we already
have a certified representative and use `d` the difference of two stamps.
Periodicity in spacetime is not required here (it can be specified
separately for an undifferenced representative). -/
structure Accurate (ω : Scale) (b : Beam) (A : Set Sp) (n : ℕ) (δ : Hy ℝ)
    (c : Hy TenField) (d : Hy Stamp) : Prop where
  leads : Leads ω A n δ c d.1
  shape : Ev (Shape b A d.1.amp)
  del : JB (padded A) n (δ * (ω.K ^ n)⁻¹) d.2.1.1
  eik : JB (b.core A) n (δ * (ω.K ^ n)⁻¹) d.2.1.2
  eval : JB A n (δ * (ω.K ^ n)⁻¹) d.2.2

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Next
