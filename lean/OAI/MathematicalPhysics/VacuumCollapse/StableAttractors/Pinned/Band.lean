module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcX
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Slow transports for Fourier launch

Interface between WKB algebra and local transport geometry, shared for V I2
and M3. Keep launch time as a smooth parameter. For source crossing,
`core` lies in the cove, open (omits terminal boundary through source).
`ext` can cross the source; `low` is the part below the lower barrier.
The cost radius `rad` concerns the complementary tail. For passages away
from source one can just take `low` empty and `rad` = 1.

All domains here can depend on Cur, e.g. to track rays for a moving
launch slope.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set

/-- Launch time and spacetime. -/
abbrev Base := ℝ × X 4

/-- Region for both regular and conormal estimates; see file header. -/
structure Band where
  core : ℋ (Set Base)
  ext : ℋ (Set Base)
  low : ℋ (Set Base)
  rad : ℋ (Base → ℝ)
  /-- Derivative costs in tail power per spacetime index. -/
  wt : Fin 4 → ℝ

/-- Diagonal embedding (launch s = current time). -/
def start (x : X 4) : Base := (x 0, x)

namespace Band

variable (B : Band)

def diag [Cur] := start ⁻¹' B.core
def tail [Cur] := B.core \ B.low

structure Valid : Prop where
  core : Ev (IsOpen B.core)
  ext : Ev (IsOpen B.ext)
  low : Ev (IsOpen B.low)
  sub : Ev (B.core ⊆ B.ext)
  rad : Ev (∀ y ∈ B.tail, B.rad y ∈ Ioc 0 1)
  wt (j : Fin 4) : B.wt j ∈ Icc 0 1

def costs [Cur] (y : Base) : Unit ⊕ Fin 4 → ℝ
| .inl _ => 1
| .inr j => B.rad y ^ (- B.wt j)

section Raw

variable (G : Gauge) (ε : ℋ ℝ)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Tail (m : ℝ) (f : ℋ (Base → E)) : Prop :=
  ∀ y : ℋ Base, Ev (y ∈ B.tail) →
    G.Sym ⊤ f y (B.costs y) (ε * B.rad y ^ m)

def Regular (f : ℋ (Base → E)) : Prop :=
  ∀ y : ℋ Base, Ev (y ∈ B.ext) →
    G.Sym ⊤ f y 1 ε

/-- Regular extension to `ext`, plus on `core` a remainder zero on `low`
and conormal of order `m` elsewhere (on the `tail`). -/
def Split (m : ℝ) (f : ℋ (Base → E)) : Prop :=
  ∃ g : ℋ (Base → E), B.Regular G ε g ∧ Ev (EqOn f g (B.core ∩ B.low)) ∧
      B.Tail G ε m (f-g)

def Data (a : ℋ (X 4 → E)) : Prop :=
  ∀ x : ℋ (X 4), Ev (x ∈ B.diag) → G.Sym ⊤ a x 1 ε

end Raw

/-!
Phase and amplitude corrections solve transport at source order m−1 gaining
one conormal power (for m chosen well below V's roughness m). This gain concerns
the splitting order; the regular part stays regular. `dark` imposes a support
condition, used for amplitude corrections.
-/

def drift {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Base → X 4) (h : Base → E →L[ℝ] E) (u : Base → E) (y : Base) : E :=
  (∑ j : Fin 4, b y j • pd (.inr j) u y) + h y (u y)

/-- Solvability with conormal gain and conditional tube support. -/
def Transport (G : Gauge) (m : ℝ) (b : ℋ (Base → X 4)) (dark : ℋ (Set Base)) : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (ε : ℋ ℝ) (h : ℋ (Base → E →L[ℝ] E))
    (f : ℋ (Base → E)) (a : ℋ (X 4 → E)),
    B.Split ordinary 1 (m-1) h →
    B.Split G ε (m-1) f →
    B.Data G ε a →
    Ev (EqOn a 0 (B.diag ∩ start ⁻¹' dark)) →
    ∃ u : ℋ (Base → E), B.Split G ε m u ∧
      Ev (EqOn (drift b h u) f B.core) ∧
      Ev (EqOn (u ∘ start) a B.diag) ∧
      (Ev (EqOn f 0 (B.core ∩ dark)) → Ev (EqOn u 0 (B.core ∩ dark)))

end Band

/-! ## For launch estimates

`Book` fixes parameters for a launch, such as the carrier `K`
and the still region where there is no circle dependence.
See `Score` (inputs) and `Ink` (profile calculus).
-/

/-- Transport region with carrier, conormal reference level and still region. -/
structure Book extends Band where
  K : Scale
  level : ℝ
  high : 100 ≤ level
  valid : toBand.Valid
  still : ℋ (Set Base)
  open_still : Ev (IsOpen still)

namespace Book
variable (B : Book)

abbrev G := B.K.g

/-- Size corresponding to carrier order `p`. -/
def ε (p : ℝ) [Cur] := B.K.val ^ (-p)

/-- No radius costs (or gains). -/
def Flat : Prop := Ev (∀ y ∈ B.tail, B.rad y = 1)

end Book

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned
