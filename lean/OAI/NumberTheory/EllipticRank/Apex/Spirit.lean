module
public import OAI.NumberTheory.EllipticRank.Apex.ACT.Hop
public import OAI.NumberTheory.EllipticRank.ANG.Projection
public import OAI.NumberTheory.EllipticRank.LEX.Price

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits DeskTheory
open ANG Wind

abbrev Dig := ZMod 2
abbrev Bits (k : ℕ) := ZMod (2 ^ k : ℕ)

variable {ι : Type} [Fintype ι]
variable {E : Studio ι} {k : ℕ}

/-- Gate per slot. -/
def Problem.slot (A : Problem ι) (f : A.X → E.Ω → Bits k)
    (g : A.Y → E.Ω → Dig) (z : A.Z) : E.Ω → Bits k :=
  ∑ᶠ x, ∑ᶠ y, if A.edge x y z
    then proj (A.sz z) (fun t => f x t * (g y t).val)
    else 0

namespace Drum

variable {R I : Type}

abbrev X (A : Problem ι) (R I : Type) (k : ℕ) := R → I → A.X → Bits k
abbrev Y (A : Problem ι) (R : Type) := R → A.Y → Dig
abbrev Z (A : Problem ι) (R I : Type) (k : ℕ) := R → I → A.Z → Bits k

/-- Gate with `R` shards and `I` horizontal repeats. -/
def output (A : Problem ι) (f : E.Ω → X A R I k) (g : E.Ω → Y A R) :
    E.Ω → Z A R I k :=
  fun t r i z => A.slot (fun x s => f s r i x) (fun y s => g s r y) z t

def xCap (E : Studio ι) (A : Problem ι) (R I : Type) (k : ℕ) : ℝ :=
  Nat.card R * Nat.card I * k * Real.log 2 * (∑ᶠ x, (A.sx x).mass) * (E.D / E.Z)

def yCap (E : Studio ι) (A : Problem ι) (R : Type) : ℝ :=
  Nat.card R * Real.log 2 * (∑ᶠ y, (A.sy y).mass) * (E.D / E.Z)

/-- Range narrowed for the last step (through the given values of `a,b`). -/
structure Ready (A : Problem ι) (k : ℕ) (a b M claim : ℝ) : Prop where
  cert : ACT.Activates A M claim ∨ Hop.Activates A M claim
  range : A.Range a b
  a_pos : 0 < a
  a_le : a ≤ b
  b_le : b ≤ 1/2
  narrow : (b-a)*(2*k) ≤ 1
  k_pos : 0 < k

/-- Output entropy lower bound before leakage. -/
def val (E : Studio ι) (R I : Type) (k : ℕ) (a b claim : ℝ) : ℝ :=
  (1 - (b-a)*(2*k)) * (Nat.card R * Nat.card I * k * claim) * (E.D / E.Z)

end Drum

open Drum

/-- Activation inequality to hold on the studios obtained from
the chosen pressure arena. -/
structure Spirit (E : Studio ι) : Prop where
  lower {A : Problem ι} {k : ℕ} {a b M claim : ℝ} {R I : Type} [Finite R] [Finite I]
    {τ : E.lex.Trace} {G : Exact E.Ω}
    {f : E.Ω → X A R I k} {g : E.Ω → Y A R} :
    Drum.Ready A k a b M claim →
    Nat.card I * k ≤ M →
    τ.Good G →
    τ.Live G f →
    τ.Live G g →
    (∀ r i x, Typed (A.sx x) (fun t => f t r i x)) →
    (∀ r y, Typed (A.sy y) (fun t => g t r y)) →
    Drum.val E R I k a b claim ≤ τ.H G (output A f g) +
      (2*k + 1/a) * (xCap E A R I k + yCap E A R - τ.H G (fun t => (f t, g t)))

end OAI.NumberTheory.EllipticRank.Apex
