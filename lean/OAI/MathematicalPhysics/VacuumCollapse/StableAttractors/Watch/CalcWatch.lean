module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

/-!
# Observing derivatives

P is an observation space (parameters; possibly including space variables);
`W : Watch P ι` packages the regularity order, point, costs etc. to test there.
The idea is to estimate spatial derivatives of a parameterized field `f q y`
in `y : E` from the point of view of a *moving observer*: the point `y = x q`
of evaluation also varies with `q : P`. That is, estimate parameter derivatives
after the substitution; a raw chain rule in `q` might miss delicate cancellations!
Toy example: `f q y = sin (y - a q)` with `a` moving fast, observed at `x q = a q`.

* `Jet`: Spatial derivatives obey symbol estimates after the substitution.
  Think of a (finite) spatial jet of symbols. No need to assume even regularity
  of the observer or joint regularity of the field. With a simple chain rule for fields composed in the spatial slot.
* `Stock`: Spatial derivatives free through a given order (all size-one symbols);
  additionally bounded at observation in the ordinary sense (so arguments to
  fixed smooth functions are more easily seen to be safe).
* `Step`, `Mobile`: counterparts without observation of order zero.
* `View`, `Clean`: the underlying notions of symbol.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Accelerate

/-- Observer data: just parameters for a symbol test. -/
structure Watch (P ι : Type) where
  G : Gauge
  k : ℕ∞
  p : ℋ P
  cost : ℋ (ι → ℝ)
  M : Mask ι := ⊤

namespace Watch

open Topology Filter

variable {P ι E α F : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  (W : Watch P ι)

/-- Observe a value. -/
abbrev View (u : ℋ (P → F)) (s : ℋ ℝ) : Prop :=
  W.G.Sym W.k u W.p W.cost s W.M

/-- Observe a value with tame (ordinary) bound. -/
structure Clean (u : ℋ (P → F)) : Prop where
  view : W.View u 1
  tame : ordinary.Dom (u W.p) 1

variable (n : ℕ) (f : ℋ (P → E → F)) (x : ℋ (P → E))

/-- Regularity needed to use chain rule etc as a germ in parameters. -/
def Reg : Prop := Ev (∀ᶠ q in 𝓝 W.p, CAt n (f q) (x q))

variable [Axes E α]

/-- Observe spatial derivatives through `n`, with size `s` and spatial costs `c`. -/
structure Jet (c : ℋ (α → ℝ)) (s : ℋ ℝ) : Prop where
  reg : W.Reg n f x
  view (w : List α) (_ : w.length ≤ n) :
    W.View (fun q ↦ pds w (f q) (x q)) (s * (w.map c).prod)

/-- Observe spatial derivatives, free and with tame values. -/
structure Stock : Prop where
  reg : W.Reg n f x
  clean (w : List α) (_ : w.length ≤ n) :
    W.Clean (fun q ↦ pds w (f q) (x q))

/-- Like Jet, omitting the value. -/
structure Step (c : ℋ (α → ℝ)) (s : ℋ ℝ) : Prop where
  reg : W.Reg n f x
  view (w : List α) (_ : w ≠ []) (_ : w.length ≤ n) :
    W.View (fun q ↦ pds w (f q) (x q)) (s * (w.map c).prod)

/-- Like Stock, omitting the value. -/
structure Mobile : Prop where
  reg : W.Reg n f x
  clean (w : List α) (_ : w ≠ []) (_ : w.length ≤ n) :
    W.Clean (fun q ↦ pds w (f q) (x q))

end Watch

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
