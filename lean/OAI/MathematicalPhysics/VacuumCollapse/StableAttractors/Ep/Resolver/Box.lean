module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver.Ice
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver.ThirdPacketResolution

/-!
# The atomic response problem

For a box of normalized source terms, produce responses (under a
growth weight) by a *single pass* through a modified uncut construction.
This leaves a smaller residual in the box; iterate away the residual
and sum. At rate zero, the mixed variation of this construction supplies
a response to cross terms (again, iterate away its residual).

Here we define the atomic problem abstractly, and introduce the
concrete source box.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Price
open ER Fourth.I

variable [Epoch]

section

/-- Improvement in one step. -/
@[price_unfold] def gain : ℝ := 0.001 * a

abbrev Bounded (γ : ℋ ℝ) := (wedS 50 γ).Band root (2*p) (ι := IdS)

/-- Response x to y, at cost c with defect at most e. -/
structure Works (γ : ℋ ℝ) (c e : ℝ) (x y : ℋ XState) : Prop where
  bound : Bounded γ c x
  defect : Bounded γ e (nominal x - y)

variable (Box Atom : Mode → (ℋ ℝ) → (ℋ XState) → Prop)

/-- Interface between the construction and the iteration.

* `Box` contains the unit inputs scaled by `pay (-0.01)`; is itself bounded.
* For each boxed input a reply within class `Atom`, leaving a boxed
  defect scaled by `pay (-gain)`.
* At rate zero any two atoms support a mixed reply; here a larger
  defect budget `pay 0.011` suffices. -/
structure Atomic : Prop where
  narrow {y : ℋ XState} (h : Input 0 y) : Box .low 0 (pay (-0.01) • y)
  wide {γ : ℋ ℝ} {y : ℋ XState} (hγ : Weight γ) (h : Wide γ y) :
    Box .high γ (pay (-0.01) • y)
  bounded {m : Mode} {γ : ℋ ℝ} {y : ℋ XState} (hγ : Weight γ) (h : Box m γ y) :
    Bounded γ 1 y
  band {m : Mode} {γ : ℋ ℝ} {x : ℋ XState} (hγ : Weight γ) (hx : Atom m γ x) :
    Bounded γ 0.0001 x
  soft {x : ℋ XState} (hx : Atom .low 0 x) :
    ((wed 50 0).restrict Clear).Band 0 Region.interior.soft 0.0001 x.h
  solve {m : Mode} {γ : ℋ ℝ} {y : ℋ XState} (hγ : Weight γ) (h : Box m γ y) :
    ∃ x z : ℋ XState, Atom m γ x ∧ Box m γ z ∧
      Works γ 0.0001 (-200*theta) x (y - pay (-gain) • z)
  mixed {m n : Mode} {s t : ℋ XState} (hs : Atom m 0 s) (ht : Atom n 0 t) :
    ∃ x z : ℋ XState, Box .high 0 z ∧
      Works 0 0.001 (-200*theta) x (-crossState s t - pay 0.011 • z)

variable (P : (ℋ XState) → Prop)

/-- Finite sums and scaling down by the gain factor. -/
inductive Hull : (ℋ XState) → Prop where
  | basic {x : ℋ XState} : P x → Hull x
  | add {x y : ℋ XState} : Hull x → Hull y → Hull (x+y)
  | scale {x : ℋ XState} : Hull x → Hull (pay (-gain) • x)

/-- Rate-zero responses available for the mixed step: scaled-up hull of atoms. -/
def Served (m : Mode) (x : ℋ XState) : Prop :=
  ∃ v : ℋ XState, Hull (Atom m 0) v ∧ @x = fun [Cur] => pay 0.01 • v

end

/-! ## Normalized box -/

@[price_unfold] def slotSize : ℝ := -Epoch.tiny 49_000_000
@[price_unfold] def iceSize : ℝ := -0.02 * a

/-- Box inflated by `c` on the K-exponent scale; witness `f` for the ice part. -/
structure Sized (m : Mode) (γ : ℋ ℝ) (c : ℝ) (y : ℋ XState) (f : ℋ TenF) : Prop where
  ice : ∃ B : ℋ TenF, Ice m (rate γ (iceSize+c)) f B
  slot : Slot γ (slotSize+c) (y.h - f ∘ chartInv)
  jump : (streamV γ).Bd (-0.01+c) y.F
  scale : (streamV γ).Bd (-0.01+c) y.M

/-- Source box for iteration. -/
def Box (m : Mode) (γ : ℋ ℝ) (y : ℋ XState) : Prop :=
  ∃ f : ℋ TenF, Sized m γ 0 y f

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver
