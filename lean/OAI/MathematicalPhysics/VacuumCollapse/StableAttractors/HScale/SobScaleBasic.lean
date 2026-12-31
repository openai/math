module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Basic

/-!
# Retracts of weighted ℓ² scales

This is an interface for families of Hilbert spaces indexed by a
regularity order `s : ℝ`. Model example: Sobolev spaces on a torus,
in Fourier coordinates. A common *ambient* type `E` holds data, even
data which belongs to none of the spaces (e.g. arbitrary complex
sequences).

`S : HScale E` models such a family as a retract at all levels
simultaneously of the standard weighted ℓ² scale. `S.read` and
`S.write` are the coordinate embedding and the retraction; on the
coordinate side the projection is thus `S.read ∘ S.write` (on
sequences of some order). This model also includes domain restriction
and support spaces as in [V] A3.1.

API:

* `S.Has s x` membership; `S.Bd s x r` membership and norm ≤ r
  (implies `0 ≤ r`).
* `S.norm s x` (intended for `S.Has s x`). `S.Space s` bundled Hilbert space.
* `S.Reg x` some order, `S.Fast x` all orders.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

open scoped ComplexConjugate
set_option autoImplicit false

namespace HScale

variable {I : Type}

/-- Bound in a weighted sequence space (finite-sums characterization). -/
structure Sq (w : I → ℝ) (s : ℝ) (a : I → ℂ) (r : ℝ) : Prop where
  nonneg : 0 ≤ r
  /-- The ℓ² norm with weights `w ^ s` is at most `r`, testing finite subsets. -/
  sums (F : Finset I) : ∑ i ∈ F, (w i ^ s * ‖a i‖)^2 ≤ r^2

/-- Sequences of some order. -/
def Moderate (w : I → ℝ) (a : I → ℂ) : Prop := ∃ s r, Sq w s a r

end HScale

open HScale

/-- A retracted Hilbert scale. See module doc. -/
structure HScale (E : Type) [AddCommGroup E] [Module ℂ E] where
  Idx : Type
  countable : Countable Idx
  w : Idx → ℝ
  one_le (i : Idx) : 1 ≤ w i
  /-- The fixed coordinate embedding. -/
  read : E → (Idx → ℂ)
  /-- Validity predicate (only specified on data with moderate coordinates). -/
  ok : E → Prop
  /-- Synthesis (behavior specified only on sequences of some order). -/
  write : (Idx → ℂ) → E
  read_injective : Function.Injective read
  read_add (x y : E) : read (x+y) = read x + read y
  read_smul (z : ℂ) (x : E) : read (z • x) = z • read x
  write_add {a b} : Moderate w a → Moderate w b → write (a+b) = write a + write b
  write_smul (z : ℂ) {a} : Moderate w a → write (z • a) = z • write a
  ok_write {a} : Moderate w a → ok (write a)
  write_read {x} : ok x → Moderate w (read x) → write (read x) = x
  write_bdd (s : ℝ) : ∃ C, ∀ ⦃a r⦄, Sq w s a r → Sq w s (read (write a)) (C*r)
  /-- Conjugation (also on ambient data). -/
  bar : E → E
  flip : Idx → Idx
  flip_flip : Function.Involutive flip
  w_flip (i : Idx) : w (flip i) = w i
  read_bar (x : E) : read (bar x) = fun i => conj (read x (flip i))
  bar_write {a} : Moderate w a → bar (write a) = write (fun i => conj (a (flip i)))

namespace HScale

attribute [instance] countable

/-- Standard sequence scale, the unretracted case. -/
def seq {I : Type} [Countable I] (w : I → ℝ) (flip : I → I) (hw : ∀ i, 1 ≤ w i)
    (hf : Function.Involutive flip) (wf : ∀ i, w (flip i) = w i) :
    HScale (I → ℂ) where
  Idx := I
  countable := inferInstance
  w := w
  one_le := hw
  read := id
  ok := fun _ => True
  write := id
  read_injective := Function.injective_id
  read_add _ _ := rfl
  read_smul _ _ := rfl
  write_add _ _ := rfl
  write_smul _ _ _ := rfl
  ok_write _ := True.intro
  write_read _ _ := rfl
  write_bdd _ := ⟨1, fun _ r h => (one_mul r).symm ▸ h⟩
  bar x i := conj (x (flip i))
  flip := flip
  flip_flip := hf
  w_flip := wf
  read_bar _ := rfl
  bar_write _ := rfl

variable {E : Type} [AddCommGroup E] [Module ℂ E] (S : HScale E)

/-- Membership and norm bound. -/
structure Bd (s : ℝ) (x : E) (r : ℝ) : Prop extends Sq S.w s (S.read x) r where
  ok : S.ok x

/-- Membership. -/
def Has (s : ℝ) (x : E) : Prop := ∃ r, S.Bd s x r

/-- Membership at some order. -/
def Reg (x : E) : Prop := ∃ s, S.Has s x

/-- Membership at every order. -/
def Fast (x : E) : Prop := ∀ s, S.Has s x

/-- Norm (intended for `S.Has s x`). -/
def norm (s : ℝ) (x : E) : ℝ := √(∑' i, (S.w i ^ s * ‖S.read x i‖)^2)

/-- Condition ensuring compact inclusion (finite below each frequency). -/
def Proper : Prop := ∀ R, {i | S.w i ≤ R}.Finite

/-- Bundled space, a complex Hilbert space. -/
@[ext] structure Space (s : ℝ) where
  val : E
  property : S.Has s val

/-- Cut at frequency `R` and retract. -/
def cut (R : ℝ) (x : E) : E :=
  S.write (fun i => if S.w i ≤ R then S.read x i else 0)

end HScale

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
