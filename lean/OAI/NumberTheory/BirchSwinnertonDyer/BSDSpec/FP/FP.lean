module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Rat.Floor
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# A polynomial-time function algebra

`OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP.F f`: our specification of deterministic bit computation
in polynomial time. An explicit grammar. **ℕ is unary**, ℤ binary.
Time is measured in the total bit length of the encoded input.
To interpret `F` on multitape Turing machines, induct on its grammar.
For example, in `recur` the unary step count and the bound on each
inserted integer bound the size of every intermediate list by
a polynomial in the input length. Iterating the step machine
therefore takes polynomial time. The machine
interpretation is informal.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP
open scoped Classical

/-- Encodings of data types. `copy`: encode via the supplied equivalence.
Different codes on the same type can be computationally inequivalent.
In reading a statement involving `F`, check code instances on the input
and output types! -/
class inductive Code : Type → Type 1 where
  | nat : Code ℕ  -- unary
  | int : Code ℤ  -- binary
  | rat : Code ℚ  -- reduced fraction
  | prop : Code Prop  -- bit
  | pair {α β} : Code α → Code β → Code (α × β)
  | list {α} : Code α → Code (List α)
  | copyFrom {α β} : Code β → (α ≃ β) → Code α

attribute [instance] Code.nat Code.int Code.rat Code.prop

instance {α β} [a : Code α] [b : Code β] : Code (α × β) := .pair a b

instance {α} [a : Code α] : Code (List α) := .list a

abbrev Code.copy {α β} [b : Code β] (e : α ≃ β) : Code α := .copyFrom b e

/-- Gaussian rationals, `⟨x,y⟩` for `x + y*I`. -/
abbrev Gauss := QuadraticAlgebra ℚ (-1) 0

instance : Code Gauss := .copy (QuadraticAlgebra.equivProd _ _)

def embed : Gauss →+* ℂ :=
  (QuadraticAlgebra.lift ⟨Complex.I, by simp⟩).toRingHom

/-- Bounded recursion. Prepend results clipped to ±b; b binary.
The step may read the whole history. -/
def tape {α : Type} (step : α × List ℤ → ℤ) (x : α) (b : ℤ) : ℕ → List ℤ
  | 0 => []
  | n+1 =>
    let h := tape step x b n
    max (-b) (min b (step (x, h))) :: h

/-- Polynomial-time functions (by a specific grammar).

Every operation is total. Nats are unary, integers binary, rationals
reduced. Unary inputs can thus also serve as budgets. In `enumerate`, `recur` and
`characteristic`, the premise requires **one** polynomial-time function
on joint inputs.
-/
inductive F : {α β : Type} → [Code α] → [Code β] → (α → β) → Prop where
  -- wiring
  | ident {α} [Code α] : F (fun x : α => x)
  | const {α β} [Code α] [Code β] (b : β) : F (fun _ : α => b)
  | comp {α β γ} [Code α] [Code β] [Code γ] {f : β → γ} {g : α → β} :
      F f → F g → F (fun x => f (g x))
  | pair {α β γ} [Code α] [Code β] [Code γ] {f : α → β} {g : α → γ} :
      F f → F g → F (fun x => (f x, g x))
  | first {α β} [Code α] [Code β] : F (fun x : α × β => x.1)
  | second {α β} [Code α] [Code β] : F (fun x : α × β => x.2)
  | equal {α} [Code α] : F (fun x : α × α => x.1 = x.2)
  | select {α} [Code α] : F (fun x : Prop × α × α => if x.1 then x.2.1 else x.2.2)
  | copy {α β} [b : Code β] (e : α ≃ β) : @F α β (.copy e) b e
  | uncopy {α β} [b : Code β] (e : α ≃ β) : @F β α b (.copy e) e.symm
  -- lists
  | push {α} [Code α] : F (fun x : α × List α => x.1 :: x.2)
  | len {α} [Code α] : F (fun l : List α => l.length)
  | read {α} [Code α] : F (fun x : List α × ℕ × α => x.1[x.2.1]?.getD x.2.2)
  | join {α} [Code α] : F (fun x : List (List α) => x.flatten)
  | enumerate {α β} [Code α] [Code β] {f : α × ℕ → β} :
      F f → F (fun x : α × ℕ => (List.range x.2).map fun i => f (x.1, i))
  -- arithmetic
  | addN : F (fun x : ℕ × ℕ => x.1 + x.2)
  | mulN : F (fun x : ℕ × ℕ => x.1 * x.2)
  | castN : F (fun x : ℕ => (x : ℤ))
  | capN : F (fun x : ℕ × ℤ => min x.1 x.2.toNat)
  | sizeZ : F (fun x : ℤ => x.natAbs.log2)
  | castZ : F (fun x : ℤ => (x : ℚ))
  | numQ : F (fun x : ℚ => x.num)
  | denQ : F (fun x : ℚ => (x.den : ℤ))
  | floorQ : F (fun x : ℚ => ⌊x⌋)
  | sumQ : F (fun l : List ℚ => l.sum)
  | invQ : F (fun x : ℚ => x⁻¹)
  | prodG : F (fun l : List Gauss => l.prod)
  -- linear algebra
  | characteristic {α} [Code α] {entry : α × ℕ × ℕ → Gauss} :
      F entry → F (fun x : α × ℕ × ℕ =>
        let M : Matrix (Fin x.2.1) (Fin x.2.1) Gauss :=
          Matrix.of fun i j => entry (x.1, i.val, j.val)
        M.charpoly.coeff x.2.2)
  -- bounded recursion
  | recur {α} [Code α] {step : α × List ℤ → ℤ} :
      F step → F (fun x : α × ℤ × ℕ => tape step x.1 x.2.1 x.2.2)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP
