module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Masks
public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Mathlib.CategoryTheory.Abelian.Subobject

/-!
# Length, and index and energy of a coloring
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb

open scoped Classical

open CategoryTheory Limits

variable {C : Type*} [Category* C] [Abelian C]

def gap (l : C → ℝ) {X : C} (S T : Subobject X) : ℝ :=
  l (S ⊔ T : Subobject X) - l (S ⊓ T : Subobject X)

/-- Faithful real length with complete gap on subobjects. -/
structure GoodLength (l : C → ℝ) : Prop where
  nonneg (X) : 0 ≤ l X
  faithful (X) : l X = 0 ↔ IsZero X
  iso {X Y} : (X ≅ Y) → l X = l Y
  additive {S : ShortComplex C} : S.ShortExact → l S.X₂ = l S.X₁ + l S.X₃
  complete {X} (s : ℕ → Subobject X) :
    (∀ ε : ℝ, 0 < ε → ∃ N, ∀ i j, N ≤ i → N ≤ j → gap l (s i) (s j) < ε) →
    ∃ t, ∀ ε : ℝ, 0 < ε → ∃ N, ∀ i, N ≤ i → gap l (s i) t < ε

attribute [local instance] Abelian.hasFiniteBiproducts

def matrixRank (l : C → ℝ) {X : C}
    {I J : Type} [Finite I] [Finite J] (m : Matrix J I (End X)) : ℝ :=
  l (imageSubobject (biproduct.matrix (f := fun _ : I => X) (g := fun _ : J => X)
    (fun i j => m j i)))

namespace Paint

variable {X : C} [Calculus (End X)] {G : Grid (End X)} {P : G.Pair} {r : ℝ}
  {U : Slot P r} {p : Nat.Primes}

/-- Restrict to branches on a window `[a,b)` of total exponents (`a ≤ b`),
at default representatives. Matrix clipped to cells S. -/
def window (D : Paint p U) (a b : ℝ) (S : Finset (Bool → ℤ)) :
    Matrix (ZMod p × S) S (End X) :=
  let cut := P.high a - P.high b
  let out (i : ZMod p) := cut * (D.slot i).rep * (cut * P.strip false 0 r)
  fun im n => (out im.1).entry im.2 n

end Paint

def density (l : C → ℝ) {X : C} {G : Grid (End X)} (P : G.Pair) : ℝ :=
  l X / ((P.track false).scale * (P.track true).scale)

def energy (l : C → ℝ) (p : Nat.Primes) {X : C} {G : Grid (End X)}
    (P : G.Pair) (r B : ℝ) : ℝ :=
  density l P * B * (r / (p : ℝ)) ^ 2 * ((p : ℕ).choose 2)

namespace Paint

variable {X : C} [Calculus (End X)] {G : Grid (End X)} {P : G.Pair} {r : ℝ}
  {U : Slot P r} {p : Nat.Primes}

/-- Index computed on a finite window of height `B*r` (loss bound of the splitting).
Total target length minus rank of restriction.
Take the sup over finite S; a maximum in our setting since representatives in the
window are bounded. -/
def index (l : C → ℝ) (D : Paint p U) (B t : ℝ) : ℝ :=
  density l P * r * (B * r) - ⨆ S, matrixRank l (D.window t (t + B * r) S)

def Strong (l : C → ℝ) (D : Paint p U) (B : ℝ) : Prop :=
  ∀ t, energy l p P r B ≤ D.index l B t

/-- The mask loses only `B*r/p`.
If the energy lower bound holds, have equality and explicit expansion
in powers of the mask on a prescribed strip.

In more detail, let nᵢ be the operator strip → slot, mask to power i
(default slot representative at output).
The `coeff` are the inverse components:
slot → strip (applied after projecting to the slot).
Together these statements and loss bounds give unique expansion with
both directions of the filtration rule. -/
def Primitive (l : C → ℝ) (D : Paint p U) (B : ℝ) : Prop :=
  let h := r / (p : ℝ)
  Loss P D.mask (B * h) ∧
  (D.Strong l B →
    (∀ t, D.index l B t = energy l p P r B) ∧
    (∀ (leaf : Bool) (a : ℝ),
      let strip := P.strip leaf a (a + h)
      let n := fun i : Fin (p : ℕ) => (D.mask ^ i.val) * U.rep * strip
      ∃ coeff : Fin (p : ℕ) → LM Bool (End X),
        (∀ i, P.Supported (coeff i)) ∧
        (∀ i, strip * coeff i * U.rep = coeff i) ∧
        (∀ i j, coeff i * n j = if i = j then strip else 0) ∧
        (∑ i, n i * coeff i) = U.rep ∧
        (∀ i, Loss P (coeff i) (-((i.val : ℝ) * B * h)))))

end Paint

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
