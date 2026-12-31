module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.LocalBudget
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Law
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Bundle.Slots
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Polynomial
import Mathlib.RingTheory.TensorProduct.Basic

/-!
Templates for vertical price interpolation (Paper 1, Measurements §44
and Literal §64).

A template licenses polynomial gates over each of a family of letter
assignments, taking values in a literal probe calculus over a fixed frame.
The data includes linear "extraction" maps on polynomials. All the gate
logic **below** this interface (oscillator kits and pricing comparisons
producing the estimates) is independent of analytic interpolation **above**.

`Reserve` axiomatizes such licenses. `Reserve.Testable` expresses approximation
of probe families by such templates, robust in any background, with prescribed
parameter dependence.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template

open OC Literal Oscillator Filter

section Polynomial

variable {R X Y : Type} [CommSemiring R]

open scoped TensorProduct
open MvPolynomial

/-- Product of linear tests, on polynomials in two sets of variables. -/
@[no_expose]
def pairLinear (a : MvPolynomial X R →ₗ[R] R) (b : MvPolynomial Y R →ₗ[R] R) :
    MvPolynomial (X ⊕ Y) R →ₗ[R] R :=
  let E : MvPolynomial (X ⊕ Y) R →ₐ[R] (MvPolynomial X R ⊗[R] MvPolynomial Y R) :=
    aeval (Sum.elim (Algebra.TensorProduct.includeLeft (S := R) ∘ MvPolynomial.X)
      (Algebra.TensorProduct.includeRight ∘ MvPolynomial.X))
  (TensorProduct.lid R R).toLinearMap ∘ₗ TensorProduct.map a b ∘ₗ E.toLinearMap

theorem pairLinear_apply (a : MvPolynomial X R →ₗ[R] R) (b : MvPolynomial Y R →ₗ[R] R)
    (P : MvPolynomial X R) (Q : MvPolynomial Y R) :
    pairLinear a b (rename Sum.inl P * rename Sum.inr Q) = a P * b Q := by
  let E : MvPolynomial (X ⊕ Y) R →ₐ[R] (MvPolynomial X R ⊗[R] MvPolynomial Y R) :=
    aeval (Sum.elim (Algebra.TensorProduct.includeLeft (S := R) ∘ MvPolynomial.X)
      (Algebra.TensorProduct.includeRight ∘ MvPolynomial.X))
  have hl : E.comp (rename Sum.inl) = Algebra.TensorProduct.includeLeft := by
    ext; simp [E]
  have hr : E.comp (rename Sum.inr) = Algebra.TensorProduct.includeRight := by
    ext; simp [E]
  change TensorProduct.lid R R (TensorProduct.map a b (E _)) = _
  rw [map_mul, ← AlgHom.comp_apply, hl, ← AlgHom.comp_apply E, hr]
  simp

theorem sum_poly_induction {motive : MvPolynomial (X ⊕ Y) R → Prop}
    (p : MvPolynomial (X ⊕ Y) R)
    (pair : ∀ a b, motive (rename Sum.inl a * rename Sum.inr b))
    (add : ∀ a b, motive a → motive b → motive (a + b)) : motive p := by
  suffices ∀ a b, motive (p * rename Sum.inl a * rename Sum.inr b) by
    simpa only [map_one, mul_one] using this 1 1
  induction p using induction_on with
  | C c =>
    intro a b
    rw [← rename_C Sum.inl, ← map_mul]
    exact pair _ _
  | add a b ha hb =>
    intro x y
    rw [add_mul, add_mul]
    exact add _ _ (ha x y) (hb x y)
  | mul_X a t h =>
    intro x y
    cases t with
    | inl i =>
      rw [mul_assoc a, ← rename_X, ← map_mul]
      exact h _ _
    | inr i =>
      rw [mul_right_comm a]
      rw [mul_assoc (a * _), ← rename_X, ← map_mul]
      exact h _ _

end Polynomial

/-- A capped template extractor. In applications the `X` are fixed live
signals and the `Y` additional signals depending polynomially on `X`.
They have target grades given by the weights. -/
structure Cap (s : Scale) (p : ℕ) [Fact p.Prime] (N L : Type) where
  X : Type
  [finiteX : Finite X]
  Y : Type
  [finiteY : Finite Y]
  wX : X → ℝ
  wY : Y → ℝ
  input : Slots s
  output : Slots s
  tag : Tag N
  get : L → tag.Val → Block (Poly p X →ₗ[QpBar p] QpBar p)
    (.ofSlots input) (.ofSlots output)

attribute [instance] Cap.finiteX Cap.finiteY

variable {s : Scale} {p : ℕ} [Fact p.Prime] {N L M H : Type} {D : ProbeData.{1}}

namespace Cap

variable (c : Cap s p N L)

/-- Gate variables and their weights. -/
abbrev Var := c.X ⊕ c.Y

def weight : c.Var → ℝ := Sum.elim c.wX c.wY

/-- Expressions realizing the additional signals. -/
abbrev Signal := c.Y → Poly p c.X

/-- Specialization. -/
def plug (z : c.Signal) : Poly p c.Var →ₐ[QpBar p] Poly p c.X :=
  MvPolynomial.aeval (Sum.elim MvPolynomial.X z)

/-- A polynomial schedule of signals, controlled by parameters with index type `H`.
Polynomial dependence expressed by one polynomial jointly in the X and H variables. -/
abbrev Program (H : Type) := c.Y → Poly p (c.X ⊕ H)

def run (g : c.Program H) (u : H → QpBar p) : c.Signal :=
  fun y => MvPolynomial.aeval (Sum.elim MvPolynomial.X (MvPolynomial.C ∘ u)) (g y)

abbrev pull (h : M → L) : Cap s p N M := { c with get := fun m => c.get (h m) }

abbrev pair (d : Cap s p N L) : Cap s p N L where
  X := c.X ⊕ d.X
  Y := c.Y ⊕ d.Y
  wX := Sum.elim c.wX d.wX
  wY := Sum.elim c.wY d.wY
  input := c.input.pair d.input
  output := c.output.pair d.output
  tag := c.tag ⊗ₜₛ d.tag
  get l t i b a :=
    pairLinear (c.get l t.1 i b.1 a.1) (d.get l t.2 i b.2 a.2)

def pairSignal (d : Cap s p N L) (z : c.Signal) (w : d.Signal) : (c.pair d).Signal :=
  Sum.elim (fun y => MvPolynomial.rename Sum.inl (z y))
    (fun y => MvPolynomial.rename Sum.inr (w y))

end Cap

/-- A packet of polynomial matrices forming a single gate at (0,0). -/
structure Deck (s : Scale) (p : ℕ) [Fact p.Prime] (V : Type) where
  Flag : Type
  [finite : Finite Flag]
  score : Flag → ℝ
  slots : Slots s
  val : Flag → Mat slots.wire.space slots.wire.space (Poly p V)

attribute [instance] Deck.finite

namespace Deck

variable {V : Type} (g : Deck s p V)

abbrev tag (N : Type) : Tag N :=
  .single (0, 0) g.score

def all (i : s.ι) : Set (Poly p V) := {x | ∃ t b a, x = g.val t i b a}

structure Legal (f : Frame s) (w : V → ℝ) : Prop where
  time : ∀ j, g.slots.time j = 0
  tame : Tame s g.all
  cost : ∀ ε > 0, ∀ᶠ i in s.U, ∀ t b a, Gauss w (g.val t i b a) ((g.score t - ε) * f.k i)

end Deck

namespace Cap

variable (c : Cap s p N L)

abbrev Pack := Deck s p c.Var

def extract (z : c.Signal) (g : c.Pack) :
    Entries (QpBar p) L
      (.ofSlots (c.input.pair g.slots))
      (.ofSlots (c.output.pair g.slots))
      (c.tag ⊗ₜₛ g.tag N) :=
  fun l t i b a => c.get l t.1 i b.1 a.1 (c.plug z (g.val t.2 i b.2 a.2))

def Valid (f : Frame s) (z : c.Signal) (g : c.Pack) : Prop :=
  Literal.Valid (localBudget f p) _ _ _ (c.extract z g)

def read [Finite L] (r : Reader s (QpBar p) N D) (z : c.Signal) (g : c.Pack) : Probe D L :=
  r.read _ _ _ (c.extract z g)

end Cap

/-- License to spend within the approved funding, after multiplying by a
fixed factor (`cash`). `accept c z cash fund`. -/
structure Reserve (f : Frame s) (r : Reader s (QpBar p) N D) where
  accept {L : Type} [Finite L] : (c : Cap s p N L) → c.Signal → Probe D L → Probe D L → Prop

namespace Reserve

variable {f : Frame s} {r : Reader s (QpBar p) N D} (R : Reserve f r)
  {α : Type} [Finite L]

/-- Across matched parameter values, licenses for a single template
and program, with funds uniformly bounded by `y`. -/
def Licensed (rel : H → α → QpBar p → Prop) (y : α → Probe D L)
    (c : Cap s p N L) (t : c.Program H) (cash : Probe D L) : Prop :=
  ∀ a u, (∀ j, rel j a (u j)) →
    ∃ fund ≤ y a, R.accept c (c.run t u) cash fund

/-- Probe accessible at `u` via a uniform license. -/
def Accessible (rel : H → α → QpBar p → Prop) (y : α → Probe D L)
    (u : H → QpBar p) (P : Probe D L) : Prop :=
  ∃ (c : Cap s p N L) (t : c.Program H) (cash : Probe D L) (g : c.Pack),
    R.Licensed rel y c t cash ∧ g.Legal f c.weight ∧ P = cash * c.read r (c.run t u) g

/-- Above the family `lo`, uniform licenses with funds at most `hi` suffice. -/
def Covers (rel : H → α → QpBar p → Prop) (lo hi : α → Probe D L) : Prop :=
  ∀ a u, (∀ j, rel j a (u j)) →
    lo a ≤ ⨆ P, ⨆ _ : R.Accessible rel hi u P, P

/-- Approximation by templates with uniform funding bounds. Parameter
observations come from the prescribed set `allow` of match relations. For
interpolation this will express scalar approximations to sharp inputs.
By uniform funding, a witness realizing accessibility can itself be
run with different parameter values. -/
def Testable (allow : Set (α → QpBar p → Prop)) (y : α → Probe D L) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (H : Type) (_ : Finite H) (rel : H → α → QpBar p → Prop),
      (∀ j, rel j ∈ allow) ∧
      R.Covers rel (fun a => (y a).shift (-↑ε)) (fun a => (y a).shift ε)

structure Law : Prop extends r.Law (localBudget f p) where
  license : ∀ {L} [Finite L] {c : Cap s p N L} {z cash fund},
    R.accept c z cash fund →
    ∀ {g : c.Pack}, g.Legal f c.weight →
      c.Valid f z g ∧ cash * c.read r z g ≤ fund
  pair : ∀ {L} [Finite L] {c d : Cap s p N L} {z w cash cash' fund fund'},
    R.accept c z cash fund → R.accept d w cash' fund' →
    R.accept (c.pair d) (c.pairSignal d z w) (cash * cash') (fund * fund')
  relabel : ∀ {L M} [Finite L] [Finite M] {c : Cap s p N L} {z cash fund},
    R.accept c z cash fund → ∀ (h : M → L),
    R.accept (c.pull h) z (cash.pull h) (fund.pull h)
  const : ∀ {α L} [Finite L] {allow : Set (α → QpBar p → Prop)} (P : Probe D L),
    R.Testable allow (fun _ => P)

end Reserve
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template
