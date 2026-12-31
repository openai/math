module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Lynx.Coat
public import OAI.NumberTheory.Langlands.BlochKato.Price.Room
public import OAI.NumberTheory.Langlands.Tensor.Law
import OAI.NumberTheory.Langlands.Tensor.Format.Legs

/-!
# From two-site plays to a licensing room

Interface for the price-phase step of P9 Lynx. Use the conflict criterion,
then amalgamation, to realize a catalyst room together with all scalar prices
in a single room. "Scalar" here refers to ordinary placed tensors, not to the
more general room coupons. Proof sketch: see `Whiskers.Derive`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Lynx

open Price
open Tensor

variable {X : Type}

/-- The room quotes the given price on all scalar tensors (in any compatible
encoding by frame marks). -/
def Quote (p : Tensor.Price X ℚ) (D : Room k (Set.univ : Set X)) : Prop :=
  ∀ {I : Type} [Fintype I] (F : Format X I) (m : I → Mark X),
    (∀ x i j, F.eqAt x i j ↔ m i x = m j x) → ∀ t : I → ℚ,
      D.h (∑ i, ofQ (t i) • D.toPre.mark (m i)) = wexp (p.eval F t)

/-- No play increases price. A play converts input `(r, g)` to output `(t, f)`
by gates at x and y acting on the catalyst coupon, contracting away one
input index at each of x and y. -/
def Play (p : Tensor.Price X ℚ) {s : Set X} (H : Room k s) (x y : s) : Prop :=
  ∀ {I U V : Type} [Finite I] [Fintype U] [Fintype V]
    (F : Format X I) (t : I → ℚ) (r : I × U × V → ℚ)
    (b : U → (H.S x).R) (a : V → (H.S y).R) (g f : H.V),
    (∀ i, ofQ (t i) • f = ∑ u, ∑ v, ofQ (r (i, u, v)) • H.act x (b u) (H.act y (a v) g)) →
    wexp (p.eval F t) * H.h f ≤
      wexp (p.eval (F.prod ((Format.single x.val).prod (.single y.val))) r) * H.h g

def WhiskersAPI : Prop :=
  ∀ {X : Type} (p : Tensor.Price X ℚ), p.Law .trivial →
    ∀ {s : Set X} (H : Room k s) (x y : s),
    x ≠ y → (∀ i : s, i = x ∨ i = y) → Play p H x y →
      ∃ D, Nonempty (H.Hom D) ∧ Quote p D

namespace Quote

open scoped Classical

variable {I : Type} [Finite I] (F : Format X I)

private def slot (x : X) : F.Key x ↪ ℕ :=
  ⟨_, (exists_injective_nat _).choose_spec⟩

/-- One compatible encoding, blank off the format support. -/
@[no_expose] def marks (i : I) : Mark X :=
  Finsupp.onFinset F.support (fun x => if x ∈ F.support then slot F x (F.key x i) else 0)
    (fun _ h => not_not.mp fun g => h (ite_eq_right g))

lemma marks_out {x} (h : x ∉ F.support) (i) : marks F i x = 0 := ite_eq_right h

lemma marks_eqAt (x i j) : F.eqAt x i j ↔ marks F i x = marks F j x := by
  by_cases hx : x ∈ F.support
  · simp [marks, hx]
  · simp [marks_out F hx, F.on_support hx]

end Quote

end OAI.NumberTheory.Langlands.BlochKato.TP.Lynx
