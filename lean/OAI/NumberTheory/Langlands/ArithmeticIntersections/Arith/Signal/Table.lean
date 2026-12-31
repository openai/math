module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Signal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormComponent
public import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.Term

/-!
# Stable pole and α interface
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Signal

@[expose] public section

open Langlands Langlands.ArithmeticIntersections Langlands.ArithmeticIntersections Langlands.FundamentalCurve Langlands.FundamentalCurve Forms Trop CategoryTheory Filter Topology
open scoped Ac

variable {R : Arith} {k : Type} [Field k] {s : k →+* R.k} {A : CommAlgCat.{0} k}

/-- Unnormalised cost. Use with finiteness of the pole. -/
def fee {X : R.Bundle} (u : Mor X.gen X.gen) (L : X.Chart) : ℝ :=
  (L.val.pole L.val u).toReal

def LimitFee {X : R.Bundle} (u : Mor X.gen X.gen) (c : ℝ) : Prop :=
  ∀ L : X.Chart, Tendsto (fun n : ℕ => fee (u ^ n) L / n) atTop (𝓝 c)

/-- Reflects units as an action on the generic. -/
def Inversive (x : Signal s A) : Prop :=
  ∀ b, IsUnit (x.act b) → IsUnit b

/-- Stable unit-pencil prices. Convention: α divided by rank. -/
def Market (x : Signal s A) (a : Price k A) : Prop :=
  ∀ u : Aˣ, LimitFee (X := x.carrier) (x.hom u) (x.rank * a (pair k u.val))

/-- `X L ≤ M` -/
def Integral (x : Signal s A) (X : System k A) (L M : x.carrier.Chart) : Prop :=
  ∀ b ∈ X.sub, L.val.Integral M.val (x.hom b)

structure Gains (x : Signal s A) (a : Price k A) : Prop where
  many : ManyUnits k A
  image (X L) : ∃ M, x.Integral X L M ∧ ∀ N, x.Integral X L N → M ≤ N
  bound {X L M} : x.Integral X L M → x.rank * a X.term ≤ M.val.deg - L.val.deg
  catchPrice (X : System k A) (u : Aˣ) (hu : u.val ∈ X.sub) :
    ∃ v : Aˣ, (u * v).val ∈ X.sub ∧ a X.term = a (pair k v.val)

/-- Stable pole claims. -/
structure Exchange (s : k →+* R.k) : Prop where
  finite {X : R.Bundle} {u : Mor X.gen X.gen} (hr : X.Rat X u) (L : X.Chart) :
    L.val.pole L.val u < ⊤
  minimum {X : R.Bundle} (hx : 0 < X.rank) {ι : Type} [Fintype ι]
    (u : ι → Mor X.gen X.gen) (hr : ∀ i, X.Rat X (u i)) (hi : ∀ i, (u i).IsIso)
    (hc : ∀ i j, u i ≫ₐ u j = u j ≫ₐ u i) :
    ∃ c : ι → ℝ,
      (∀ i, LimitFee (X := X) (u i) (c i)) ∧
      (∀ i (L : X.Chart), c i ≤ fee (u i) L) ∧
      ∀ ε : ℝ, 0 < ε → ∃ L : X.Chart, ∀ i, fee (u i) L < c i + ε
  enlarge {A : CommAlgCat.{0} k} {x : Signal s A} (hx : x.Good) :
    ∃ (B : CommAlgCat.{0} k) (y : Signal s B) (f : A ⟶ B),
      y.comp f = x ∧ y.Good ∧ Function.Injective y.act ∧ y.Inversive ∧
      ∀ b : B, ∃ c d : A, IsUnit (f d) ∧ b * f d = f c
  alpha {A : CommAlgCat.{0} k} {x : Signal s A} (hx : x.Good) (hi : x.Inversive) : ∃! a, x.Market a
  gain {A : CommAlgCat.{0} k} {x : Signal s A} (hx : x.Good) (hi : x.Inversive)
    {a} (ha : x.Market a) : Gains x a

/-- Computing q from these prices: enlarge, then price. -/
structure Table (s : k →+* R.k) [Points k] : Prop where
  along {A B : CommAlgCat.{0} k} {x : Signal s B} (hx : x.Good) (f : A ⟶ B) (p : Phi A) :
    (x.comp f).q p = x.q (Phi.map f p)
  read {A : CommAlgCat.{0} k} {x : Signal s A} (hx : x.Good) (hi : x.Inversive)
    {a} (ha : x.Market a) (p : Phi A) :
    x.q p = a.q p
  tensor {A B : CommAlgCat.{0} k} {x : Signal s A} {y : Signal s B} :
    x.Good → y.Good → (x.tensor y).Good

end
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Signal
