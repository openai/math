module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Pricing.Full
public import OAI.NumberTheory.Langlands.WireSys.Emb.Emb
public import OAI.NumberTheory.Langlands.WireEdge
public import OAI.NumberTheory.Langlands.Degree.LovaszDefs

/-!
# The extension of prices

API, closure `.UpgradeClosure`, `upgradeAPI`.
This substitutes for SP 5.39 in supplying SP 5.29 (for Paper 1).

We work at the level of wire systems rather than tensor categories.
Given a pricing satisfying grid and label variation rules, we extend to
a full pricing. We only ask for increases in degree (but the differences
between labels remain exact).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize

open Elim
open scoped Ac

variable {C : Ac.{0}} [Tensor C] {S : Symbols C} {W : WireSys C}

/-- Initial pricing, with extra data: some neutral labels; Lipschitz
constants for label variations. -/
structure Initial (S : Symbols C) (W : WireSys C) where
  /-- The initial ("old") pricing. -/
  P : Pricing S W
  independent : W.Independent
  complete : W.Complete
  denseRat : P.DenseRat
  /-- Some neutral labels. -/
  N {A} : S.sym A → Prop
  N_neutral {A} {x : S.sym A} : N x → (P.degree x).Neutral
  N_exists (A : C) : ∃ x : S.sym A, N x
  N_tensor {A B} {x : S.sym A} {y : S.sym B} : N x → N y → N (S.tensor x y)
  total_unit : (P.degree (S.base (tUnit C))).total = 0
  total_tensor {A B} (x : S.sym A) (y : S.sym B) :
    (P.degree (S.tensor x y)).total =
      (P.degree x).total * W.mass B + W.mass A * (P.degree y).total
  /-- Grid rule: degree on a rational edge. -/
  edge {A B} (x : S.sym A) (y : S.sym B) {p p' : W.pred A} {q : W.pred B}
      (h : p ≤ p') (hp : P.Rational p) (hp' : P.Rational p') (hq : P.Rational q) :
    P.degree (S.tensor x y) (W.ten.edge p p' q) =
      ↑((W.mass B - rk q) * (P.degree x p).toReal + rk q * (P.degree x p').toReal +
        (rk p * (P.degree y).total + (rk p' - rk p) * (P.degree y q).toReal))
  /-- Constants for varying labels. -/
  K {A} : S.sym A → S.sym A → ℝ
  /-- Lipschitz constant of the difference of degrees, independent
  of the other tensor factor. -/
  lip {A B} (x : S.sym A) (y z : S.sym B) {p q : W.pred (A ⊗ₒ B)}
      (hp : P.Rational p) (hq : P.Rational q) :
    (P.degree (S.tensor x z) p).toReal - (P.degree (S.tensor x y) p).toReal ≤
      (P.degree (S.tensor x z) q).toReal - (P.degree (S.tensor x y) q).toReal +
        K y z * dist p q

/-- Extending the initial pricing: retain totals, degree lower bounds
and label differences; keep the neutral labels. -/
structure Improves (I : Initial S W) {V : WireSys C} [V.Complete] (Q : Pricing S V)
    (e : W.Emb V) : Prop where
  total {A} (x : S.sym A) : (Q.degree x).total = (I.P.degree x).total
  lower {A} (x : S.sym A) (p : W.pred A) : I.P.degree x p ≤ Q.degree x (e p)
  change {A} (x y : S.sym A) {p : W.pred A} (hp : I.P.Rational p) :
    (Q.degree y (e p)).toReal - (Q.degree x (e p)).toReal =
      (I.P.degree y p).toReal - (I.P.degree x p).toReal
  neutral {A} {x : S.sym A} : I.N x → (Q.degree x).Neutral

/-- Extending to a full pricing. -/
class UpgradeAPI : Prop where
  upgrade {C : Ac.{0}} [Tensor C] {S : Symbols C} {W : WireSys C} (I : Initial S W) :
    ∃ (V : WireSys C) (_ : V.Complete) (Q : Pricing S V) (e : W.Emb V),
      Improves I Q e ∧ Q.Full

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize
