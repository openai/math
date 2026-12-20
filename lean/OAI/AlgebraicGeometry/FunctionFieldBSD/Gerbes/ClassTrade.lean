module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.ClassMeasures

/-!
# Abstract factor trades

A trade on a surface replaces a twisted factor within any balanced
context, shifting its regularity bound by a fixed amount and changing
its Euler characteristic by a rule described by a neutral bonus factor.
Trades tensor: one can do independent factor replacements.
-/

@[expose] public section

open CategoryTheory OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry.Scheme.TC

variable {X : Scheme.{0}} {k : Type} [Field k]

structure Trade (π : X ⟶ Sp k) (L : X.Line) (c : ℤ)
    (g : X.Gerb) (A B D : X.TC) : Prop where
  pre : A.Charge g
  post : B.Charge g
  bonus : D.Neutral
  bound {U : X.TC} {b : ℤ} : U.Charge g⁻¹ →
    (U * A).Bound L b → (U * B).Bound L (b+c)
  euler {U : X.TC} : U.Charge g⁻¹ →
    (U * B).euler π = (U * A * D).euler π

namespace Trade

variable {π : X ⟶ Sp k} {L : X.Line} {c c' : ℤ}
    {g g' : X.Gerb} {A A' B B' D D' : X.TC}

lemma mono (h : Trade π L c g A B D) (le : c ≤ c') :
    Trade π L c' g A B D :=
  ⟨h.pre,h.post,h.bonus,fun hu bd => (h.bound hu bd).mono (by omega),h.euler⟩

lemma mul (h : Trade π L c g A B D) (h' : Trade π L c' g' A' B' D') :
    Trade π L (c+c') (g*g') (A*A') (B*B') (D*D') := by
  have left : (g*g')⁻¹*g' = g⁻¹ := by rw [mul_inv,inv_mul_cancel_right]
  have right : (g*g')⁻¹*g = g'⁻¹ := by rw [mul_inv_rev,inv_mul_cancel_right]
  refine ⟨h.pre.mul h'.pre,h.post.mul h'.post,h.bonus.mul h'.bonus,?_,?_⟩
  · intro U b hu bd
    rw [← mul_assoc,← add_assoc]
    refine h'.bound (right ▸ hu.mul h.post) ?_
    rw [mul_right_comm]
    refine h.bound (left ▸ hu.mul h'.pre) ?_
    rw [mul_right_comm,mul_assoc]
    exact bd
  · intro U hu
    rw [← mul_assoc,h'.euler (right ▸ hu.mul h.post)]
    rw [mul_right_comm U B, mul_right_comm _ B,
        h.euler ((show (U*A').Charge g⁻¹ from left ▸ hu.mul h'.pre).mul_neutral h'.bonus)]
    congr 1
    ac_rfl

lemma one : Trade π L 0 1 1 1 1 :=
  ⟨neutral_one,neutral_one,neutral_one,fun _ h => h.mono (by omega),fun _ => by rw [mul_one,mul_one]⟩

lemma prod {ι : Type*} (s : Finset ι) {A B D : ι → X.TC} {g : ι → X.Gerb}
    (h : ∀ i, Trade π L c (g i) (A i) (B i) (D i)) :
    Trade π L (s.card*c) (∏ i ∈ s, g i)
      (∏ i ∈ s, A i) (∏ i ∈ s, B i) (∏ i ∈ s, D i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul, Finset.prod_empty]
    exact one
  | @insert i s hi ih =>
    simp only [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, Finset.prod_insert hi]
    rw [add_mul, one_mul, add_comm]
    exact (h i).mul ih

end Trade
end AlgebraicGeometry.Scheme.TC
