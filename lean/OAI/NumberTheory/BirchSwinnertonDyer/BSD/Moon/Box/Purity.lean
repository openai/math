module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Prism
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.ChartCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.TensorTwist
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Wlt.Support

/-!
# Local purity
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box

open CategoryTheory

/-- Purity computation by ambidexterity for a closed immersion c of charts
over Y: let A be pulled back from a primary object on Y (ℓ invertible); j the complementary open.
Take W to be the fiber of A → Rj_* j^* A.
Then W is the push along c of the pull of A to the closed part,
twisted by (−1)[−2] (in relative codimension one). -/
public theorem purity {X Y Z U : Land} {f : X ⟶ Y} {c : Z ⟶ X} {j : U ⟶ X}
    {p : Nat.Primes} {d : ℕ}
    (v : Y.Inv p) (hf : Chart (d+1) f) (hc : Chart d (c ≫ f))
    (cl : Cl c) (op : Op j) (compl : Set.range c = (Set.range j)ᶜ)
    {G : Box Y} (g : Primary p G) {W : Box X} {u : W ⟶ pull f G} {t}
    (h : Triangle u (runit j (pull f G)) t) :
    ∃ e : W ⟶ R c (pull (c ≫ f) (twist v (-1) G)), Deg (-2) e ∧ IsIso e := by
  exact Wlt.pure v hf hc cl op compl g h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box
