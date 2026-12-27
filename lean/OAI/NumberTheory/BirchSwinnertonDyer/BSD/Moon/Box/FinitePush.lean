module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Permutation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.HCohom
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.ThinH

/-!
# Lisse and finite étale push
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Moon.Box

variable {X Y : Land} {f : Y ⟶ X} {A : Box X} {B : Box Y}

theorem Cart.lisse {u : pull f A ⟶ B} (k : Cart f u)
    (hf : Et f) (h : FinMap f) (b : B.Lisse) : A.Lisse :=
  lisse_iff.mpr ((k.hmap_thin h.thin).lives hf h (lisse_iff.mp b))

theorem Lisse.R (b : B.Lisse) (hf : Et f) (h : FinMap f) : (R f B).Lisse :=
  (cartR f B).lisse hf h b

theorem Lisse.push (b : B.Lisse) (hf : Et f) (h : FinMap f) : (push f B).Lisse :=
  (cart_revPush h.thin B).lisse hf h b

end BSD.Moon.Box

end OAI.NumberTheory.BirchSwinnertonDyer
