module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TreeWire.Wide
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dress.Res
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TreeWirePlay

/-!
# Reading after restriction
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat

open _root_.CategoryTheory CategoryTheory Log

namespace TreeWire

variable {C : Context} (X : TreeWire C)

lemma inc_res {a b} (ha : X.High a) (ab : a ≤ b) :
    X.wide.inc ha ab = (X.dressE a).res (X.dressE b) := by
  exact X.inc_eq ha ab

lemma tr_res (v) {k l k' l'} (hk : k' ≤ k) (hl : l' ≤ l) :
    (X.wide.band v).tr hk hl = (X.dressB v k l).res (X.dressB v k' l') := by
  exact X.tr_eq v hk hl

variable {X} in
@[reassoc]
lemma Valid.res_triangle {D : Dress C}
    (hx : X.Valid) (hd : D.Valid)
    (v) {k} (l) {a} (ha : X.High a) (hk : k ≤ -a v)
    (hE : D.cell.Refines (X.dressE a).cell) (hB : D.cell.Refines (X.dressB v k l).cell) :
    D.res (X.dressE a) ≫ X.wide.read v l ha hk =
      D.res (X.dressB v k l) := by
  exact hx.triangle_aux hd v l ha hk hE hB

end TreeWire
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
