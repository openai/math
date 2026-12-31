module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Post

/-! # Comparing desks at yaw zero -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
open LatticeModifications PIT
open scoped Ac

variable {I D E ι κ : Type} {M : Machine I} [Zero E]
variable (S : Desk M D ι) (T : Desk M E κ)

structure Neighbors (p : Sheet M.N D) (t : Entry I E) : Prop where
  yaw : t.yaw = 0
  width : p.tag.width = t.width
  year : p.tag.year = t.year
  left : S.On p
  right : T.On ⟨p.box,t⟩

structure Zip where
  H : Heart
  L : AF S.read.heart.C H.C
  R : AF T.read.heart.C H.C
  scaleL : L.Scales 1
  scaleR : R.Scales 1
  iso {p t} : Neighbors S T p t →
    IsoA (R (T.read.obj ⟨p.box,t⟩)) (L (S.read.obj p))
  natural {p q t u} (hp : Neighbors S T p t) (hq : Neighbors S T q u) {f} :
    S.allow p q f → T.allow ⟨p.box,t⟩ ⟨q.box,u⟩ f →
    R.map (T.read.map ⟨p.box,t⟩ ⟨q.box,u⟩ f) ≫ₐ (iso hq).hom =
      (iso hp).hom ≫ₐ L.map (S.read.map p q f)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
