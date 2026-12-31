module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Bright.Stock
public import OAI.NumberTheory.Langlands.DG.Brand.BrandAcross

/-!
# Reflecting Across in bright prices
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open CategoryTheory DG
open LatticeModifications

variable {A B C : DGCat.{0}} [Stable A] [Stable B] [Stable C]
variable {G : Graph} {J : Type} {m : Seal.Mode} {p : J → Price A.triCat}
  {q : J → Price B.triCat} {r : J → Price C.triCat} {v : G.Rep A.Obj} {k l : ℝ}

namespace Bright

open DG.Brand

variable {I : Type} {z : I → A.Obj}

lemma reflect (b : Bright p z) {F : Enh A B} (a : Speed p q 1 F)
    {U V : A.Obj} {u w} (x y) (l : Fits u (z x) U) (t : Fits w (z y) V)
    {f : z x ⟶ z y} {g : U ⟶ V}
    (h : Across (push F u) (push F w) (F.h.map f) (F.h.map g)) :
    Across u w f g := by
  obtain ⟨f',e⟩ := l.source t g
  have d := b.faithful a x y (h.symm.unique (e.push F).symm)
  exact d.symm ▸ e

end Bright

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
