module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Palette
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Factory
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.BasisProof
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Bright.Stock

/-!
# Colored basis criterion
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open CategoryTheory DG
open DG.Brand

variable {K : Ac.{0}} [Tensor K] {R : Store.{0}} {V : Stock K R} {Y : Type}
variable {A C D E : DGCat.{0}}
variable {P : Press.Plate K Y} {r : P.graph.Rep A.Obj}


variable [Stable A] [Stable C] [Stable D] {J : Type} [Nonempty J]
variable {p : J → Price A.triCat} {q : J → Price C.triCat} {s : J → Price D.triCat}
variable {j : Enh A C} {t : Hue V (leaf r) j} {F : Enh C D}

lemma vantage (a : Basis .direct p r) (d : Speed p q 1 j)
    (h : Cured .full q s t.rep F) : Basis .full q t.rep :=
  h.basis (a.bright.map d)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
