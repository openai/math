module

public import OAI.NumberTheory.Langlands.ED.Origin
public import OAI.NumberTheory.Langlands.AG.QC.BaseChange

/-!
# Independence of embedding of algebraic numbers
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ED

open CategoryTheory AG

variable [Curve] {k : Type} [Field k] {α β : K0 →+* k}

abbrev mirrorApp (e : E.baseChange α ≅ E.baseChange β) {A} :
    E (restrictAlg α A) → E (restrictAlg β A) :=
  e.hom.app

structure Mirrors [OriginData] (e : E.baseChange α ≅ E.baseChange β) : Prop where
  add {A} (x y : E (restrictAlg α A)) :
    mirrorApp e (x + y) = mirrorApp e x + mirrorApp e y
  smul {A} (h : α K0.I = β K0.I) (n : GaussianInt) (x : E (restrictAlg α A)) :
    mirrorApp e (n • x) = n • mirrorApp e x
  conj {A} (h : α K0.I ≠ β K0.I) (n : GaussianInt) (x : E (restrictAlg α A)) :
    mirrorApp e (n • x) = star n • mirrorApp e x
  line : Nonempty ((QC.baseChange α).obj theta.sheaf ≅
    (QC.pull e.hom).obj ((QC.baseChange β).obj theta.sheaf))

class MirrorLaw [OriginData] : Prop where
  mirror {k : Type} [Field k] (α β : K0 →+* k) :
    ∃ e : E.baseChange α ≅ E.baseChange β, Mirrors e

end OAI.NumberTheory.Langlands.ED
