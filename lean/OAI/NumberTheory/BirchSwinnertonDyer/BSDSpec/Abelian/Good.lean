module

public import OAI.NumberTheory.BirchSwinnertonDyer.Conversion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.Good
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Model
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.GoodImpl.GoodImpl

/-!
# Good reduction, bridge to the internal predicate
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian
open BSD BSD.Common

variable {K : Type} [Field K] [NumberField K] [Places K]

lemma extends_spec (A : AV K) (v : FPlace K)
    (L : FiniteLocal (FPlace.equivPrime v)) :
    (A.spec.over L.F).Extends (integers L.F) ↔ A.GoodAt v := by
  exact GoodImpl.supplied A v L

lemma good_spec (A : AV K) (v : FPlace K) :
    A.spec.Good (FPlace.equivPrime v) ↔ A.GoodAt v := by
  exact GoodImpl.good_spec A v

lemma goodOutside_spec (A : AV K) (S) :
    A.spec.GoodOutside S ↔ ∀ v : FPlace K, v.p ∉ S → A.GoodAt v := by
  exact GoodImpl.goodOutside_spec A S

lemma goodOutside_qq (A : AV ℚ) (S) :
    A.spec.GoodOutside S ↔ ∀ p, p ∉ S → A.GoodAt (ratPlace p) := by
  exact goodOutside_spec A S

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian
