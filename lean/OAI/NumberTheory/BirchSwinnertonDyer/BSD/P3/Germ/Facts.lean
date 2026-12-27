module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.Chart
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Precision.Rate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.Impl.Residual

/-!
# Estimates between charts

At precision `N` we model a chart `P` by a list of length `P.n N`;
changing coordinates to a chart of smaller disk truncates instead
at the possibly different length `Q.n N`. Terms of order ≥ `P.n N`
in the larger disk give tiny contributions on the smaller disk thanks
to our quantitative slack in the radii. Thus the transition is
natural at exponential precision.

Proofs use the Banach spaces of convergent series.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ
open _root_.CategoryTheory CategoryTheory Vol Precision

variable {S : Probe} [S.Saturated] {P Q R : Idx} {A B : Entire (Ban ℂ S)}

theorem good_jAt (P : Idx) (f : A ⟶ B) :
    IsGood (fun N => jAt P (P.n N) f) := by
  exact Impl.fact_jAt P f

theorem good_jump (h : P.Over Q.disk) (X : Ban ℂ S) :
    IsGood (fun N => jump P Q (P.n N) (Q.n N) X) := by
  exact Impl.fact_jump h X

theorem tiny_jump_trans (h : P.Over Q.disk) (k : Q.Over R.disk) (X : Ban ℂ S) :
    IsTiny (fun N => (jump P Q (P.n N) (Q.n N) X ≫ jump Q R _ (R.n N) X) -
      jump P R _ _ X) := by
  exact Impl.fact_trans h k X

theorem tiny_jump_nat (h : P.Over Q.disk) (f : A ⟶ B) :
    IsTiny (fun N =>
      (jAt P (P.n N) f ≫ jump P Q _ (Q.n N) _) -
      (jump P Q _ _ _ ≫ jAt Q (Q.n N) f)) := by
  exact Impl.fact_nat h f

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ
