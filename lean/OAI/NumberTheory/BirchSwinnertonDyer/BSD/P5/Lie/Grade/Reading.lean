module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Grade.Harp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Jet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Complex


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Grade
open _root_.CategoryTheory CategoryTheory Module Common P4
open scoped _root_.Matrix ComplexConjugate

open Log

variable {C : Context} (P : Pool C) (A : AV ℚ)

abbrev Song := Columns ℚ (Desk A) ((Raw.unit C.R.A).rational) ((P.F A.primary).rational)

structure Reading (s : Song P A) : Prop where
  jet (p : Nat.Primes) (v : A.dual.Lie) (x : A.primary.fil p)
      (y : A.dual.primary.dR p) (hy : pitch _ p y = A.dual.lieExtend ℚ_[p] v) :
    (P.jetF A.primary p).col x ≫ (s.row (Dual.eval _ _ v)).toFinite p =
      chord A p y x • 𝟙 _
  jetCol (p : Nat.Primes) (w : Desk A) :
    (s.col w).toFinite p =
      (P.jetF A.primary p).col ((harmony A p).symm (A.dual.lieDualOver ℚ_[p] w))
  betti (v : A.dual.Lie) (y : A.dual.cof.ι → ℂ)
      (hy : A.dual.per y = A.dual.lieExtend ℂ v) :
    (s.row (Dual.eval _ _ v)).toReal =
      (P.incF A.primary).real ≫ P.cRow A.primary (fun i => chime A y (Pi.single i 1))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Grade
