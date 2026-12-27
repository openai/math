module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.AQFinite

/-!
# Raw base-change notation

* `X : Raw R.A`: `X.rational`, `X.real`, `X.finite p`.
* `X : Raw R.W.AQ`: `X.toReal`, `X.toFinite p`.

Likewise for arrows. All abbrevs for the action by `Raw.baseChange`.
The path conventions are A → AQ → reals, A → AQ → F.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Proj

open _root_.CategoryTheory CategoryTheory

variable {R : P2.Realization}

abbrev rational (X : Raw R.A) := (Raw.baseChange R.W.aAQ).obj X

abbrev Hom.rational {X Y : Raw R.A} (f : X ⟶ Y) : X.rational ⟶ Y.rational :=
  (Raw.baseChange R.W.aAQ).map f

abbrev toReal (X : Raw R.W.AQ) := (Raw.baseChange R.W.archAQ).obj X

abbrev Hom.toReal {X Y : Raw R.W.AQ} (f : X ⟶ Y) : X.toReal ⟶ Y.toReal :=
  (Raw.baseChange R.W.archAQ).map f

abbrev real (X : Raw R.A) := X.rational.toReal

abbrev Hom.real {X Y : Raw R.A} (f : X ⟶ Y) : X.real ⟶ Y.real :=
  f.rational.toReal

abbrev toFinite (X : Raw R.W.AQ) (p : Nat.Primes) :=
  (Raw.baseChange (R.af p)).obj X

abbrev Hom.toFinite {X Y : Raw R.W.AQ} (f : X ⟶ Y) (p : Nat.Primes) :
    X.toFinite p ⟶ Y.toFinite p :=
  (Raw.baseChange (R.af p)).map f

abbrev finite (X : Raw R.A) (p : Nat.Primes) := X.rational.toFinite p

abbrev Hom.finite {X Y : Raw R.A} (f : X ⟶ Y) (p : Nat.Primes) :
    X.finite p ⟶ Y.finite p :=
  f.rational.toFinite p

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Proj
