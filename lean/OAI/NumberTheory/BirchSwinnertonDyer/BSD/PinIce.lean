module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Wide
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.IntRectEval
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.PushNat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Arrow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SpinShape
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Power
public import OAI.NumberTheory.BirchSwinnertonDyer.Ops
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Reduce

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Opposite BSD.Common
namespace BSD.P4

open P3.Raw

namespace Coeff

variable (X : Coeff) (p : Nat.Primes)

/-- Raw Galois module at finite precision (cf. Reverb.reduced). -/
abbrev ice (n : ℕ) : FRep (GalAbs ℚ) :=
  FRep.of (((X.matRep p).toCRep).modPow n).ab

/-- Underlying finite coefficients. -/
abbrev floe (n : ℕ) : FAb := (X.ice p n).ab

abbrev thaw {n m : ℕ} (u : op n ⟶ op m) : X.floe p n ⟶ X.floe p m :=
  (FRep.forgetAb (GalAbs ℚ)).map (X := X.ice p n) (Y := X.ice p m)
    ⟨(((X.matRep p).toCRep).modPowDesc (leOfHom u.unop)).ab⟩

variable {X}

abbrev Hom.floe {Y} (f : X ⟶ Y) (n : ℕ) : X.floe p n ⟶ Y.floe p n :=
  (FRep.forgetAb (GalAbs ℚ)).map (X := X.ice p n) (Y := Y.ice p n)
    ⟨((f.isEquivariant.matRep p).hom.modPow n).ab⟩

end Coeff

namespace Pin

/-- Scalar finite coefficient. -/
abbrev flake (p : Nat.Primes) (n : ℕ) : FAb :=
  FAb.of ((powerTower p).obj (op n))

abbrev eval (C : Context) (p : Nat.Primes) (n : ℕ) :=
  C.R.eval.obj (flake p n).obj

end Pin

namespace Ribbon

theorem canFreeze (X : Ribbon) (C : Context) (p n) :
    (X.wide C).CanPush (Pin.eval C p n) :=
  (X.wide C).canPush_of_split _ (X.isSplit _)

/-- Actualization at finite precision. -/
abbrev freeze (X : Ribbon) (C : Context) (p n) :=
  (X.wide C).push _ (X.canFreeze C p n)

/-- Actualization on morphisms. -/
abbrev freezeMap {C : Context} {X Y : Ribbon} (p n) (m : X.wide C ⟶ Y.wide C) :
    X.freeze C p n ⟶ Y.freeze C p n :=
  m.push _ (X.canFreeze C p n) (Y.canFreeze C p n)

/-- Reduction in precision. -/
abbrev melt (X : Ribbon) (C : Context) (p) {n m : ℕ} (u : op n ⟶ op m) :
    X.freeze C p n ⟶ X.freeze C p m :=
  Wide.pushNat (C.R.eval.map ((powerTower p).map u)) _ _

end Ribbon

end BSD.P4

namespace BSD.P3.Raw.Sheet
open P4

variable {C : Context} (D E : Sheet C) (a b : Spokes)

abbrev insert (A : Primary) (c : ℝ) := (D.ribbon a).prim A c
abbrev deck (A : Primary) (c : ℝ) (p : Nat.Primes) (n : ℕ) :=
  (D.insert a A c).freeze C p n

abbrev deckRes (A : Primary) (c d : ℝ) (p n) :
    D.deck a A c p n ⟶ E.deck b A d p n :=
  Ribbon.freezeMap p n (Ribbon.res C (D.insert a A c) (E.insert b A d))

abbrev deckMap {A B : Primary} (f : A.obj ⟶ B.obj) (c) (p n) :
    D.deck a A c p n ⟶ D.deck a B c p n :=
  Ribbon.freezeMap p n (Ribbon.arrow C (D.insert a A c) (D.insert a B c) f.matrix)

abbrev deckMelt (A : Primary) (c : ℝ) (p) {n m : ℕ} (u : op n ⟶ op m) :
    D.deck a A c p n ⟶ D.deck a A c p m :=
  (D.insert a A c).melt C p u

end BSD.P3.Raw.Sheet

end OAI.NumberTheory.BirchSwinnertonDyer
