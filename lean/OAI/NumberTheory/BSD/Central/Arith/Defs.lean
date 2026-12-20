module

public import OAI.NumberTheory.BSD.Base
public import OAI.NumberTheory.BSD.C03.Coord.Here
public import OAI.NumberTheory.BSD.C03.Lit.Matrix
public import OAI.NumberTheory.BSD.C03.Place.Defs
public import OAI.NumberTheory.BSD.C03.Slope.Conv
public import OAI.NumberTheory.BSD.C03.Strong.Scalable
public import OAI.NumberTheory.BSD.Cat.Neutral.Closure
public import OAI.NumberTheory.BSD.Central.Arith.KLin
public import OAI.NumberTheory.BSD.Central.Arith.Sector

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness
namespace OAI.NumberTheory.BSD
open Lit

structure AC.Arithmetic (A : AC) [A.Tensor] where
  coord : A.Coord ⊤
  [hasPlaces : coord.HasPlaces]
  ratSpec (p) : (coord.place p).Spec
  spotSpec {F : Amb} [NumberField F] {p} (v : Spot F p) :
    (coord.loc v le_top).Spec
  down_spec {F : Amb} [NumberField F] {p} (v : Spot F p) (t) (B : A.Bundle) (X : B.Cut) :
    ((coord.place p).down (coord.loc v le_top) t B.obj).map ((ratSpec p).spec t B X) =
      (spotSpec v).spec t B X
  n_rat (p) : (coord.place p).n = 1
  n_spot {F : Amb} [NumberField F] {p} (v : Spot F p) :
    (coord.loc v le_top).n = v.weight
  coprime_rat {p q} : p ≠ q → (coord.place p).coprime (coord.place q)
  splits (F : Amb) [NumberField F] (p) :
    (coord.place p).Splits (fun v : Spot F p => coord.loc v le_top)
  k : A.KLin Kalg
  map_scalar (X) (r : Kalg) :
    coord.map (.scalar X (fun _ => (r : ℂ))) = k.G.map (coord.obj X).fiber r

attribute [instance] AC.Arithmetic.hasPlaces

/-- Arithmetic system. -/
structure ArithSys where
  A : AC
  [tensor : A.Tensor]
  [ambient : A.Ambient]
  [ntensor : A.Ntensor]
  [scalable : A.Scalable]
  data : A.Arithmetic

namespace ArithSys

attribute [instance] tensor ambient ntensor scalable

variable (S : ArithSys)

abbrev coord : S.A.Coord ⊤ := S.data.coord

abbrev k : S.A.KLin Kalg := S.data.k

theorem map_scalar (X) (r : Kalg) :
    S.coord.map (.scalar X (fun _ => (r : ℂ))) = S.k.G.map (S.coord.obj X).fiber r :=
  S.data.map_scalar X r

variable {F : Amb} [NumberField F] {p : Option Nat.Primes}

/-- Rational place (finite or infinite). -/
@[implicit_reducible] def rat (p : Option Nat.Primes) : S.A.Place :=
  ⟨S.coord.place p, S.data.ratSpec p⟩

/-- Rational finite place. -/
abbrev place (p : Nat.Primes) : S.A.Place := S.rat (some p)

/-- Place above p on F. -/
@[implicit_reducible] def spot (v : Spot F p) : S.A.Place :=
  ⟨S.coord.loc v le_top, S.data.spotSpec v⟩

theorem bare_rat (p) : (S.rat p).toBarePlace = S.coord.place p := rfl

theorem bare_spot (v : Spot F p) : (S.spot v).toBarePlace = S.coord.loc v le_top := rfl

@[simp] theorem n_rat (p) : (S.rat p).n = 1 := S.data.n_rat p

theorem n_place (p) : (S.place p).n = 1 := S.n_rat _

@[simp] theorem n_spot (v : Spot F p) : (S.spot v).n = v.weight := S.data.n_spot v

theorem coprime_rat {p q} (h : p ≠ q) : (S.rat p).coprime (S.rat q) := S.data.coprime_rat h

theorem coprime_place {p q} (h : p ≠ q) : (S.place p).coprime (S.place q) :=
  S.coprime_rat ((Option.some_injective _).ne h)

theorem splits (F : Amb) [NumberField F] (p) :
    (S.rat p).Splits (fun v : Spot F p => (S.spot v).toBarePlace) :=
  S.data.splits F p

theorem branch (v : Spot F p) : (S.rat p).Branch (S.spot v) :=
  (S.splits F p).branch v

theorem down_spec (v : Spot F p) (t) (B : S.A.Bundle) (X : B.Cut) :
    ((S.rat p).down (S.spot v) t B.obj).map ((S.rat p).spec t B X) =
      (S.spot v).spec t B X :=
  S.data.down_spec v t B X

end ArithSys

abbrev AC.Arithmetic.sys {A : AC} [A.Tensor] [A.Ambient] [A.Ntensor] [A.Scalable]
    (d : A.Arithmetic) : ArithSys := ⟨A, d⟩

end OAI.NumberTheory.BSD
