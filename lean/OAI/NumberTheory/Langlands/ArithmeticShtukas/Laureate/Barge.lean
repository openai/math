module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.King
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Tug

/-!
# Small credentials
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG
attribute [local irreducible] DGCat.Obj.h DGCat.Obj.post DGCat.instCategoryObj DGCat.Obj.comp
set_option backward.isDefEq.lazyProjDelta false

open LatticeModifications Supply Galley Hall

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type} {U : UFrame I} {V : UFrame J}
  [Serre.Available.{0}] {x : Brine K S U} {y : Brine K S V} {z : Galley.Bow x} {w : Galley.Bow y}
  {F : Face} {L : Layout S}
variable {r : Derby z w F L}
variable {g : SSP.Gate x.W y.W} {base : J → I} {core : S.Region} {Λ : Type}
  (p : SSP.Prize Λ g base core)
variable [Db.Law] {σ : Type} [Fintype σ] {d : σ → ℕ}

variable [Probe.PricingAPI]
variable {p} {b : U.Branch V} {H : Flight z w b g}
variable {ap : Aperture z F d} {ap' : Aperture w F d}
  {R : Antenna H ap ap'} {m : S.Move}

variable {L₀ : Layout S} {r₀ : Derby z w F L₀}
  {W₀ : Wake H r₀.a r₀.o r₀.η} {W : Wake H r.a r.o r.η}
  {k : Wind L₀ L}


abbrev tug (r₀ : Derby z w F L₀) (r : Derby z w F L)
    (W₀ : Wake H r₀.a r₀.o r₀.η) (W : Wake H r.a r.o r.η)
    (k : Wind L₀ L) : Leg r₀.pier r.pier :=
  (Strap.boost k).leg W₀ W

structure Barge (r₀ : Derby z w F L₀) (r : Derby z w F L)
    (W₀ : Wake H r₀.a r₀.o r₀.η) (W : Wake H r.a r.o r.η)
    (k : Wind L₀ L) (R : Antenna H ap ap') (m : S.Move) : Prop where
  motion : k.ν = 1
  ready : (Strap.boost k).Ready W₀ W
  equiv : (tug r₀ r W₀ W k).o.h.IsEquivalence
  small : Royal r₀ R m

abbrev towPot (r : Derby z w F L) (W : Wake H r.a r.o r.η)
    (k : Wind L₀ L) (R : Antenna H ap ap') (a : Chart p F d) (u : Cider p ap r.a m) :=
  Pot (castle r W R (tow k).word a u)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
