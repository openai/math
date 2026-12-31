module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Crown.Scores
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Crown.Hangs
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Crown.Fleets
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Crown.Tolls.Toll
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Crown.Nimbus
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Cup.Order

/-!
# Crown credentials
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
namespace Crown

variable {L₀ : Layout S} {ap : Aperture z F d} {ap' : Aperture w F d}


structure Invested (c : Crown p r d) (r₀ : Derby z w F L₀)
    (W₀ : Wake H r₀.a r₀.o r₀.η) (W : Wake H r.a r.o r.η)
    (e : Leg r₀.pier r.pier) (R : Antenna H ap ap') (m : S.Move) : Prop where
  currency : Currency p
  shines : c.Shines
  ordered : c.cup.Ordered
  halo : c.Halo W R m
  arrays : c.Arrays r₀ W₀ e m
  fleets : c.Fleets W m
  ferries : c.Ferries r₀ W₀ W e m
  hangs : c.Hangs W m
  scores : c.Scores W ap m
  strikes (h : Snug L m) : c.Tolls W h

end Crown

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
