module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Medal
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Grove

/-!
# A pot with regalia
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

variable {T : Type}
variable {W : Wake H r.a r.o r.η}
  {t : T → z.Y F L}
  {a : Chart p F d} {u : Cider p ap r.a m}


abbrev castle (r : Derby z w F L) (W : Wake H r.a r.o r.η)
    (R : Antenna H ap ap') (t : T → z.Y F L)
    (a : Chart p F d) (u : Cider p ap r.a m) : Helm p r d :=
  ⟨grove t r,a,boothLeg p r W R m,lakes p r.a W m,u⟩

structure King (Q : Pot (castle r W R t a u)) : Prop where
  medal : Medal r W R m a u
  fuel : Q.Fuel

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
