module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Arrival
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Antenna

/-!
# Antenna obligations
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

variable {L₀ : Layout S} {r₀ : Derby z w F L₀}
variable (c : Crown p r d)
  (W₀ : Wake H r₀.a r₀.o r₀.η) (W : Wake H r.a r.o r.η) (e : Leg r₀.pier r.pier)
  {ap : Aperture z F d} {ap' : Aperture w F d} (R : Antenna H ap ap') (m : S.Move)

/-- Probe passports for all small-vs-big antenna comparisons. -/
def Arrays (r₀ : Derby z w F L₀) (W₀ : Wake H r₀.a r₀.o r₀.η)
    (e : Leg r₀.pier r.pier) (m : S.Move) : Prop :=
  ∀ {τ : Type} [Fintype τ] {k : τ → ℕ}
    {a : Aperture z F k} {a' : Aperture w F k} (t : Antenna H a a')
    (f : Leg r.pier (turret p k).toPier),
    a.Opens r₀.a → a'.Opens r₀.o → f.Fits →
    (∃ i j, (f.comp e).Compares (t.leg W₀ m) i j) →
    ∃ l : Lift c.cup.venue (turret p k), (l.withLeg f).Fits ∧ Arrival l a.stencil

structure Halo : Prop where
  fits : (c.pass (R.leg W m)).Fits
  arrives : c.Arrives ap.stencil

end Crown

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
