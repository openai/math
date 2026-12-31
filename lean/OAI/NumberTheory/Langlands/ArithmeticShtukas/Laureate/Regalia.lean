module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Derby
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Dock.Title
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Strap

/-!
# Entry credentials
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG

open LatticeModifications Supply Galley Hall

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type} {U : UFrame I} {V : UFrame J}
  [Serre.Available.{0}] {x : Brine K S U} {y : Brine K S V} {z : Galley.Bow x} {w : Galley.Bow y}
  {F : Face} {L : Layout S}
variable {g : SSP.Gate x.W y.W} {b : U.Branch V} {H : Flight z w b g} {L₀ : Layout S}
variable {σ : Type} [Fintype σ] {d : σ → ℕ}
variable {ap : Aperture z F d} {ap' : Aperture w F d}


structure Royal (r : Derby z w F L) (_R : Antenna H ap ap') (m : S.Move) : Prop where
  snug : Snug L m
  titled : r.a.Titled
  titled' : r.o.Titled
  opens : ap.Opens r.a
  opens' : ap'.Opens r.o

/-- `e` is an equivalence induced by boost. -/
structure Booster (r₀ : Derby z w F L₀) (r : Derby z w F L)
    (W₀ : Wake H r₀.a r₀.o r₀.η) (W : Wake H r.a r.o r.η)
    (e : Leg r₀.pier r.pier) : Prop where
  boost : ∃ k : Wind L₀ L,
    k.ν = 1 ∧ (Strap.boost k).Ready W₀ W ∧ e = (Strap.boost k).leg W₀ W
  eqv : e.a.h.IsEquivalence
  eqv' : e.o.h.IsEquivalence

structure Regalia (r₀ : Derby z w F L₀) (r : Derby z w F L)
    (W₀ : Wake H r₀.a r₀.o r₀.η) (W : Wake H r.a r.o r.η)
    (e : Leg r₀.pier r.pier) (R : Antenna H ap ap') (m : S.Move) : Prop where
  small : Royal r₀ R m
  big : Royal r R m
  boost : Booster r₀ r W₀ W e

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
