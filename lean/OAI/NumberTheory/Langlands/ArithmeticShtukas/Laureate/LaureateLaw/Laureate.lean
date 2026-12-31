module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Crown.Invested
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Regalia

/-!
# Prize ceremony seam
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG
open LatticeModifications Supply Galley Hall


/-- The slot-palette theorem. Proof obligation for
the palette construction; closure file `LaureateProof`. -/
class LaureateLaw : Prop where
  currency
    {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type} {U : UFrame I} {V : UFrame J}
    [Serre.Available.{0}] [Db.Law] [S.Pulls] [U.CI] [V.CI]
    {x : Brine K S U} {y : Brine K S V}
    {g : SSP.Gate x.W y.W} {base : J → I} {core : S.Region} {Λ : Type}
    (p : SSP.Prize Λ g base core) :
    Currency p
  holds
    {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type} {U : UFrame I} {V : UFrame J}
    [Serre.Available.{0}] [Db.Law] [Probe.PricingAPI] [S.Pulls] [U.CI] [V.CI]
    {x : Brine K S U} {y : Brine K S V} {z : Galley.Bow x} {w : Galley.Bow y}
    {F : Face} {L₀ L : Layout S}
    {g : SSP.Gate x.W y.W} {base : J → I} {core : S.Region} {Λ : Type}
    (p : SSP.Prize Λ g base core)
    {b : U.Branch V} {H : Flight z w b g}
    {σ : Type} [Fintype σ] {d : σ → ℕ}
    {r₀ : Derby z w F L₀} {r : Derby z w F L}
    {W₀ : Wake H r₀.a r₀.o r₀.η} {W : Wake H r.a r.o r.η}
    {e : Leg r₀.pier r.pier}
    {ap : Aperture z F d} {ap' : Aperture w F d} {R : Antenna H ap ap'} {m : S.Move} :
    Regalia r₀ r W₀ W e R m →
      ∃ c : Crown p r d, c.Invested r₀ W₀ W e R m

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
