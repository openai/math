module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.EpochBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Axis
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PrefixPoint


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open CategoryTheory P3.Vol BSD.Bound SharedCat P6

namespace P4

/-- The epoch from a Basin, guarded places and a chosen coefficient. -/
abbrev Basin.epoch (B : Basin) (S : Finset Nat.Primes) (hs : Guarded S) (Y : Entries S) :
    Epoch :=
  ⟨B.toContext, S, hs, Y⟩

lemma Context.Zone.epoch_le {C : Context} {s : Finset ℝ} (h : C.Zone s) :
    Epoch.short s ≤ C.stars.Short (1/2) :=
  fun _ a => ⟨⟨a.1.1.trans h.subset,a.1.2⟩,a.2⟩

end P4

open Depth

/-- Evaluate and forget nonnegative depth indices. -/
abbrev P6.PCat.evalEntire {I : Type*}
    {C : Type*} [Category* C] [Preadditive C] [CostCat C] [Linear ℝ C] [CostLinear ℝ C]
    {W : C} (b : PBase W I) (i : I) :
    PCat b ⥤ FKar (EntCat C) :=
  PCat.evalEnt b i ⋙ FKar.map (DNCat.ι _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD
