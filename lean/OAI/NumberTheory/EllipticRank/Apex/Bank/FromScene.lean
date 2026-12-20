module
public import OAI.NumberTheory.EllipticRank.Apex.Bank.API
public import OAI.NumberTheory.RankCircuits.Scene.Prices
import OAI.NumberTheory.EllipticRank.Apex.Bank.Earn
import OAI.NumberTheory.EllipticRank.Apex.Burn.Hot
import OAI.NumberTheory.RankCircuits.Aero.Result
import OAI.NumberTheory.RankCircuits.PF

public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum
open Virtual Aero Aero.Inner

variable {S : Scene}

/-- Build costs with Bank arenas at every finite place. -/
theorem from_scene (K : Type) [Field K] [NumberField K] (h : S.ModularPrices) :
    ∃ C : Config.Costs S K, ∀ (p : Nat.Primes) (v : FinEmb K p),
      ∃ R : Arena C v, Bank R := by
  obtain ⟨F⟩ := PF.exists_formula h K
  let C := AeroCost.costs F
  refine ⟨C, fun p v => ?_⟩
  -- Aero.Inner.agree construction, retaining engine witness
  have hd : (fin v).Nominal := ⟨rfl,fun _ => rfl⟩
  let L := Row S (Cp p)
  let O : Pool C v :=
    ⟨_,fun r => (fin v).engine r hd L,F.hot ⟨p,v⟩,
      fun _ hc => ⟨_,fun r => (fin v).engine_empty r hd L hc,
        ((fin v).stable_spot hc).bounded,rfl⟩⟩
  exact ⟨_,pool_bank O (fun i => hydro (fin v) i hd)⟩

end OAI.NumberTheory.EllipticRank.Apex
