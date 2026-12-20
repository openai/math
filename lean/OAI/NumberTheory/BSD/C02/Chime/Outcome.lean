module

public import OAI.NumberTheory.BSD.C02.Chime.Encode
public import OAI.NumberTheory.BSD.C02.Rot.Prices
public import OAI.NumberTheory.BSD.C02.Fiscal.Final

/-!
## Assembly of quotes and Product Formula
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02

open RankCircuits hiding Config
open Filter

namespace Rot.PF

variable {F : NF} (R : PF F)

abbrev Stake (v : F.Pl) := ∀ t, Mean (R.ζ t v)

def market (v : F.Pl) (m : R.Stake v) : Bell.Market v.1 where
  mean t := (m t).map (R.hot t v)

abbrev whole (v : F.Pl) : R.Stake v := fun t => R.fin t v

def Part (v : F.Pl) (m : R.Stake v) : Prop :=
  ∃ (m' : R.Stake v) (c : ℝ), 0 < c ∧ c ≤ 1 ∧
    ∀ᶠ t in divF, ∀ f, Mean.Bounded f →
      (R.fin t v).avg f = c * (m t).avg f + (1-c) * (m' t).avg f

lemma part_whole (v : F.Pl) : R.Part v (R.whole v) :=
  ⟨R.whole v, 1, one_pos, le_rfl, (Eventually.of_forall fun t _ _ => by simp [whole])⟩

abbrev finQuote (v : F.Pl) : Mill.Quote F :=
  Mill.offer v.2 (R.market v (R.whole v))

end Rot.PF


open Mill

class Chime.Result : Prop where
  exists_costs {F : NF} (R : Rot.PF F) :
    ∃ C : Config.Costs (.cash F) scene F, C.Exact ∧
      C.coldQuote = R.cold.offer ∧ C.finQuote = R.finQuote
  part {F : NF} (R : Rot.PF F) (v : F.Pl) {m} (h : R.Part v m) :
    Quote.Part R.cold.offer (R.finQuote v) (Mill.offer v.2 (R.market v m))

end OAI.NumberTheory.BSD.C02
