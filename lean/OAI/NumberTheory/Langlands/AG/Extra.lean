module

public import OAI.NumberTheory.Langlands.AG.ChartedDefs

/-! # Charted spaces: extra interface -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space

variable (k : Type) [Field k]

class ChartedExtra : Prop where
  PerfectQP_etale_affine {X Y : Space k} {f : X ⟶ Y} (hy : PerfectQP Y)
    (hf : Etale f) (hx : IsAffine X) : PerfectQP X
  Charted_of_charts {X : Space k} (p : ℕ) [Fact p.Prime] [CharP k p]
    [PerfectRing k p] (hs : FpqcSheaf X) (hd : Immersion (Space.diagonal (toPt X)))
    (hc : CompactSpace X.Pt)
    (h : ∀ x : X.Pt, ∃ (U : Space k) (f : U ⟶ X), PQPChart f ∧ x ∈ Set.range (ptMap f)) :
    Charted X

alias PerfectQP.etale_affine := ChartedExtra.PerfectQP_etale_affine
alias Charted.of_charts := ChartedExtra.Charted_of_charts

end OAI.NumberTheory.Langlands.AG
