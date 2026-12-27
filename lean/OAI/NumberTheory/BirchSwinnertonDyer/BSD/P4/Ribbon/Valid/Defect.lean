module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Covered
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Density
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.DefectRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Covered


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon

lemma Valid.dimE_critical_le {X : Ribbon} {C : Context} (hx : X.Valid C)
    (hc : X.Critical) (hn : ∀ i ∉ X.star.face, X.base i = C.R.ref)
    {δ σ} (h : X.Funds δ σ) {a} (ha : X.ceil C ≤ Wide.deg a)
    (ha' : (X.reset .two (X.inflated δ)).ceil C + ∑ i ∈ X.leaves, σ i ≤ Wide.deg a) :
    (X.wide C).dimE a ≤ ((X.keep ∅).wide C).dimE a +
      (Fintype.card X.coeff.ι : ℝ) / C.R.b *
        (Wide.deg a - (X.keep ∅).floor C) *
        ((∏ i ∈ X.leaves, ((X.star.spoke i).mass + δ i) / C.R.b) -
          ∏ i ∈ X.leaves, (X.star.spoke i).mass / C.R.b) := by
  exact DefectRank.dimE_critical_le (coveredLaw C) hx hc hn h ha ha'

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon
