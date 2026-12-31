module

public import OAI.AlgebraicGeometry.Langlands.Betti.Z.API
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.GeoAPI
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.TheoryScale
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.TheoryBaseChange
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.ETBundles

/-! # Base change of étale-style theories can be used in `Z.Output`. -/

namespace OAI.AlgebraicGeometry.Langlands.Betti.Z
open EtaleTheory HTheory

public lemma baseTicket {R : Type} [Field R] [Algebra R ℂ] {T : HTheory ℂ R}
    (g : GeoAPI ℂ) (h : T.EtaleLaws) : Ticket (T.baseChange ℂ) where
  basic := h.basic.baseChange ℂ
  bundles := (h.bundles g.toForms g.toCones).baseChange ℂ
  excises _ hd ρ := (h.residue g.toForms g.toCones hd ρ).toExcises.baseChange ℂ

end OAI.AlgebraicGeometry.Langlands.Betti.Z
