module

public import OAI.NumberTheory.Langlands.AG.API
public import OAI.NumberTheory.Langlands.AG.EStamp.StampOps
public import OAI.NumberTheory.Langlands.AG.Cartier
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.QCFlat
import OAI.NumberTheory.Langlands.AG.QC.Abelian

/-! # Sharp stamps on charted spaces -/

public section
namespace OAI.NumberTheory.Langlands.AG
open Space _root_.CategoryTheory

lemma EStamp.sharpChart {k : Type} [Field k] [ChartedAPI k] [CartierAPI]
    {X : Space k} {G : GD X} {s : EStamp G}
    (hx : Charted X) (d : Dense s.suppᶜ) : s.Sharp := by
  obtain ⟨U,j,a,w⟩ := hx.atlas
  have := a.domain.qcSepScheme
  have f := a.etale.smooth.flat
  let t := s.stamp.pull j
  have du : Dense t.ideal.good := by
    rw [EStamp.supp,compl_compl] at d
    change Dense (s.ideal.pull j).good
    rw [QIdeal.good_pull]
    exact d.preimage (f.isOpenMap a.etale.smooth.locallyFinitePresentation)
  have m := (t.regular_of_dense a.domain.charted.reduced du).mono
  intro A x h
  refine QC.injective_of_flat_cover ?_ h
  intro p
  obtain ⟨u,rfl⟩ := w p
  obtain ⟨B,y,g,q,rfl⟩ := IsScheme.exists_chart u
  exact ⟨B,j.app y,Flat.ofPoint f g.flat,⟨q,(ptMap_point ..).symm⟩,
    (QC.mono_iff_chart _).mp m y g⟩

end OAI.NumberTheory.Langlands.AG
