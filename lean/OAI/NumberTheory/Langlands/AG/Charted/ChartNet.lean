module

public import OAI.NumberTheory.Langlands.AG.API
public import OAI.NumberTheory.Langlands.AG.GD.CanNet
import OAI.NumberTheory.Langlands.AG.GD.Geometry
import OAI.NumberTheory.Langlands.AG.TileClearing
import OAI.NumberTheory.Langlands.AG.QcqsMap
import OAI.NumberTheory.Langlands.AG.Smooth

/-! # Net on charted spaces -/

public section
namespace OAI.NumberTheory.Langlands.AG
open Space _root_.CategoryTheory

variable {k : Type} [Field k] [ChartedAPI k] {X : Space k}

lemma Charted.net {G : GD X} (h : Charted X) (a : Flat G.src) : G.CanNet := by
  obtain ⟨U,j,b,s⟩ := h.atlas_fpqc
  have := b.domain.qcSepScheme
  obtain ⟨A,x,f,v⟩ := GD.hasAtlas U
  refine ⟨⟨A, j.app x, ?_⟩,a⟩
  rw [← ofPoint_comp]
  exact ⟨f.comp b.etale.smooth.flat, v.comp s⟩

end OAI.NumberTheory.Langlands.AG
