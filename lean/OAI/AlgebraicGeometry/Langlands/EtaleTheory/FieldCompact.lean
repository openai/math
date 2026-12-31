module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.CoverRelative
public import OAI.NumberTheory.Langlands.AG.NormalAPI
public import OAI.NumberTheory.Langlands.AG.EmbeddingAPI
public import OAI.NumberTheory.Langlands.AG.AmpleAPI
public import OAI.NumberTheory.Langlands.AG.Grass.API

import OAI.AlgebraicGeometry.Langlands.EtaleTheory.CurveCompact
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.CurveBoundary
import OAI.NumberTheory.Langlands.AG.Ample
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.Noetherian
import OAI.NumberTheory.Langlands.AG.Immersion

/-! # Field case of CoverCompact -/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG Space

public theorem fieldCompact [CurveAPI] [ProperFiniteAPI ℤ] [FiniteNormalizationAPI ℤ]
    [EmbeddingAPI] [AmpleAPI] [Grass.API] : FieldCompact := by
  intro K _ _ U Y j hj _ g hf he
  have hp := (Curve.lyn (spec K)).proper
  have := hp.finiteType.noetherian
  have := hj.noetherian
  have := hf.proper.finiteType.noetherian
  have ht : FiniteType ((g ≫ j) ≫ Lyn.π _) :=
    ⟨(he.comp hj.etale).smooth.locallyFinitePresentation.locallyFiniteType.comp
       hp.finiteType.locallyFiniteType,
     (quasiCompact_affine _ (.spec _)).mpr (isQuasiCompact Y)⟩
  have ha := ((ProjSpace.ample_O1 (.spec _) _).pull_open hj inferInstance).pull_affine hf.affine
  obtain ⟨_,_,hv⟩ := ha.exists_veryAmple ht (.spec _)
  obtain ⟨d,i,hi,-,w,-⟩ := hv.exists_immersion
  have him : Immersion (pb.lift _ _ w) := .of_comp hi (hp.pb_fst _).separated
  obtain ⟨c,hd⟩ := compact_of_embed hj hf he ((proper_projSpace _ _).pb_snd _) him rfl
  exact ⟨c, c.curve.boundary (hj.base c.sq.flip) hd⟩

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
