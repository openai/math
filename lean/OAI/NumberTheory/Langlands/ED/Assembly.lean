module

public import OAI.NumberTheory.Langlands.ED.Ensemble
public import OAI.NumberTheory.Langlands.AG.MorphismsBasic
public import OAI.NumberTheory.Langlands.AG.AmpleAPI
public import OAI.NumberTheory.Langlands.AG.EmbeddingAPI
public import OAI.NumberTheory.Langlands.AG.Section
public import OAI.NumberTheory.Langlands.AG.AffineLimitAPI

import OAI.NumberTheory.Langlands.ED.Model.Isogeny
import OAI.NumberTheory.Langlands.ED.Construction
import OAI.NumberTheory.Langlands.ED.GoodSeed
import OAI.NumberTheory.Langlands.ED.DivisionProof
import OAI.NumberTheory.Langlands.ED.Mask

/-! # Assembly of the standard division geometry -/

namespace OAI.NumberTheory.Langlands.ED

open AG

variable [AmpleAPI] [AffineLimitLaw]

private theorem of_curveLaw [Curve] [OriginData] [CurveLaw] : Nonempty Ensemble := by
  obtain ⟨l, r⟩ := exists_lineData
  obtain ⟨d, ⟨v⟩⟩ := exists_division (fun _ _ =>
    TE.countable_hom _ (LineData.L _).isLine.isBundle (LineData.L _).isLine.isBundle)
  obtain ⟨p, hp⟩ := exists_seed
  let := Eval.data p
  have : TorsionLaws := Eval.laws p evalConditions hp
  have hf := fiberLaw (fun d _ => TE.constants d)
  have hd := DivisionProof.laws (fun d _ => TE.constants d) tower_kun
  exact ⟨{
    geometryLaw := geometryLaw
    framedLaw := framedLaw
    maskLaw := maskLaw
    torsion := ⟨_, this⟩ }⟩

public theorem assembly [EmbeddingAPI] [TargetLocal (k := K0) Affine] [SectionCartierAPI K0] :
    OnModel := by
  have hb := Model.basic
  have hg := Model.groupReady
  let := Model.curve
  obtain ⟨r⟩ := Model.exists_root
  let := r.orig
  have ht := r.curveLaw
  exact ⟨hg, of_curveLaw⟩

end OAI.NumberTheory.Langlands.ED
