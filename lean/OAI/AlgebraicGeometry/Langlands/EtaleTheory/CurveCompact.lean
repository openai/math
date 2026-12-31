module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.CoverCompact
public import OAI.NumberTheory.Langlands.AG.MorphismsAPI
public import OAI.NumberTheory.Langlands.AG.NormalAPI
import OAI.NumberTheory.Langlands.AG.CurveDense
import OAI.NumberTheory.Langlands.AG.DenseImage
import OAI.NumberTheory.Langlands.AG.NormalP.RegularCurve
import OAI.NumberTheory.Langlands.AG.NormalP.NormalBasic
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.Noetherian
import OAI.NumberTheory.Langlands.AG.Immersion
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.Spectral

/-! # Compactifying a curve finite étale over an open, by normalization -/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open NumberTheory.Langlands

open _root_.CategoryTheory AG Space

variable [CurveAPI] [ProperFiniteAPI ℤ] [FiniteNormalizationAPI ℤ]
    {K : Type} [Field K] [PerfectField K] {Y U : Space ℤ}

public theorem compact_of_embed
    {j : U ⟶ Lyn (spec K)} (hj : OpenImm j)
    {g : Y ⟶ U} (hf : FiniteMap g) (he : Etale g)
    {P : Space ℤ} {p : P ⟶ Lyn (spec K)} (hp : Proper p)
    {k : Y ⟶ P} (hk : Immersion k) (w : k ≫ p = g ≫ j) :
    ∃ c : CoverCompact j g, DenseRange (ptMap c.i) := by
  have l := Curve.lyn (spec K)
  have hft := l.proper.finiteType
  have := hft.noetherian
  have := hp.finiteType.noetherian
  have hs := he.comp hj.etale
  have ny := (NormalP.spec _).smooth (hs.smooth.comp l.smooth)
  obtain ⟨X,i,b,rfl,hd,hr,hb⟩ := exists_dense_image ny.reduced k
  have hx := hb.finiteMap.proper.comp hp
  have sq := (hk.of_comp hb.finiteMap.proper.separated).isPullback_dense hd hr hx.separated hj
    hf.proper ((Category.assoc ..).symm.trans w)
  obtain ⟨C,n,hn,N⟩ := (hx.finiteType.comp hft).normalization hr
  have := (N.base (pb.isPullback n i) (hj.base sq.flip).etale.smooth).isIso ny
  let u := inv (pb.snd n i) ≫ pb.fst _ _
  have t : IsPullback u (𝟙 Y) n i :=
    (pb.isPullback ..).of_iso (asIso (pb.snd n i)) (.refl _) (.refl _) (.refl _)
      (by simp [u]) (by simp) rfl rfl
  let f := n ≫ b ≫ p
  have r : IsPullback u g f j := t.paste_vert sq
  have hd' : DenseRange (ptMap u) := by
    rw [DenseRange,t.range_ptMap]
    exact N.birational.preimage hd
  have hpf : Proper f := hn.proper.comp hx
  have := hpf.finiteType.noetherian
  obtain ⟨d,hfin⟩ := dense_curve hpf hft l.fibers (hj.base r.flip) hd' (r.w.symm ▸ hs)
  have := pt_quasiSober C
  have sm := N.normal.curve_smooth (hpf.finiteType.comp hft).locallyFiniteType (by
    simpa using (d (Field.toIsField K) .of_id_fst).dim_le)
  exact ⟨⟨C,f,u,r,hfin,sm,d,hpf.comp l.proper,f,rfl,hfin⟩,hd'⟩

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
