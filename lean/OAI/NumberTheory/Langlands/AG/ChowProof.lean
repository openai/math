module

public import OAI.NumberTheory.Langlands.AG.ChowLemma
public import OAI.NumberTheory.Langlands.AG.LineFacts
public import OAI.NumberTheory.Langlands.AG.AmpleAPI
public import OAI.NumberTheory.Langlands.AG.Grass.API

import OAI.NumberTheory.Langlands.AG.Cube.Through
import OAI.NumberTheory.Langlands.AG.Cube.AffineEmbed
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.Ample

/-! # Final projectivity conclusions for Chow's lemma -/

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

open Space

variable [LynFacts] [AmpleAPI] [Grass.API] {k : Type} [CommRing k] {X B : Space k}

namespace Cube

public lemma projective (n : ℕ) (B : Space k) : ProjMap (π n B) := by
  refine ⟨proper n B, ?_⟩
  induction n with
  | zero =>
    exact ⟨_, (Affine.of_isIso (𝟙 B)).quasiAffine.relAmple_one⟩
  | succ n ih =>
    obtain ⟨_,h⟩ := ih
    exact ⟨_, h.pb_mul (ProjSpace.relAmple_O1 _ _) (Lyn.pullback _).flip⟩

lemma quasi {n : ℕ} {i : X ⟶ Cube n B} (hi : Immersion i)
    (hf : FiniteType (i ≫ π n B)) : QuasiProjMap (i ≫ π n B) := by
  have hc := hf.quasiCompact.of_comp (proper n B).separated.quasiSeparated
  obtain ⟨_,h⟩ := (projective n B).exists_relAmple
  exact ⟨hf,_, h.pull (hi.quasiAffine hc)⟩

lemma proj {f : X ⟶ B} (hf : Cubical f) : ProjMap f := by
  obtain ⟨n,i,hi,rfl⟩ := hf
  have hp := hi.finiteMap.proper.comp (proper n B)
  exact ⟨hp,(quasi hi.immersion hp.finiteType).exists_relAmple⟩

lemma chowMod (hB : IsAffine B) (hX : Reduced X) (hi : IrreducibleSpace X.Pt)
    {f : X ⟶ B} (h : FiniteType f) (hs : Separated f) :
    ∃ (Y : Space k) (r : Y ⟶ X), ChowMod f r := by
  obtain ⟨Y,r,hr,hii,hp,hs,hbir,hc,_,_,him,w⟩ := modification hB hX hi h hs
  have ht := hp.finiteType.comp h
  have hq : QuasiProjMap (r ≫ f) := w ▸ quasi him (w.symm ▸ ht)
  refine ⟨Y,r,hr,hii,hp,hs,hbir,proj hc,hc,hq,fun _ hb => ?_,
    fun hf => cubical him w (hp.comp hf)⟩
  obtain ⟨_,ha⟩ := hq.exists_ample hB
  exact QuasiProjMap.qp ⟨ht.comp hb,_, ha.relAmple (Affine.of_isIso (𝟙 _)).separated⟩

end Cube

public theorem chowLemmaProof : ChowLemma where
  modification := Cube.chowMod
  through := Cube.through
  embed := Cube.embed
  properCube := Cube.proper
  projective := Cube.proj

end OAI.NumberTheory.Langlands.AG
