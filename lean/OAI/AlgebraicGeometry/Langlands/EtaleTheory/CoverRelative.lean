module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.CoverCompact
public import OAI.NumberTheory.Langlands.AG.MorphismsAPI
public import OAI.NumberTheory.Langlands.AG.LineFacts
public import OAI.NumberTheory.Langlands.AG.SpreadProper
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.CurveBoundary
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Vista.SkyCurve
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.FiniteRefinement.Refinement
import OAI.NumberTheory.Langlands.AG.IntegralChart
import OAI.NumberTheory.Langlands.AG.Noetherian
import OAI.NumberTheory.Langlands.AG.Smooth

/-! # Relative compactification by spreading -/

open CategoryTheory

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open NumberTheory.Langlands
open AG Space
open scoped InvSystem

@[expose] public def FieldCompact : Prop :=
  ∀ {K : Type} [Field K] [PerfectField K] {U Y : Space ℤ}
    {j : U ⟶ Lyn (spec K)}, OpenImm j → Nonempty U.Pt →
    ∀ {g : Y ⟶ U}, FiniteMap g → Etale g →
    ∃ c : CoverCompact j g, Nonempty (EtaleBoundary (c.f ≫ Lyn.π _) c.i)

variable [CurveAPI] [LynFacts] [ProperFiniteAPI ℤ]
variable {S U Y : Space ℤ} {j : U ⟶ Lyn S} {g : Y ⟶ U}

lemma split_field (H : FieldCompact) (hj : OpenImm j) (hd : Nonempty U.Pt)
    (hf : FiniteMap g) (he : Etale g)
    {K : Type} [Field K] [IsAlgClosed K] {w : spec K ⟶ S}
    (hw : DenseRange (ptMap w)) : SplitAfter j g w := by
  let a := pb.fst j (Lyn.map w)
  have t := pb.isPullback j (Lyn.map w)
  have da : DenseRange (ptMap a) := by
    have hs := hj.etale.smooth.comp (Curve.lyn _).smooth
    rw [DenseRange,(t.paste_vert (Lyn.pullback w)).range_ptMap]
    exact Dense.preimage hw (hs.flat.isOpenMap hs.locallyFinitePresentation)
  have ne := Set.range_nonempty_iff_nonempty.mp (Dense.nonempty da)
  have ho := hj.base t
  have := (Lyn.facts (spec K)).irreducible inferInstance inferInstance
  obtain ⟨d⟩ := (Curve.lyn _).boundary ho (ho.pt.isOpen_range.dense (Set.range_nonempty _))
  obtain ⟨c,⟨b⟩⟩ := H ho ne (hf.pb_snd a) (he.pb_snd a)
  exact ⟨_,_,_,t,_,_,_,pb.isPullback g a,c,d.split.some,b.split.some⟩

public lemma FieldCompact.api [AffineSpreadLaw] [SpreadProper] (H : FieldCompact) :
    CoverCompactAPI where
  field := H
  relative {A} _ _ _ {U Y j} hj hd {g} hf he := by
    refine FiniteRefinement.exists_stage (SplitAfter j g) ?_
    intro K _ _ ι _ _ _ s π lim hn dens i w hw
    have hp := split_field H hj hd hf he hw
    let X := Vista.withTop lim.toIsLimit
    have hx : Vista.Good X := Vista.good_withTop lim hn
    let u := Vista.platform X i
    let a : Vista.Anchor (X.cut i) (spec A) :=
      ⟨fun k => u.f k ≫ w, fun e => by erw [← Category.assoc, u.w]⟩
    obtain ⟨k,hk⟩ := Vista.spread (hx.cut i) (fun k => dens k.val) a hj hf.finiteType hp
    exact ⟨k.val,k.property,hk⟩

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
