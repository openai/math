module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.BAPI
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.CohomSupport
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Constructible
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Site.Location
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Beam
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.ClosedPoint
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Strata

/-!
# Immersions in the étale site
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG Space Site Function
set_option autoImplicit false

variable {X Y Z : Spc} {i : X ⟶ Y}

lemma open_border (h : OpenImm i) : etale.Embedded i :=
  have := h.mono
  Site.embedded_chart (etChart h.etale)

lemma closed_border [IntegralBC] [IsScheme Y] (h : ClosedImm i) :
    etale.ClosedEmbed i :=
  have := h.mono
  have k := h.finiteMap.integralMap
  ⟨Pt.map_inj_mono _ _,IntegralBC.review_closed h,
    fun A => IntegralBC.supported k A 0, IntegralBC.higher k⟩

lemma border [IntegralBC] [IsScheme Y] (h : Immersion i) : etale.Embedded i := by
  obtain ⟨_,_,_,a,b,rfl⟩ := h
  have := b.scheme
  exact (closed_border a).embedded.comp (open_border b)

variable {S : Site}

lemma Site.Pt.hit_loc [S.Geo] {p : S.Pt Y} (h : p.Hit i) :
    p.loc ∈ Set.range (ptMap i) := by
  obtain ⟨q,rfl⟩ := h
  exact ⟨q.loc,(q.loc_map i).symm⟩

lemma hit_immersion [S.Geo] (hi : Immersion i) (p : S.Pt Y) :
    p.Hit i ↔ p.loc ∈ Set.range (ptMap i) :=
  ⟨Pt.hit_loc,S.lift_lft (lft_immersion hi) p⟩

namespace Sh

variable {A : Sh S X} {B C : Sh S Y}

lemma FinLisse.iso (h : B.FinLisse) (e : B.Iso C) : C.FinLisse :=
  let ⟨_,x⟩ := e.symm
  h.of_bijective _ x

lemma Constructible.iso (h : B.Constructible) (e : B.Iso C) : C.Constructible :=
  h.stratified.mono fun _ u k => k.iso (e.pull u)

lemma Iso.image (e : B.Iso C) (f : Y ⟶ Z) (n) : (B.image f n).Iso (C.image f n) :=
  let ⟨_,x⟩ := e
  ⟨_,x.image f n⟩

variable [S.Geo]

lemma Supported.constructible (s : B.Supported i) (hi : Immersion i)
    (k : (B.pull i).Constructible) : B.Constructible := by
  refine Stratified.cut hi k (Stratified.of_forall fun _ u h => Blank.lisse ?_)
  exact fun p => s (p.map u) (fun ht => h p.loc (p.loc_map u ▸ Pt.hit_loc ht))

lemma Extension.constructible (e : B.Extension i A) (hi : Immersion i)
    (h : A.Constructible) : B.Constructible :=
  e.support.constructible hi (h.iso e.iso.symm)

lemma Constructible.extend (h : A.Constructible) (hi : Immersion i) (b : S.Embedded i) :
    (A.extend b).Constructible :=
  (A.extension b).constructible hi h

end Sh

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
