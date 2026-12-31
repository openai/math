module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.VanCompose
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.LynVan
public import OAI.NumberTheory.Langlands.AG.ChowLemma
import OAI.NumberTheory.Langlands.AG.Finite

/-! # Proper base change via Chow and the projective line -/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG Space Site

variable [Concrete] [IntegralBC] [AffineSpreadLaw] [FirstRow] [ChowLemma] [LynVan]

namespace Van

variable {X Y : Spc} (ℓ : ℕ) [Fact ℓ.Prime]

private lemma lyn (Y : Spc) : Van ℓ (Lyn.π Y) := by
  intro R _ _ _ u X v g sq unit
  let t := Lyn.pullback u
  let i := sq.isoIsPullback _ _ t
  rw [← sq.isoIsPullback_hom_snd _ _ t]
  have hi : IntegralMap i.hom := .of_isIso _
  have hp : Proper (Lyn.π (spec R)) := ChowLemma.properCube 1 _
  have := hp.qcqsMap.rep.scheme
  exact Van.comp_here hi.affine.qcqsMap (Van.integral hi) unit (LynVan.here ℓ _ unit)

private lemma cube (Y : Spc) (n) : Van ℓ (Cube.π n Y) := by
  induction n with
  | zero =>
    exact Van.integral (show IntegralMap (𝟙 Y) from .of_isIso _)
  | succ n ih =>
    have hp : Proper (Lyn.π (Cube n Y)) := ChowLemma.properCube 1 _
    change Van ℓ (Lyn.π (Cube n Y) ≫ Cube.π n Y)
    exact Van.comp (lyn ℓ _) ih hp.qcqsMap (ChowLemma.properCube n Y).qcqsMap

private lemma cubical {f : X ⟶ Y} (h : Cubical f) : Van ℓ f := by
  obtain ⟨n,i,hi,rfl⟩ := h
  exact Van.comp (Van.integral hi.finiteMap.integralMap) (cube ℓ Y n)
    hi.affine.qcqsMap (ChowLemma.properCube n Y).qcqsMap

public lemma proper {f : X ⟶ Y} (hf : Proper f) : Van ℓ f := by
  intro R _ _ _ u Z v g sq unit
  have : QcqsScheme (spec R) := IsAffine.qcqs (.spec _)
  have hg := hf.base sq
  have := hg.qcqsMap.scheme
  apply Here.cover g unit
  rintro ⟨K,x⟩
  change GeoFld at K
  obtain ⟨V,r,y,hr,hg,e⟩ := ChowLemma.through (.spec _) hg (K := aff K)
    (Field.toIsField _) (x.app (𝟙 _))
  have here : Here ℓ (r ≫ g) := cubical ℓ hg
    (show IsPullback (𝟙 V) (r ≫ g) (r ≫ g) (𝟙 _) from .of_horiz_isIso ⟨rfl⟩)
    unit
  refine ⟨V,r,hr.proper.qcqsMap,cubical ℓ hr,here,⟨K,ofPoint y⟩, ?_⟩
  exact congrArg (Pt.mk (S := etale) K) (by rw [ofPoint_comp,e,ofPoint_app_id])

end Van

public theorem properBC : ProperBC where
  fiber hf _ _ _ _ k := Van.fiber hf.qcqsMap (Van.proper _ hf) _ k

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
