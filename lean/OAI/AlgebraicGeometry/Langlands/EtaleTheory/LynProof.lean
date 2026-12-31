module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.SeedTest
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.VanCompose
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.LynVan
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.LynSheets
public import OAI.NumberTheory.Langlands.AG.NormalAPI
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-! # Property V for P¹ -/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG Space Site

variable {U : Spc} {K : Type} [Field K]

private lemma seed {p : U (aff K)} (h : NormalIn p) :
    Seed (K := K) (ofPoint p) := by
  have closed (s : Sheet U) (a : s.A →+* K) (e : sp a ≫ s.u = ofPoint p) :
      letI := a.toAlgebra
      IsIntegrallyClosedIn s.A K := by
    have c : IsChart (s.u.app (𝟙 _)) := by
      unfold IsChart; rw [ofPoint_app_id]; exact s.op
    refine h.closed c (ofRingMap a) ?_
    erw [← Hom.naturality]
    have eq := congrArg (fun x : spec K ⟶ U => x.app (𝟙 _)) e
    rw [ofPoint_app,Space.map_id] at eq
    exact eq
  constructor
  · intro z
    rw [ptMap_ofPoint]
    refine Dense.closure_eq (Dense.mono ?_ h.dense)
    rintro _ ⟨y,rfl⟩
    exact congrArg _ (Subsingleton.elim ..)
  · intro s a e
    let := a.toAlgebra
    have : IsIntegrallyClosedIn s.A K := closed s a e
    exact IsIntegralClosure.algebraMap_injective s.A s.A K
  · intro s a e k
    let := a.toAlgebra
    have : IsIntegrallyClosedIn s.A K := closed s a e
    exact (IsIntegrallyClosedIn.isIntegral_iff (R := s.A)).mp

variable [FieldNormalizationAPI ℤ]

private lemma normalize [IsScheme U] (p : etale.Pt U) :
    ∃ (V : Spc) (f : V ⟶ U), IntegralMap f ∧ ∃ q : etale.Pt V,
      q.map f = p ∧ Seed (K := q.F) q.x := by
  obtain ⟨V,f,hf,y,e,h⟩ := FieldNormalizationAPI.exists_normalIn (K := aff p.F)
    (Field.toIsField _) (p.x.app (𝟙 _))
  refine ⟨_,f,hf,⟨p.probe,ofPoint y⟩, ?_,seed h⟩
  exact congrArg (Pt.mk (S := etale) p.probe) (by rw [ofPoint_comp,e,ofPoint_app_id])

public theorem lynVan [Concrete] [IntegralBC] [AffineSpreadLaw] [FirstRow]
    [LaurentGluing] [RootTest] [LynFacts] : LynVan where
  here ℓ _ R _ _ _ m := by
    have : QcqsScheme (spec R) := IsAffine.qcqs (.spec _)
    have hp := (Lyn.facts (spec R)).proper
    have := hp.qcqsMap.scheme
    apply Here.through _ m
    intro A k a p
    obtain ⟨_,f,hf,q,e,h⟩ := normalize p
    have qc := hf.affine.qcqsMap
    refine ⟨_,f,qc,Van.integral hf,q,e,?_⟩
    obtain ⟨_,_,_,_,b,x,y⟩ := lyn_sheets hf
    have cl := hf.universallyClosed.comp hp.universallyClosed
    exact h.test q (qc.comp hp.qcqsMap) cl.isClosedMap.isClosed_range
      b x y m _ (k.pull f) (fun r => a (r.map f))

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
