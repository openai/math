module

public import OAI.NumberTheory.Langlands.AG.CylinderAPI.Cylinder
public import OAI.NumberTheory.Langlands.AG.ChowHomotopy
import OAI.NumberTheory.Langlands.AG.AffSpace.Affine
import OAI.NumberTheory.Langlands.AG.PerfectionScheme
import OAI.NumberTheory.Langlands.AG.SheafBasic
import OAI.NumberTheory.Langlands.AG.BundTensor

/-! # Cylinders from homotopy theory -/

noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG
open Space

public lemma BHomotopy.acyclic {C : Type 1} [Category.{1} C] [BM C] [Biv C]
    [Limits.HasPullbacks C] [GradeLaw C]
    {X Y : C} {f : Y ⟶ X} (h : BHomotopy f) : BAcyclic f := by
  intro _ _ _ _ _ s _ _ _ hf _ _ t d
  have g := h.base s
  refine ⟨Op.mapsTo_base .., fun _ _ _ _ e => (g.bijective hf t).1 e, ?_⟩
  intro α ha
  obtain ⟨β,rfl⟩ := (g.bijective hf t).2 α
  exact ⟨β,fun _ hi => g.degree hf t (ha _ hi),rfl⟩

variable {k : Type} [Field k]

abbrev cyl (X : Space k) := (QC.unit X).total

def cylAff (X : Space k) : AffSpace X Unit ≅ cyl X where
  hom := {
    app x := ⟨x.1,x.2 ()⟩
    naturality _ _ := rfl }
  inv := {
    app x := (x.1,fun _ => x.2)
    naturality _ _ := rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

lemma cylAffine (A : CommAlgCat.{0} k) : IsAffine (cyl (Spec A)) :=
  ⟨_,⟨asIso (AffSpace.ofSpec ..) ≪≫ cylAff _⟩⟩

variable (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]

lemma specCover {Y : Space k} (hy : IsAffine Y) :
    ∃ (A : CommAlgCat.{0} k) (_ : PerfectRing A p)
      (e : Spec A ⟶ Y.perfection p), IsIso e := by
  obtain ⟨A,⟨e⟩⟩ := hy.perfection p
  exact ⟨A, (isPerfect_spec p _).mp ((OpenImm.of_isIso e.hom).isPerfect p),
    e.hom,inferInstance⟩

variable (k) [ChowBM k] [Biv (Space k)] [Orientation k]
  [AffineHomotopyAPI k] [ChowModelAPI k] [GradeLaw (Space k)]

public lemma cylinderAPI : CylinderAPI k p where
  basis X _ := by
    obtain ⟨_,f,⟨Y,_,hy,rfl⟩,hf⟩ := affine_perfection_basis p X
    obtain ⟨A,hA,e,he⟩ := specCover p hy
    have h := (BHomotopy.iso e).comp hf
    exact ⟨_,hA,_,h.rep.source,h.acyclic⟩
  cylinder A _ := by
    obtain ⟨B,hB,e,he⟩ := specCover p (cylAffine A)
    let m := e ≫ perfection.proj p _
    have hm : PerfectEquiv p m := (PerfectEquiv.of_isIso p e).comp (.proj p _)
    let ξ := m.app (𝟙 _)
    let M := QC.unit (Spec A)
    have hz : BHomotopy (m ≫ M.totalProj) := by
      have : Zariski (cyl (Spec A)) := by
        obtain ⟨_,⟨e'⟩⟩ := cylAffine A
        exact .of_iso e'
      exact hm.homotopy.bhomotopy.comp (total_homotopy (QC.unit_isLine _)).bhomotopy
    have lift (x : A) : ∃ s : B ⟶ A, ξ.1 ≫ s = 𝟙 A ∧ s ξ.2 = x := by
      obtain ⟨s,hs⟩ := (hm A).2 ⟨𝟙 A,x⟩
      have h : (cyl (Spec A)).map s ξ = _ :=
        (m.naturality s _).symm.trans hs
      exact ⟨s,congrArg Sigma.fst h, congrArg (fun z : cyl (Spec A) A => (z.2 : A)) h⟩
    obtain ⟨s,hs,z⟩ := lift 0
    obtain ⟨t,ht,o⟩ := lift 1
    refine ⟨B,hB,ξ.1,s,t,ξ.2,?_,hs,ht,z,o⟩
    have : Spec.map ξ.1 = m ≫ M.totalProj := ofPoint_app_id (m ≫ M.totalProj)
    exact this.symm ▸ hz.acyclic

end OAI.NumberTheory.Langlands.AG
