module

public import OAI.NumberTheory.Langlands.AG.Space
public import OAI.NumberTheory.Langlands.AG.FiniteType
public import OAI.NumberTheory.Langlands.AG.SmoothDefs
public import OAI.NumberTheory.Langlands.AG.MorphismsBasic
import OAI.NumberTheory.Langlands.AG.FrobeniusAbsolute
import OAI.NumberTheory.Langlands.AG.FrobAlg.Algebra
import OAI.NumberTheory.Langlands.AG.Cartesian
import OAI.NumberTheory.Langlands.AG.PerfectionScheme
import OAI.NumberTheory.Langlands.AG.PerfectEquiv.RootEquiv
import OAI.NumberTheory.Langlands.AG.Coordinates
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.Affine
import OAI.NumberTheory.Langlands.AG.AffSpace.Affine
import OAI.NumberTheory.Langlands.AG.ImageCover

/-!
# Frobenius morphism

Properties of the relative Frobenius (`rootProjHom`, untwisted
target convention): finiteness, flatness, degree formula.
-/

public section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG
open Space

section

variable {k : Type} [CommRing k] {X Y : Space k} {A : CommAlgCat.{0} k}
  (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]

private lemma proj_spec (A : CommAlgCat.{0} k) :
    (Spec A).rootProjHom p = (rootSpec p A).hom ≫ Spec.map (relFrobAlg p A) := by
  refine hom_ext (fun B x => CommAlgCat.hom_ext <| AlgHom.ext fun a => ?_)
  exact (map_pow x.hom a p).symm

private lemma proj_spec_integralMap (A : CommAlgCat.{0} k) :
    IntegralMap ((Spec A).rootProjHom p) := by
  rw [proj_spec]
  exact (.comp (.of_isIso _) ((integralMap_spec _).mpr (FrobAlg.integral p A)))

private lemma proj_base (P : MorProp k) [BaseStable P]
    {j : X ⟶ Y} (hj : Etale j) (hX : P (X.rootProjHom p)) :
    P (pb.snd (Y.rootProjHom p) j) :=
  BaseStable.factor P (hj.rootProj p) hX (pb.isPullback _ _) (𝟙 _) (Category.id_comp _)

private lemma proj_chart (P : MorProp k) [BaseStable P] [TargetLocal P] [IsScheme X]
    (h : ∀ ⦃A⦄ (s : X A), IsChart s → P ((Spec A).rootProjHom p)) :
    P (X.rootProjHom p) :=
  TargetLocal.of_chart P (relZariski _) (fun _ s hs => proj_base p P hs.etale (h s hs))

lemma representable_rootProjHom (X : Space k) [IsScheme X] :
    Representable (X.rootProjHom p) :=
  proj_chart p Representable (fun _ _ _ => (proj_spec_integralMap p _).representable)

lemma integralMap_rootProjHom (X : Space k) [IsScheme X]
    [TargetLocal (k := k) IntegralMap] :
    IntegralMap (X.rootProjHom p) :=
  proj_chart p IntegralMap (fun _ _ _ => proj_spec_integralMap p _)

lemma finiteMap_rootProjHom [TargetLocal (k := k) FiniteMap] (h : LocallyFiniteType (toPt X)) :
    FiniteMap (X.rootProjHom p) := by
  have := h.representable.scheme
  refine proj_chart p FiniteMap (fun A s hs => ?_)
  have := LocallyFiniteType.finiteType_chart h hs
  rw [proj_spec]
  exact .comp (.of_isIso _) ((finiteMap_spec _).mpr (FrobAlg.finite p k A))

lemma locallyFinitePresentation_rootProjHom (h : LocallyFinitePresentation (toPt X)) :
    LocallyFinitePresentation (X.rootProjHom p) := by
  have := h.representable.scheme
  refine proj_chart p LocallyFinitePresentation (fun A s hs => ?_)
  rw [proj_spec]
  refine Locally.comp (BaseStable.of_iso LocallyFinitePresentation _) (locally_spec.mpr ?_)
  change (pfrob A p).FinitePresentation
  have : (algebraMap k A).FinitePresentation :=
    (h.comp (BaseStable.of_iso LocallyFinitePresentation (ptIso k).hom)).onCharts s hs
  apply RingHom.FinitePresentation.of_comp_finiteType (algebraMap k A) _
    (.of_finitePresentation this)
  rw [FrobAlg.naturality]
  exact this.comp (.of_bijective (pfrobEquiv k p).bijective)

lemma flat_rootProjHom (h : Smooth (toPt X)) : Flat (X.rootProjHom p) := by
  have := h.representable.scheme
  have h' : Smooth (toPt X ≫ (ptIso k).hom) := h.comp (BaseStable.of_iso Smooth _)
  refine TargetLocal.of_open_at Flat (relZariski _) (fun x => ?_)
  obtain ⟨n, B, s, g, hs, hx, hg, -⟩ := Smooth.coordinates h' x
  refine ⟨_, ofPoint s, hs, (range_ptMap_ofPoint s).symm ▸ hx, proj_base p Flat hs.etale ?_⟩
  let A := AffSpace.Poly (baseAlg k) (Fin n)
  have ha : Flat ((Spec A).rootProjHom p) := by
    have := ZeroCast.algebra k (MvPolynomial (Fin n) k) p
    rw [proj_spec]
    exact Locally.comp (BaseStable.of_iso Flat _)
      (locally_spec.mpr (FrobAlg.poly_basis p k (Fin n)).flat)
  have he : Etale (g ≫ inv (AffSpace.ofSpec (baseAlg k) (Fin n))) :=
    hg.comp (BaseStable.of_iso Etale _)
  exact ha.base (he.rootProj p)

lemma ptDegree_eq_of_mono_field [IsScheme X] [IsScheme Y] (f : X ⟶ Y)
    (x : X.Pt) (y : Y.Pt) (h : ptMap f x = y)
    [Nontrivial A] [IsReduced A] (j : Spec A ⟶ X) [Mono j] (hj : ∀ q, ptMap j q = x)
    (a : residue y ⟶ A) (e : j ≫ f = Spec.map a ≫ ofResidue y) :
    ptDegree f x = degAlg a := by
  obtain ⟨s, rfl⟩ := (pointEquiv _ _).surjective j
  have hp (q) : point s q = x := by
    have := hj ((ptSpec A).symm q)
    rwa [pointEquiv_apply, ptMap_ofPoint, Homeomorph.apply_symm_apply] at this
  have : Mono (ofPoint s) := inferInstanceAs (Mono (pointEquiv _ _ s))
  have := residueLift_iso x s hp
  have he : residueMap f x y h ≫ residueLift x s hp = a := by
    apply residue_ext
    rw [map_comp, map_residueMap, ← f.naturality, map_residueLift]
    apply (pointEquiv _ _).injective
    rw [pointEquiv_apply, pointEquiv_apply, ofPoint_map, ← ofPoint_comp]
    exact e
  rw [ptDegree_eq f x y h, ← he, degAlg_comp (Field.toIsField _) (Field.toIsField _),
    degAlg_iso (residueLift ..), mul_one]

lemma dimCl_rootProjHom (x : (X.baseChange (rootTwist p)).Pt) :
    dimCl (ptMap (X.rootProjHom p) x) = dimCl x :=
  dimCl_of_closedEmbedding (PerfectEquiv.root_proj p X).isHomeomorph.isClosedEmbedding x

lemma rootProjHom_nat (f : X ⟶ Y) :
    f.baseChange (rootTwist p) ≫ Y.rootProjHom p =
    X.rootProjHom p ≫ f :=
  hom_ext (fun _ _ => (f.naturality _ _).symm)

omit [PerfectRing k p] in
private lemma deg_relFrob (A : CommAlgCat.{0} k) :
    degAlg (relFrobAlg p A) = FrobAlg.degree (pfrob A p) := by
  change FrobAlg.degree (relFrobAlg p A).hom.toRingHom = _
  exact congrArg (@FrobAlg.degree A A _ _) rfl

private lemma degree_rootProjHom [IsScheme X] (x : (X.baseChange (rootTwist p)).Pt) :
    ptDegree (X.rootProjHom p) x =
      FrobAlg.degree (pfrob (residue (ptMap (X.rootProjHom p) x)) p) := by
  let y := ptMap (X.rootProjHom p) x
  let g := (ofResidue y).baseChange (rootTwist p)
  let j := (rootSpec p (residue y)).inv ≫ g
  have : Mono g := (Space.mono_iff_injective _).mpr fun _ => app_injective (ofResidue y)
  have e : j ≫ X.rootProjHom p = Spec.map (relFrobAlg p (residue y)) ≫ ofResidue y := by
    unfold j g
    rw [Category.assoc, rootProjHom_nat, proj_spec, Category.assoc, Iso.inv_hom_id_assoc]
  have := (representable_rootProjHom p X).scheme
  have : IsReduced (restrictAlg (pfrob k p) (residue y)) := inferInstanceAs (IsReduced (residue y))
  have : Nontrivial (restrictAlg (pfrob k p) (residue y)) := inferInstanceAs (Nontrivial (residue y))
  rw [← deg_relFrob]
  refine ptDegree_eq_of_mono_field _ _ y rfl j (fun q => ?_) _ e
  apply (PerfectEquiv.root_proj p X).isHomeomorph.injective
  rw [← ptMap_comp, e, ptMap_comp, ptMap_ofResidue]

end

lemma ptDegree_rootProjHom {k : Type} [Field k] {X : Space k}
    (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
    (h : LocallyFiniteType (toPt X)) (x : (X.baseChange (rootTwist p)).Pt) :
    ptDegree (X.rootProjHom p) x = p ^ (dimCl x).toNat := by
  have := h.representable.scheme
  have h' := LocallyFiniteType.locallyFiniteExpansion h
  have := LocallyFiniteType.residue_essFiniteType h (ptMap (X.rootProjHom p) x)
  rw [degree_rootProjHom, ← dimCl_rootProjHom p, h'.dimCl_eq_trdeg]
  exact FrobAlg.degree_field p k _ (by rw [← h'.dimCl_eq_trdeg]; exact h'.dimCl_lt_top _)

end OAI.NumberTheory.Langlands.AG
