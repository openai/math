import OAI.Geometry.ExoticSphere.Holonomy.DiskMoritaCriterion
import OAI.Geometry.ExoticSphere.Holonomy.SegalExtension

/-!
The Morita criterion extends a full diagram from disks when its labels are disk-generated and its
disk comparison is a Morita equivalence.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Holonomy
open OAI.CategoryTheory.DG _root_.CategoryTheory Category Functor OAI.CategoryTheory.DG.DGCat

variable {A : Atlas} {X Y R : SplitDiagram (AtlasContexts A.withDisk) DGCat}

private lemma from_iso_morita {a b c d : DGCat}
    {g : a ⟶ b} {h : c ⟶ d} {p : a ⟶ c} {q : b ⟶ d}
    (u : p ≫ h = g ≫ q) (hp : DKEquivalence p) (hq : DKEquivalence q)
    (hh : MoritaEquivalence g) : MoritaEquivalence h :=
  (WeakEq.right (weakEq_morita p |>.mpr hp.morita)).mp <| by
    rw [u]
    exact WeakEq.comp hh hq.morita

private lemma mora_plan {a b c : DGCat}
    {w : a ⟶ b} {g : b ⟶ c}
    (hw : DKEquivalence w) (hg : MoritaEquivalence g) : MoritaEquivalence (w ≫ g) :=
  WeakEq.comp ((weakEq_morita w).mpr hw.morita) ((weakEq_morita g).mpr hg)

attribute [local instance] DGCat.relativeDK

def GeneratedOnDisks (Y : SplitDiagram (AtlasContexts A.withDisk) DGCat) : Prop :=
  ∀ (y : AtlasContexts A.withDisk) (b : (Y.obj y).Obj),
    ∃ (x : AtlasContexts diskAtlas) (f : (morningAtlasContexts A A.base).obj x ⟶ y)
      (k : Active f), ∃ a, (Y.map k).obj a = b

lemma GeneratedOnDisks.ess (d : GeneratedOnDisks Y)
    (f : Y ⟶ R) (hf : WeakEq f)
    (g : X ⟶ R)
    (k : WeakEq (((includeDisk A A.base).pull DGCat).map g))
    (y : AtlasContexts A.withDisk) : EssSurjH₀ (g.app y) := by
  intro b
  obtain ⟨i, hi⟩ := (hf y).2 b
  obtain ⟨x, p, hp, j, rfl⟩ := d y i
  obtain ⟨l, hl⟩ := (k x).2 ((f.app _).obj j)
  refine ⟨(X.map hp).obj l, CategoryTheory.BigradedDG.Morita.BundledCategory.Isomorphic.trans ?_ hi⟩
  change (R.obj _).bundled.Isomorphic ((X.map hp ≫ g.app _).obj _) ((Y.map hp ≫ f.app _).obj _)
  rw [g.natural, f.natural]
  exact hl.map (quasiFunctor (R.map hp))

variable [PointwiseConservative DGCat] [ExtendsLeft DGCat] [Finality DGCat] [Saturated DGCat]
  [AdmitsExtension DGCat]

open OAI.CategoryTheory.DG.SplitDiagram

lemma DiskMoritaCriterion.extendedFromDisk (v : DiskMoritaCriterion A R.activeCat)
    (f : Y ⟶ R) (hf : ∀ y, QuasiFullyFaithful (f.app y))
    (x : (contextEnvironment A.withDisk).IsLocal Y.activeCat) (s : Y.Segal)
    (r : (contextEnvironment A.withDisk).IsLocal R.activeCat)
    (m : ∀ y, MoritaEquivalence (f.app ((morningAtlasContexts A A.base).obj y)))
    (d : GeneratedOnDisks Y) : ExtendedFromDisk A Y.activeCat := by
  let e := segalExtension DGCat A A.base
  let t := includeDisk A A.base
  have z : (contextEnvironment diskAtlas).IsLocal (t.pullObj Y).activeCat :=
    x.res (includeDisk_commutes A A.base)
  have n (y) : (e.η.app Y).app y ≫ (e.R.map f).app y =
      f.app y ≫ (e.η.app R).app y :=
    congrArg (fun g => g.app y) (e.η.naturality f).symm
  have k (y) : QuasiFullyFaithful ((e.R.map f).app y) := by
    apply QuasiFullyFaithful.right _ (DKEquivalence.morita (e.we_eta x y))
    rw [n]
    exact (hf y).comp (e.we_eta r y).1
  let h := e.counitLeg.app Y ≫ e.R.map f
  have g (y) : MoritaEquivalence (h.app ((morningAtlasContexts A A.base).obj y)) :=
    mora_plan (e.we_disk_restriction x y)
      (from_iso_morita (n _) (e.we_eta x _) (e.we_eta r _) (m y))

  have : WeakEq (e.counitLeg.app Y) := by
    apply AtlasContexts.test_spheres (X := e.E.obj (t.pullObj Y)) (Y := e.R.obj Y)
    · exact e.isLocal_E _
    · exact e.isLocal_R _
    · exact e.segal _ z (s.pull _)
    · have := (e.we_eta x).isIso
      exact (segal_dm (ho (e.η.app Y))).mp s
    · intro l
      refine ⟨QuasiFullyFaithful.left ?_ (k _), d.ess _ (e.we_eta x) _ (e.we_disk_restriction x) _⟩
      exact v _ _ ((forget _ _).map h) ((forget _ _).map (e.η.app R)) (e.extendedFromDisk z)
        (fun i => DKEquivalence.morita (e.we_eta r i.underlying))
        (fun i => g i.underlying) l
  have := this.isIso
  have := (e.we_eta x).isIso
  apply (ExtendedFromDisk.iso_iff (derivedForget (ho (e.η.app Y)))).mpr
  exact (e.extendedFromDisk z).wireTransport (derivedForget (ho (e.counitLeg.app Y)))

end Holonomy

end

end OAI.Geometry.ExoticSphere
