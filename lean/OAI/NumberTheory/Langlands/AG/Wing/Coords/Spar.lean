module

public import OAI.NumberTheory.Langlands.AG.Wing.Coords
public import OAI.NumberTheory.Langlands.AG.Dart
public import OAI.NumberTheory.Langlands.Subline.SublineDual

/-!
# Reading projective coordinates
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG
open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {X Y : Space k} {A B : CommAlgCat.{0} k}

namespace Wing
open QC
variable {ι : Type} [Finite ι]

def Coords.spar (a : Coords X ι) : a.L.dual.sheaf ⟶ mast X ι where
  app x l i := happ l ((a.v i).eval x)
  app_add _ _ _ := rfl
  app_smul _ _ _ := rfl
  naturality φ e l := funext fun i =>
    (congrArg _ ((a.v i).naturality φ e).symm).trans (happ_map φ e l _)

namespace Coords



variable (a : Coords X ι)

private abbrev liftLin := Finsupp.llift A A A ι

private lemma spar_dual (x : X A) (u) :
    liftLin (A := A) (a.spar.app x u) = ((freeLift a.v).appL x).dualMap u := by
  apply (liftLin (A := A)).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  exact funext fun i => congrArg (happ u) (freeLift_app a.v x i).symm

lemma spar_split (x : X A) : LeftSplit (a.spar.appL x) := by
  have := (a.L.isLine x).projective
  obtain ⟨g,e⟩ := Module.projective_lifting_property ((freeLift a.v).appL x)
    LinearMap.id ((surjective_freeLift _).mpr a.span x)
  refine ⟨g.dualMap.comp liftLin.toLinearMap, fun u => ?_⟩
  change g.dualMap (liftLin (a.spar.app x u)) = u
  rw [a.spar_dual]
  exact LinearMap.ext fun z => congrArg (happ u) (DFunLike.congr_fun e z)

def spur (x : X A) : Subline A (ι → A) :=
  .range (a.L.dual.isLine x) (a.spar_split x)


variable {a}
lemma Same.spur {b : Coords X ι} (h : a.Same b) (x : X A) :
    a.spur x = b.spur x := by
  obtain ⟨e,he⟩ := h
  symm
  refine (b.spur x).unique ?_
  rintro _ ⟨u,rfl⟩
  refine ⟨(e.hom.appL x).dualMap u,funext fun i => ?_⟩
  exact congrArg (happ u) (congrArg (·.eval x) (he i))

private def rake : (ι →₀ A) ≃ₗ[A] Module.Dual A (ι → A) :=
  (LinearEquiv.ofBijective _ (Module.bijective_dual_eval ..)).trans
    ((liftLin (A := A)).dualMap)

private def ideal (l : Subline A (ι → A)) : QuotientPoint A (ι →₀ A) 1 where
  kernel := (l.restrict.comp rake.toLinearMap).ker
  hasRank := l.rank.dual.equiv ((LinearMap.quotKerEquivOfSurjective (l.restrict.comp rake.toLinearMap)
    (l.surjective_restrict.comp rake.surjective)).symm)



private lemma ideal_inj : Function.Injective (ideal (ι := ι) (A := A)) := by
  intro l t h
  apply t.unique_restriction ⟨inferInstance,inferInstance⟩
  intro v
  obtain ⟨w,rfl⟩ := rake.surjective v
  change w ∈ (ideal t).kernel → w ∈ (ideal l).kernel
  rw [h]; exact id

variable (a)

private lemma ideal_spur (x : X A) :
    (ideal (a.spur x)).kernel = ((freeLift a.v).appL x).ker := by
  have := (a.L.isLine x).finite
  have := (a.L.isLine x).projective
  apply Submodule.ext
  intro w
  have e u : rake w (a.spar.app x u) = happ u ((freeLift a.v).app x w) :=
    DFunLike.congr_fun (a.spar_dual x u) w
  constructor
  · intro h
    change (a.spur x).restrict (rake w) = 0 at h
    apply (Module.bijective_dual_eval A _).1
    rw [map_zero]
    exact LinearMap.ext fun u => (e u).symm.trans (DFunLike.congr_fun h ⟨_,u,rfl⟩)
  · intro h
    apply LinearMap.ext
    rintro ⟨_,u,rfl⟩
    exact (e u).trans ((congrArg _ h).trans (map_zero _))


private lemma ideal_univ (x : ProjSpace X ι A) :
    ideal ((univ X ι).spur x) = x.pt := by
  refine QuotientPoint.ext ?_
  rw [ideal_spur]
  change ((freeLift (ProjSpace.coord X)).appL x).ker = x.pt.kernel
  rw [ProjSpace.freeLift_coord]
  exact Grass.ker_q x

/-- Fiberwise projective spokes classification. -/
lemma univ_spur (x : X A) (l : Subline A (ι → A)) :
    ∃! y : ProjSpace X ι A, y.base = x ∧ (univ X ι).spur y = l := by
  refine ⟨⟨x,ideal l⟩,⟨rfl,ideal_inj (ideal_univ _)⟩,?_⟩
  rintro ⟨_,d⟩ ⟨rfl,rfl⟩
  erw [ideal_univ]

/-- Any strictly nonzero vector appears. -/
lemma vector_univ {K : Type} [Field K] [Algebra k K] (x : X (CommAlgCat.of k K))
    (w : ι → K) (h : w ≠ 0) :
    ∃ y u, (ProjSpace.π X ι).app y = x ∧ (univ X ι).spar.app y u = w := by
  let f := LinearMap.toSpanSingleton K _ w
  have hs : LeftSplit f := by
    obtain ⟨j,hj⟩ := Function.ne_iff.mp h
    refine ⟨(w j)⁻¹ • LinearMap.proj j,fun z => ?_⟩
    exact show (w j)⁻¹ * (z * w j) = z by rw [mul_comm z,inv_mul_cancel_left₀ hj]
  obtain ⟨y,hy,e⟩ := (univ_spur x (Subline.range (HasRank.self K) hs)).exists
  have : w ∈ ((univ X ι).spur y).sub := e.symm ▸ ⟨1,one_smul K w⟩

  obtain ⟨u,hu⟩ := this
  exact ⟨y,u,hy,hu⟩

lemma vector_any [Nonempty ι] {K : Type} [Field K] [Algebra k K]
    (x : X (CommAlgCat.of k K)) (w : ι → K) :
    ∃ y u, (ProjSpace.π X ι).app y = x ∧ (univ X ι).spar.app y u = w := by
  by_cases h : w = 0
  · subst w
    obtain ⟨y,-,hy,-⟩ := vector_univ (ι:=ι) x 1 one_ne_zero
    exact ⟨y,0,hy, Hom.app_zero ..⟩
  exact vector_univ x w h

end OAI.NumberTheory.Langlands.AG.Wing.Coords
