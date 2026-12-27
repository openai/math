module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.WeilBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Continuous
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SelmerSha
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.GalRes
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.LowDegree
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GalPoints
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalMackey
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Shapiro

/-!
# Restriction of scalars and Tate–Shafarevich groups
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Function _root_.CategoryTheory CategoryTheory
open scoped RepNotation

namespace BSD.Common

namespace CRep

variable {R G : Type} [CommRing R] [Group G] [TopologicalSpace G]

private def isoDiscrete {M N : CRep R G} [DiscreteTopology M] [DiscreteTopology N]
    (e : M.ρ ≃ᵣ N.ρ) : M ≅ N where
  hom := ⟨e.toLinearMap, fun g => DFunLike.congr_fun (e.isIntertwining' g),
    continuous_of_discreteTopology⟩
  inv := ⟨e.symm.toLinearMap, fun g => DFunLike.congr_fun (e.symm.isIntertwining' g),
    continuous_of_discreteTopology⟩
  hom_inv_id := hom_ext e.left_inv
  inv_hom_id := hom_ext e.right_inv

public lemma evalShapiro {H : Type} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [IsTopologicalGroup G]
    (φ : H →ₜ* G) (hφ : Topology.IsOpenEmbedding φ)
    {M : CRep R G} {N P : CRep R H}
    (e : M ≅ N.coind φ hφ) (u : M.res φ ⟶ P) (v : P ⟶ N)
    (h : e.hom.res φ ≫ coindEval φ hφ N = u ≫ v) :
    Bijective (v.H1.comp (mapH1 φ u)) := by
  let p := coindEval φ hφ N
  rw [← mapH1_square φ e.hom v u p h]
  change Bijective (mapH1 φ p ∘ h1Congr e)
  refine Bijective.comp ?_ (h1Congr e).bijective
  have hp : IsIso (mapH φ p 1) := by
    change IsIso (HomologicalComplex.homologyMap (N.shapiro φ hφ) 1)
    infer_instance
  let Y := N.coind φ hφ
  have eq : ⇑(mapH1 φ p) = N.h1Equiv ∘ (mapH φ p 1) ∘ Y.h1Equiv.symm :=
    funext fun c => by simp [Y, ← h1Equiv_symm_map]
  exact eq.symm ▸ N.h1Equiv.bijective.comp
    ((ConcreteCategory.bijective_of_isIso _).comp Y.h1Equiv.symm.bijective)

end CRep

namespace GS

variable {K L : Type} [Field K] [Field L] [Algebra K L]

section H1

variable {A B C : GS K} [A.LocallyFiniteType] [B.LocallyFiniteType] [C.LocallyFiniteType]

private def h1 : (A ⟶ B) →+ A.galPts.H1 →ₗ[ℤ] B.galPts.H1 :=
  CRep.h1Hom.toAddMonoidHom.comp onGalPtsHom

lemma h1_comp (u : A ⟶ B) (v : B ⟶ C) (x) :
    h1 (u ≫ v) x = h1 v (h1 u x) :=
  DFunLike.congr_fun (CRep.Hom.H1_comp u.onGalPts v.onGalPts) x

lemma h1_id (x) : h1 (𝟙 A) x = x :=
  DFunLike.congr_fun CRep.Hom.H1_id x

lemma detect {I : Type} [Finite I] {X : I → GS K}
    [∀ i, (X i).LocallyFiniteType] (e : A ≅ GS.pi X) (x)
    (h : ∀ i, h1 (e.hom ≫ piπ X i) x = 0) : x = 0 := by
  let := Fintype.ofFinite I
  have hs : ∑ i, (e.hom ≫ piπ X i) ≫ piι X i ≫ e.inv = 𝟙 A := by
    simp only [Category.assoc e.hom, ← Preadditive.comp_sum,
      ← Category.assoc (piπ X _), ← Preadditive.sum_comp, pi_total]
    simp
  rw [← h1_id x, ← hs, map_sum, LinearMap.sum_apply]
  exact Finset.sum_eq_zero (fun i _ => by rw [h1_comp, h, map_zero])

lemma h1_nat (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L) (u : A ⟶ B) (x) :
    B.galResH1 i (h1 u x) = h1 (u.bc (algebraMap K L)) (A.galResH1 i x) :=
  galResH1_natural A i u x

end H1

section

variable {F T : Type} [Field F] [Field T]
    [Algebra K F] [Algebra L T] [Algebra F T]

local notation "a" => algebraMap K F
local notation "b" => algebraMap L T
local notation "d" => algebraMap F T

lemma square_aux
    (Y : GS K) (X : GS L) (Z : GS F)
    [Y.LocallyFiniteType] [X.LocallyFiniteType] [Z.LocallyFiniteType]
    (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
    (j : AlgebraicClosure L →ₐ[L] AlgebraicClosure T)
    (k : AlgebraicClosure K →ₐ[K] AlgebraicClosure F)
    (l : AlgebraicClosure F →ₐ[F] AlgebraicClosure T)
    (h : (b).comp (algebraMap K L) = (d).comp a)
    (p : Y.bc (algebraMap K L) ⟶ X)
    (q : Y.bc a ⟶ Z)
    (r : Z.bc d ⟶ X.bc b)
    (u : Y.bc ((d).comp a) ⟶ X.bc b)
    (hp : eqToHom (congrArg Y.bc h).symm ≫ p.bc b = u)
    (hq : q.bc d ≫ r = u)
    (x) :
    X.galResH1 j (h1 p (Y.galResH1 i x)) =
      h1 r (Z.galResH1 l (h1 q (Y.galResH1 k x))) := by
  let : Algebra K T := ((d).comp a).toAlgebra
  have : IsScalarTower K F T := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower K L T := IsScalarTower.of_algebraMap_eq' h.symm
  let e : (Y.bc a).bc d = (Y.bc (algebraMap K L)).bc b :=
    (congrArg Y.bc h.symm :)
  have sq :
      (Y.bc (algebraMap K L)).galResH1 j (Y.galResH1 i x) =
        h1 (eqToHom e) ((Y.bc a).galResH1 l (Y.galResH1 k x)) :=
    galResH1_square Y i j k l x
  have comp : eqToHom e ≫ p.bc b = q.bc d ≫ r := hp.trans hq.symm
  rw [h1_nat, h1_nat, sq, ← h1_comp, comp, h1_comp]

end

section Fields

variable [FiniteDimensional K L]

section Eval

variable [PerfectField K]
  (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
  (X : GS L) [X.FiniteType]

private def evalH1 : (X.res K).galPts.H1 →+ X.galPts.H1 :=
  (h1 (X.resEval K)).toAddMonoidHom.comp ((X.res K).galResH1 i)

lemma evalH1_bijective [PerfectField L] : Bijective (evalH1 i X) := by
  have ho := GalAbs.restrict_isOpenEmbedding i
  have := CRep.discrete_coind _ ho X.galPts
  let e : (X.res K).galPts ≅ X.galPts.coind _ ho :=
    CRep.isoDiscrete (X.resGeometric i)
  refine CRep.evalShapiro _ ho e ((X.res K).galPtsRes i) (X.resEval K).onGalPts ?_
  exact CRep.hom_ext fun _ => rfl


lemma evalH1_apply (x) : evalH1 i X x = h1 (X.resEval K) ((X.res K).galResH1 i x) :=
  rfl

variable {F T : Type} [Field F] [Field T]

lemma eqToHom_eval (f : K →+* T) (g : L →+* T) (h : g.comp (algebraMap K L) = f) :
    eqToHom (congrArg (X.res K).bc h).symm ≫ (X.resEval K).bc g = X.resCoord f g h := by
  subst f
  rw [eqToHom_refl, Category.id_comp, resCoord_eq]

variable [Algebra K F] [Algebra L T] [Algebra F T]
    [PerfectField F] [FiniteDimensional F T]

local notation "a" => algebraMap K F
local notation "b" => algebraMap L T
local notation "d" => algebraMap F T

lemma square
    (j : AlgebraicClosure L →ₐ[L] AlgebraicClosure T)
    (k : AlgebraicClosure K →ₐ[K] AlgebraicClosure F)
    (l : AlgebraicClosure F →ₐ[F] AlgebraicClosure T)
    (h : (b).comp (algebraMap K L) = (d).comp a)
    (x) :
    X.galResH1 j (evalH1 i X x) =
      evalH1 l (X.bc b) (h1 (X.resBCMap a b h) ((X.res K).galResH1 k x)) := by
  rw [evalH1_apply, evalH1_apply]
  exact square_aux (X.res K) X ((X.bc b).res F) i j k l h
    (X.resEval K) (X.resBCMap a b h) ((X.bc b).resEval F) (X.resCoord _ _ h)
    (eqToHom_eval X _ _ h) (resBCMap_resEval X _ _ h) x

end Eval

variable {F I : Type} [Field F] [Algebra K F] [PerfectField K] [PerfectField F]
    [Finite I] {T : I → Type} [∀ a, Field (T a)] [∀ a, Algebra L (T a)]
    [∀ a, Algebra F (T a)] [∀ a, FiniteDimensional F (T a)]
    [∀ a, PerfectField (T a)]

lemma eval_detect
    (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
    (X : GS L) [X.FiniteType]
    (k : AlgebraicClosure K →ₐ[K] AlgebraicClosure F)
    (j : ∀ a : I, AlgebraicClosure L →ₐ[L] AlgebraicClosure (T a))
    (h : RingPushout (algebraMap K L) (algebraMap K F)
      (.pi fun a => algebraMap L (T a)) (.pi fun a => algebraMap F (T a))) (x) :
    (X.res K).galResH1 k x = 0 ↔ ∀ a, X.galResH1 (j a) (evalH1 i X x) = 0 := by
  let l a := GalAbs.lift F (T a)
  have s a := square i X (j a) k (l a) (h.pi_comm a) x
  constructor
  · intro hx a
    rw [s, hx, map_zero, map_zero]
  · intro hx
    refine detect (X.resPiBC h) _ (fun a => ?_)
    rw [resPiBC_π]
    apply (evalH1_bijective (l a) _).injective
    rw [← s, map_zero]
    exact hx a

end Fields

variable [NumberField K] [NumberField L] [Places K] [Places L]
    (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
    (X : GS L) [X.FiniteType]

lemma loc_detect (v : Place K) {I : Type} {w : I → Place L}
    (h : Above v w) (x) :
    (X.res K).galLocH1 v x = 0 ↔ ∀ a, X.galLocH1 (w a) (evalH1 i X x) = 0 := by
  let := fun a => (w a).completionAlg (h.below a)
  have ht a := (w a).isCompletionTower (h.below a)
  have hf a := (ht a).finiteDimensional
  have := h.finite
  exact eval_detect i X v.prolong (fun a => (w a).prolong) (h.pushout ht) x

lemma eval_sha (x) : x ∈ (X.res K).sha ↔ evalH1 i X x ∈ X.sha := by
  rw [mem_sha_iff, mem_sha_iff]
  constructor
  · intro h w
    exact (loc_detect i X _ (Above.fiber L (w.below K)) x).mp (h _) ⟨w,rfl⟩
  · intro h v
    exact (loc_detect i X _ (Above.fiber L v) x).mpr (fun _ => h _)

public theorem mem_resSha_iff (x) :
    x ∈ (X.res K).sha ↔
      (X.resEval K).onGalPts.H1 ((X.res K).galResH1 i x) ∈ X.sha :=
  eval_sha i X x

public theorem exists_resSha_impl :
    ∃ e : (X.res K).Sha ≃+ X.Sha, ∀ x, (e x).val =
      (X.resEval K).onGalPts.H1 ((X.res K).galResH1 i x.val) := by
  let e := AddEquiv.ofBijective _ (evalH1_bijective i X)
  exact ⟨{ toEquiv := e.toEquiv.subtypeEquiv (eval_sha i X)
           map_add' := fun x y => Subtype.ext (map_add e x.val y.val) },
    fun _ => rfl⟩

end GS

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
