import OAI.CategoryTheory.BigradedDG.Morita.CohomologyIsomorphisms
import OAI.CategoryTheory.DGCat.PerfectHullMap

/-!
Perfect completion is functorial for strict differential graded functors.
-/

namespace OAI.CategoryTheory.DGCat.PerfectHullFunctor.Naturality

noncomputable section
open OAI.Algebra.BigradedComplex Bigraded BigradedDG Function
open scoped BigOperators Classical

open TwistedComplex TwistedComplex.CountableHull
variable {A B C : DGCategory} (F : DGFunctor A B)

private theorem map_heq {u v : B.Obj} {w z : B.homComplex u u} (e : w = z) {a b : B.homComplex v v}
    (f : a = b) {m m' c c' n n' k k'} (X : Cochain)
   (U : Hom X ((twistCategory B).homComplex (⟨u, w, m, c⟩ : Twist B) (⟨v, a, n, k⟩ : Twist B)))
   (V : Hom X ((twistCategory B).homComplex (⟨u, z, m', c'⟩ : Twist B) (⟨v, b, n', k'⟩ : Twist B)))
   (x : ∀s, (show (B.homComplex u v) from U s) = V s) : U ≍ V := by
 subst z; subst b; apply heq_of_eq; exact CochainMap.eq_of_apply_eq x

lemma zeroTwist_natural :
    (twistMap F).comp (twistedShifts.ZeroTwist.inclusion _) =
      (twistedShifts.ZeroTwist.inclusion B).comp F := by
 apply DGFunctor.ext_cast (fun i => ?_) (fun a b => ?_)
 · change Twist.map F _ = _
   change (⟨F.obj i, F.map i i 0, _, _⟩ : Twist B) = ⟨F.obj i, 0, _, _⟩
   congr 1
   exact (F.map i i).map_zero
 · apply map_heq ((F.map a a).map_zero) ((F.map b b).map_zero) (A.homComplex a b)
   exact fun _ => rfl

open TwistedComplex.CountableHull.CountableFamily BigradedDG.Cochain

lemma singletonHom_natural {u v} (f : A.homComplex u v) :
    (sumMap F).map ((twistedShifts.Singleton.inclusion A).obj u)
      ((twistedShifts.Singleton.inclusion A).obj v) ((twistedShifts.Singleton.inclusion A).map u v
        f) = (twistedShifts.Singleton.inclusion B).map (F.obj u) (F.obj v) (F.map _ _ f) := by
 change CountableFamily.mapHom F (CountableFamily.singleton A u) (CountableFamily.singleton A v)
   (twistedShifts.Singleton.homMap A u v f) = _
 apply GradedProduct.ext; intro i
 erw [CountableFamily.eval_mapHom, twistedShifts.Singleton.eval_homMap, CountableFamily.mapColumn_inclusion]; rfl

lemma singleton_natural :
    (sumMap F).comp (twistedShifts.Singleton.inclusion A) =
      (twistedShifts.Singleton.inclusion B).comp F := by
 refine DGFunctor.ext' rfl (fun a b => heq_of_eq (CochainMap.eq_of_apply_eq
       (singletonHom_natural F)))

lemma shiftInclusion_natural :
    (shiftMap F).comp (shiftInclusion A) = (shiftInclusion B).comp F := rfl

private lemma twistedInclusion_natural :
    (twistedShiftMap F).comp (twistedShifts.inclusion A) = (twistedShifts.inclusion B).comp F := by
 calc
  _ = (((twistMap (sumMap (shiftMap F))).comp (twistedShifts.ZeroTwist.inclusion _))).comp ((twistedShifts.Singleton.inclusion (shiftClosure A)).comp (shiftInclusion A)) := rfl
  _ = _ := by rw [zeroTwist_natural]; change (twistedShifts.ZeroTwist.inclusion _).comp (((sumMap (shiftMap F)).comp (twistedShifts.Singleton.inclusion (shiftClosure A))).comp (shiftInclusion A))=_; rw [singleton_natural]; change (twistedShifts.ZeroTwist.inclusion _).comp ((twistedShifts.Singleton.inclusion _).comp ((shiftMap F).comp (shiftInclusion A)))=_; rw [shiftInclusion_natural]; rfl

lemma perfectHullInclusion_natural :
    (perfectHull.map F).comp (perfectHull.inclusion A) = (perfectHull.inclusion B).comp F := by
 refine DGFunctor.ext_cast (perfectHull.inclusion_natural F) ?_
 intro a b
 suffices h : ∀ (V W : DGFunctor A (twistedShifts B)), V = W → HEq (V.map a b) (W.map a b) by
   exact h _ _ (twistedInclusion_natural F)
 rintro H _ rfl; rfl

end

end OAI.CategoryTheory.DGCat.PerfectHullFunctor.Naturality

namespace OAI.CategoryTheory

noncomputable section
open OAI.Algebra.BigradedComplex BigradedDG _root_.CategoryTheory
namespace DGCat.PerfectHullFunctor
open TwistedComplex TwistedComplex.CountableHull
section reuse
variable {A B C : DGCategory} (F : DGFunctor A B) (G : DGFunctor B C)
namespace Functoriality
open TwistedComplex.CountableHull.CountableFamily BigradedDG.Cochain

lemma shiftMap_comp : shiftMap (G.comp F) = (shiftMap G).comp (shiftMap F) := rfl

lemma twistMap_comp : twistMap (G.comp F) = (twistMap G).comp (twistMap F) := rfl

set_option maxHeartbeats 900000 in
private lemma mapColumn_comp (x : CountableFamily A) (a) :
    (mapColumn (G.comp F) x a) = (mapColumn G (CountableFamily.map F x) (F.obj a)).comp
      (mapColumn F x a) := by
 refine CochainMap.eq_of_apply_eq (fun y => ?_)
 induction y using Coprod.induction with
 | _zero=> erw [CochainMap.map_zero]
 | _add x y p q=> erw [CochainMap.map_add,CochainMap.map_add,p,q];rfl

 | _put i y=>
    erw [mapColumn_inclusion]
    change Coprod.put _ i _ = (mapColumn G (CountableFamily.map F x) (F.obj a))
      (mapColumn F x a (Coprod.put _ i y))
    erw [mapColumn_inclusion F, mapColumn_inclusion G]; rfl

lemma mapHom_comp (a b x) :
    CountableFamily.mapHom (G.comp F) a b x = CountableFamily.mapHom G _ _
      (CountableFamily.mapHom F a b x) := by
 apply GradedProduct.ext; intro i
 erw [CountableFamily.eval_mapHom, CountableFamily.eval_mapHom, mapColumn_comp]; rfl

lemma sumMap_comp : sumMap (G.comp F) = (sumMap G).comp (sumMap F) := by
 refine DGFunctor.ext' rfl ?_
 intro a b; apply heq_of_eq; exact CochainMap.eq_of_apply_eq (Functoriality.mapHom_comp F G a b)

lemma twistedShiftMap_comp :
    twistedShiftMap (G.comp F) = (twistedShiftMap G).comp (twistedShiftMap F) := by
  rw [twistedShiftMap, shiftMap_comp, sumMap_comp, twistMap_comp];rfl

private theorem hom_heq {A B : DGCategory} (F G : DGFunctor A B) (q : F = G) a b :
    HEq (F.map a b) (G.map a b) := q ▸ HEq.rfl

theorem perfectHullMap_comp :
    perfectHull.map (G.comp F) = (perfectHull.map G).comp (perfectHull.map F) := by
 refine DGFunctor.ext_cast (fun i => ?_) ?_
 · apply Subtype.ext
   exact congrArg (fun Y : DGFunctor _ _ => Y.obj i.val) (twistedShiftMap_comp F G)
 · intro a b
   exact hom_heq _ _ (twistedShiftMap_comp F G) a.val b.val

end Functoriality
end reuse
namespace Functoriality
open TwistedComplex.CountableHull.CountableFamily BigradedDG.Cochain
variable (A : DGCategory)

lemma shiftMap_id : shiftMap (DGFunctor.id A) = DGFunctor.id _ := rfl

lemma twistMap_id : twistMap (DGFunctor.id A) = DGFunctor.id _ := rfl

private lemma mapColumn_id (x : CountableFamily A) (a) :
    (mapColumn (DGFunctor.id A) x a) = Cochain.id _ := by
 refine CochainMap.eq_of_apply_eq (fun y => ?_)
 induction y using Coprod.induction with
 | _zero=> erw [CochainMap.map_zero]
 | _add x y p q=> rw [CochainMap.map_add,p,q];rfl
 | _put i y=> erw [mapColumn_inclusion];rfl

lemma sumMap_id : sumMap (DGFunctor.id A) = DGFunctor.id _ := by
 refine DGFunctor.ext' rfl (fun a b => heq_of_eq ?_)
 refine CochainMap.eq_of_apply_eq (fun x => ?_)
 apply GradedProduct.ext; intro i
 erw [CountableFamily.eval_mapHom, mapColumn_id];rfl

lemma twistedShiftMap_id : twistedShiftMap (DGFunctor.id A) = DGFunctor.id _ := by
  rw [twistedShiftMap, shiftMap_id, sumMap_id, twistMap_id];rfl

theorem perfectHullMap_id : perfectHull.map (DGFunctor.id A) = DGFunctor.id (perfectHull A) := by
 refine DGFunctor.ext_cast (fun i => ?_) ?_
 · apply Subtype.ext
   exact congrArg (fun Y : DGFunctor _ _ => Y.obj i.val) (twistedShiftMap_id A)
 · intro a b
   exact hom_heq _ _ (twistedShiftMap_id A) a.val b.val

end Functoriality

end DGCat.PerfectHullFunctor

namespace DG

open _root_.OAI.CategoryTheory.DG.DGCat DGCat.PerfectHullFunctor.Functoriality

/-- The inclusion in the perfect hull is natural. -/
def Perf : DG.DGCat ⥤ DG.DGCat where
  obj A := A.bundled.perf.dgCategory
  map := OAI.CategoryTheory.DGCat.TwistedComplex.CountableHull.perfectHull.map
  map_id := perfectHullMap_id
  map_comp := perfectHullMap_comp

def etaPerf : 𝟭 _ ⟶ Perf where
  app A := A.bundled.inject
  naturality _ _ f := (OAI.CategoryTheory.DGCat.PerfectHullFunctor.Naturality.perfectHullInclusion_natural f).symm

end DG
namespace BigradedDG.Morita.BundledCategory

open DG

variable {S T : BundledCategory}

def perfMap (F : S ⥤₀ T) : S.perf ⥤₀ T.perf :=
  Perf.map (show S.dgCategory ⟶ T.dgCategory from F)

theorem inject_natural (F : S ⥤₀ T) :
    T.inject.comp F = (perfMap F).comp S.inject :=
  etaPerf.naturality (show S.dgCategory ⟶ T.dgCategory from F)

end BigradedDG.Morita.BundledCategory

end

end OAI.CategoryTheory
