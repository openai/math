module

public import OAI.AlgebraicTopology.AugmentedSingular.AffineRealization
public import OAI.AlgebraicTopology.FaceSystem.TupleHomotopy
public import Mathlib.Topology.Homotopy.Equiv

namespace OAI

@[expose] public section

/-!
# Homotopy invariance with the explicit unnormalized convention (all simplices)

Develop the prism chain homotopy by natural coning of linear simplices.
-/
set_option autoImplicit false
noncomputable section
namespace AlgebraicTopology.AugmentedSingular
open ContinuousMap (Homotopic Homotopy)
open Set Function Topology TopologicalSpace AugmentedComplex FaceSystem FaceSystem.Tuple SimplexInterpolation
open scoped unitInterval
universe u v w w'
variable {k : Type u} [CommRing k]
variable {X : Type v} {Y : Type w} {Z : Type w'} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {n : ℕ}

lemma pushforward_comp (f : C(X, Y)) (g : C(Y, Z)) (x : ChainGroup k X n) : (mapChains g).f
    ((mapChains f).f x) = (mapChains (g.comp f)).f x :=
    congrArg (fun s => AugmentedComplex.Hom.f s x) (map_comp f g)

def cylinderMap (f : C(X, Y)) : C(I × X, I × Y) := (ContinuousMap.id I).prodMap f
def timeSlice (t : I) : C(X, I × X) := (ContinuousMap.const X t).prodMk (ContinuousMap.id _)
lemma cylinderMap_timeSlice (f : C(X, Y)) (t : I) : (cylinderMap f).comp (timeSlice t) =
    (timeSlice t).comp f := rfl
lemma cylinderMap_comp (f : C(X, Y)) (g : C(Y, Z)) : (cylinderMap g).comp
    (cylinderMap f) = cylinderMap (g.comp f) := rfl
lemma pushforward_timeSlice (f : C(X, Y)) (t : I) (x : ChainGroup k X n) :
    (mapChains (timeSlice t)).f ((mapChains f).f x) = (mapChains (cylinderMap f)).f
    ((mapChains (timeSlice t)).f x) :=
    (pushforward_comp f (timeSlice t) x).trans (pushforward_comp (timeSlice t) (cylinderMap f) x).symm

variable (k X)
abbrev tupleInclusion (t : I) : (complex k X).Hom (complex k (I × X)) := push (timeSlice t (X := X))
def tupleHomotopy : ChainHomotopy (tupleInclusion k X 1) (tupleInclusion k X 0) :=
 Fill.chainHomotopy _ _ (fun _ x => (0, x 0)) (by
   apply Tuple.ext_tupleMap; intro x; dsimp only [tupleInclusion]; rw [push_axis, push_axis]; exact congrArg _ (Subsingleton.elim ..))
variable {k X}
lemma tupleHomotopy_natural (f : C(X, Y)) (x : (complex k X).M n) : (push (cylinderMap f)).f
    ((tupleHomotopy k X).l x) = (tupleHomotopy k Y).l ((push f).f x) := by
  have a (t : I) : (tupleInclusion k X t).compose (push (cylinderMap f)) = (push f).compose (tupleInclusion k Y t) := Hom.ext _ _ fun _ y => (push_comp ..).trans (push_comp f (timeSlice t) y).symm
  exact Fill.homotopy_natural (tupleInclusion k X 1) (tupleInclusion k X 0) (fun _ x => (0, x 0)) (tupleInclusion k Y 1) (tupleInclusion k Y 0) (fun _ x => (0, x 0)) f (cylinderMap f) (fun _ _ => rfl) (a _) (a _) _

variable (k)
def universalPrism (n) := (SimplexInterpolation.prod cylinder (standard n)).realize.f ((tupleHomotopy k (Δ n)).l (Tuple.generator vertex))
variable {k}
def prism (n : ℕ) : ChainGroup k X n →ₗ[k] ChainGroup k (I × X) (n+1) :=
    linearExtension (fun x => (mapChains (cylinderMap x)).f (universalPrism k n))
lemma prism_basis (x : Simplex X n) : prism n (basis x) = (mapChains (cylinderMap x)).f
    (universalPrism k n) := linearExtension_basis (k := k) _ _
lemma prism_natural (f : C(X, Y)) (x : ChainGroup k X n) : (mapChains (cylinderMap f)).f
    (prism n x) = prism n ((mapChains f).f x) := by
  refine DFunLike.congr_fun (show (mapChains (cylinderMap f)).f ∘ₗ prism n=prism n ∘ₗ (mapChains f).f (k:=k) from ?_) x
  apply ext_on_simplices; intro x; simp only [LinearMap.comp_apply, prism_basis, pushforward_comp, cylinderMap_comp, map_basis]

variable {A : SimplexInterpolation X} (a : Associative A)
include a

lemma prism_realize (x : (complex k X).M n) : prism n (A.realize.f x) =
    (SimplexInterpolation.prod cylinder A).realize.f ((tupleHomotopy k X).l x) := by
  refine DFunLike.congr_fun (show prism n ∘ₗ A.realize.f=(SimplexInterpolation.prod cylinder A).realize.f ∘ₗ (tupleHomotopy k X).l from ?_) x
  apply Tuple.ext_tupleMap; intro y
  rw [LinearMap.comp_apply, LinearMap.comp_apply, realize_basis, prism_basis, universalPrism,
      respect (f := cylinderMap (A.κ y)) (SimplexInterpolation.Respect.prod _ _ (a n y)), tupleHomotopy_natural, push_axis,
      show (A.κ y) ∘ vertex = y from funext (A.map_vertex y)]

omit a
lemma timeSlice_realize (A : SimplexInterpolation X) (t : I) (x : (complex k X).M n) :
    (mapChains (timeSlice t)).f (A.realize.f x) = (SimplexInterpolation.prod cylinder A).realize.f
    ((tupleInclusion k X t).f x) :=
 SimplexInterpolation.respect (f := timeSlice t) (SimplexInterpolation.embed cylinder A _) _
include a
lemma prism_relation_zero (x : (complex k X).M 0) : (mapChains (timeSlice 1)).f
    (A.realize.f x)-(mapChains (timeSlice 0)).f (A.realize.f x) =
     (chain k (I × X)).d (prism 0 (A.realize.f x)) := by
  rw [timeSlice_realize A, timeSlice_realize A, prism_realize a, Hom.comm,←map_sub, (tupleHomotopy k X).homotopy_zero]
lemma prism_relation_succ (x : (complex k X).M (n+1)) : (mapChains (timeSlice 1)).f
    (A.realize.f x)-(mapChains (timeSlice 0)).f (A.realize.f x) =
     (chain k (I × X)).d (prism (n+1) (A.realize.f x))+prism n ((chain k X).d (A.realize.f x)) := by
  rw [timeSlice_realize A, timeSlice_realize A, prism_realize a, Hom.comm, Hom.comm, prism_realize a,←map_sub, (tupleHomotopy k X).homotopy_succ, map_add]
omit a

lemma universal (x : Simplex X n) : basis x = (mapChains x).f
    ((standard n).realize.f (Tuple.generator vertex) : ChainGroup k _ _) := by rw [realize_vertices, map_basis, ContinuousMap.comp_id]

def cylinderHomotopy : ChainHomotopy (mapChains (timeSlice 1 (X := X)) (k := k))
    (mapChains (timeSlice 0)) := by
  refine ⟨prism _, fun x => ?_, fun {n} x => ?_⟩
  · refine DFunLike.congr_fun (show (mapChains (timeSlice 1 (X:=X))).f-(mapChains (timeSlice 0)).f=(chain k _).d ∘ₗ prism 0 from ?_) x
    apply ext_on_simplices; intro x; rw [LinearMap.sub_apply, LinearMap.comp_apply, universal x, pushforward_timeSlice, pushforward_timeSlice,← prism_natural x, Hom.comm,← map_sub, prism_relation_zero associative_standard]
  refine DFunLike.congr_fun (show (mapChains (timeSlice 1 (X:=X))).f-(mapChains (timeSlice 0)).f=(chain k _).d ∘ₗ prism (n+1)+prism n ∘ₗ (chain k _).d from ?_) x
  apply ext_on_simplices; intro x; rw [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, universal x, pushforward_timeSlice, pushforward_timeSlice,← prism_natural x, Hom.comm, Hom.comm,←prism_natural x,←map_sub, prism_relation_succ associative_standard, map_add]

theorem map_eq_of_homotopic {f g : C(X, Y)} (h : Homotopic f g) :
    (mapChains f (k := k)).homologyMap n = (mapChains g).homologyMap n := by
  obtain ⟨t⟩ := h
  have w : (mapChains (timeSlice 0)).compose (mapChains (k := k) t.toContinuousMap) = mapChains f :=
    (map_comp ..).trans (congrArg _ (ContinuousMap.ext t.map_zero_left))
  have e : (mapChains (timeSlice 1)).compose (mapChains (k := k) t.toContinuousMap) = mapChains g :=
    (map_comp ..).trans (congrArg _ (ContinuousMap.ext t.map_one_left))
  rw [← w,← e, Hom.homologyMap_comp, Hom.homologyMap_comp, cylinderHomotopy.homologous]

-- for Hurewicz proof will also want prism computes equivalence up to d H d on paths
lemma homotopy_invariance {f : C(X, Y)} {g : C(Y, X)}
    (h : Homotopic (g.comp f) (ContinuousMap.id X)) :
   (mapChains g (k:=k)).homologyMap n ∘ₗ (mapChains f).homologyMap n=LinearMap.id := by rw [← Hom.homologyMap_comp,map_comp,map_eq_of_homotopic h,map_id,Hom.homologyMap_id]
lemma quasiIso_of_homotopy_inverse {f : C(X, Y)} {g : C(Y, X)}
    (h : Homotopic (g.comp f) (ContinuousMap.id X))
    (p : Homotopic (f.comp g) (ContinuousMap.id Y)) : (mapChains f (k := k)).QuasiIso := by
  intro n; let T : augmentedHomology k X n ≃ₗ[k] augmentedHomology k Y n := LinearEquiv.ofLinearMap ((mapChains (k:=k) f).homologyMap n) ((mapChains g).homologyMap n) (homotopy_invariance p) (homotopy_invariance h)
  exact T.bijective
end AlgebraicTopology.AugmentedSingular

end

end

end OAI
