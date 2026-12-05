module

public import OAI.AlgebraicTopology.AugmentedSingular.Prism
public import OAI.AlgebraicTopology.AugmentedSingular.BarycentricSubdivision
public import OAI.AlgebraicTopology.AugmentedSingular.RelativeChains

namespace OAI

@[expose] public section

/-!
Barycentric subdivision is chain homotopic to the identity through a homotopy preserving
chains supported on each subspace.
-/
set_option autoImplicit false
noncomputable section
namespace AlgebraicTopology.AugmentedSingular.Subdivide
open Set Function Topology TopologicalSpace AugmentedComplex AugmentedComplex.Subcomplex FaceSystem FaceSystem.Tuple SimplexInterpolation
universe u v w w'
variable {k : Type u} [CommRing k]
variable {X : Type v} {Y : Type w} {Z : Type w'} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {n m : ℕ}

section
variable (y : ChainGroup k (Δ n) m)
def applyUniversalChain : ChainGroup k X n →ₗ[k] ChainGroup k X m :=
    linearExtension (fun x => (mapChains x).f y)
lemma universalChain_basis (x : Simplex X n) : applyUniversalChain y (basis x) =
    (mapChains x).f y := linearExtension_basis _ _
lemma universalChain_natural (f : C(X, Y)) (x : ChainGroup k X n) : (mapChains f).f
    (applyUniversalChain y x) = applyUniversalChain y ((mapChains f).f x) := by
 refine DFunLike.congr_fun (show (mapChains f).f ∘ₗ applyUniversalChain y=applyUniversalChain y ∘ₗ (mapChains f).f from ?_) x
 apply ext_on_simplices; intro x; simp only [LinearMap.comp_apply, universalChain_basis, map_basis, pushforward_comp]
lemma applyUniversalChain_supported (S : Set X) : (supportedComplex k S).S (n := n) ≤
    ((supportedComplex k S).S).comap (applyUniversalChain y) := by
 apply supported_le_of_generators S; intro x hx; rw [Submodule.mem_comap, universalChain_basis]; apply (push_target x y).mono
 rintro _ ⟨x, rfl⟩; exact hx _
end
variable (k)
def universalSubdivision (n) : ChainGroup k (Δ n) n :=
    (standard n).realize.f ((tupleSubdivision (standard n)).f (Tuple.generator vertex))
def universalHomotopy (n) : ChainGroup k (Δ n) (n+1) :=
    (standard n).realize.f ((tupleHomotopy (standard n)).l (Tuple.generator vertex))
variable {k}
def subdivide (n) : ChainGroup k X n →ₗ[k] ChainGroup k X n :=
    applyUniversalChain (universalSubdivision k n)
def homotopyMap (n) : ChainGroup k X n →ₗ[k] ChainGroup k X (n+1) :=
    applyUniversalChain (universalHomotopy k n)
lemma subdivide_move (f : C(X, Y)) (x : ChainGroup k X n) : (mapChains f).f
    (subdivide n x) = subdivide n ((mapChains f).f x) := universalChain_natural ..
lemma homotopy_natural (f : C(X, Y)) (x : ChainGroup k X n) : (mapChains f).f
    (homotopyMap n x) = homotopyMap n ((mapChains f).f x) := universalChain_natural ..

variable {A : SimplexInterpolation X} (s : Associative A)
include s
lemma subdivide_realize (x : (complex k X).M n) : subdivide n (A.realize.f x) = A.realize.f
    ((tupleSubdivision A).f x) := by
 refine DFunLike.congr_fun (show subdivide n ∘ₗ A.realize.f=A.realize.f ∘ₗ (tupleSubdivision A (k:=k)).f from ?_) x
 apply Tuple.ext_tupleMap; intro a; rw [LinearMap.comp_apply, LinearMap.comp_apply, realize_basis, subdivide, universalChain_basis, universalSubdivision, respect (f := A.κ a) (s n a), tupleSubdivision_natural_apply _ _ (s n a), push_axis, show (A.κ a) ∘ vertex = a from funext (A.map_vertex a)]
lemma homotopy_realize (x : (complex k X).M n) : homotopyMap n (A.realize.f x) = A.realize.f
    ((tupleHomotopy A).l x) := by
 refine DFunLike.congr_fun (show homotopyMap n ∘ₗ A.realize.f=A.realize.f ∘ₗ (tupleHomotopy A (k:=k)).l from ?_) x
 apply Tuple.ext_tupleMap; intro a; rw [LinearMap.comp_apply, LinearMap.comp_apply, realize_basis, homotopyMap, universalChain_basis, universalHomotopy, respect (f := A.κ a) (s n a), tupleHomotopy_move _ _ (s n a), push_axis, show (A.κ a) ∘ vertex = a from funext (A.map_vertex a)]
omit s

lemma basis_eq_pushforward (x : Simplex X n) : basis x = (mapChains x).f
    ((standard n).realize.f (Tuple.generator vertex) : ChainGroup k _ _) := by rw [realize_vertices, map_basis, ContinuousMap.comp_id]

def subdivisionMap : Hom (chain k X) (chain k X) := by
 refine ⟨subdivide _,fun {n} x => DFunLike.congr_fun (show (chain k X).d ∘ₗ subdivide (n+1)=subdivide n ∘ₗ (chain k X).d from ?_) x⟩
 apply ext_on_simplices; intro x
 rw [LinearMap.comp_apply, LinearMap.comp_apply, basis_eq_pushforward x,← subdivide_move, Hom.comm, Hom.comm,← subdivide_move, Hom.comm, subdivide_realize associative_standard, subdivide_realize associative_standard, Hom.comm, Hom.comm]

-- `I-tupleSubdivision`
include s
lemma homotopy_relation_zero (x : (complex k X).M 0) : A.realize.f x-subdivide 0
    (A.realize.f x) = (chain k X).d (homotopyMap 0 (A.realize.f x)) := by
 rw [subdivide_realize s, homotopy_realize s, Hom.comm,← map_sub]; exact congrArg (fun z => A.realize.f z) ((tupleHomotopy A).homotopy_zero x)
lemma homotopy_relation_succ (x : (complex k X).M (n+1)) : A.realize.f x-subdivide (n+1)
    (A.realize.f x) = (chain k X).d (homotopyMap (n+1) (A.realize.f x))+homotopyMap n
    ((chain k X).d (A.realize.f x)) := by
 rw [subdivide_realize s, homotopy_realize s, Hom.comm, Hom.comm, homotopy_realize s,← map_sub,←map_add]; exact congrArg (fun z => A.realize.f z) ((tupleHomotopy A).homotopy_succ x)
omit s

def subdivisionHomotopy : ChainHomotopy (Hom.id (chain k X)) subdivisionMap := by
 refine ⟨homotopyMap _,fun x => DFunLike.congr_fun (show LinearMap.id-subdivide 0=(chain k X).d ∘ₗ homotopyMap 0 from ?_) x,
                 fun {n} x => DFunLike.congr_fun (show LinearMap.id-subdivide (n+1)=(chain k X).d ∘ₗ homotopyMap (n+1)+homotopyMap n ∘ₗ (chain k X).d from ?_) x⟩
 · apply ext_on_simplices; intro x; rw [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, basis_eq_pushforward x,←subdivide_move,←homotopy_natural, Hom.comm,← map_sub, homotopy_relation_zero associative_standard]
 apply ext_on_simplices; intro x; rw [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
   basis_eq_pushforward x,←subdivide_move,←homotopy_natural, Hom.comm, Hom.comm,←homotopy_natural,← map_sub, homotopy_relation_succ associative_standard, map_add]

lemma subdivide_carry (A : Set X) : MapsInto (supportedComplex k A) (supportedComplex k A) subdivisionMap := fun n => applyUniversalChain_supported (universalSubdivision k n) A
lemma subdivisionHomotopy_keeps (A : Set X) : ChainHomotopy.PreservesSubcomplex subdivisionHomotopy (supportedComplex k A) (supportedComplex k A) := fun n => applyUniversalChain_supported (universalHomotopy k n) A

lemma preserves_sum {A B : Subcomplex (chain k X)} (a : A.MapsInto A subdivisionMap)
    (b : B.MapsInto B subdivisionMap) : (A.plus B).MapsInto (A.plus B) subdivisionMap := by
 rintro n x h; obtain ⟨x, hx, y, hy, rfl⟩ := (A.mem_plus B).mp h
 rw [Submodule.mem_comap, map_add]; exact (A.mem_plus B).mpr ⟨_, a n hx, _, b n hy, rfl⟩
lemma homotopy_preserves_sum {A B : Subcomplex (chain k X)}
    (a : subdivisionHomotopy.PreservesSubcomplex A A)
    (b : subdivisionHomotopy.PreservesSubcomplex B B) : subdivisionHomotopy.PreservesSubcomplex
    (A.plus B) (A.plus B) := by
 rintro n x h; obtain ⟨x, hx, y, hy, rfl⟩ := (A.mem_plus B).mp h
 rw [Submodule.mem_comap, map_add]; exact (A.mem_plus B).mpr ⟨_, a n hx, _, b n hy, rfl⟩

def iterateSubdivision : ℕ → Hom (chain k X) (chain k X)
  | 0 => Hom.id _
  | t+1 => (iterateSubdivision t).compose subdivisionMap
lemma iterateSubdivision_succ (x : ChainGroup k X n) (t) :
    (iterateSubdivision (t+1)).f x = subdivide n
    ((iterateSubdivision t).f x) := by rw [iterateSubdivision]; rfl
lemma iterateSubdivision_mapsInto {A : Subcomplex (chain k X)} (a : A.MapsInto A subdivisionMap)
    (t) : MapsInto A A (iterateSubdivision t) := by
 induction t with | zero => rw [iterateSubdivision]; exact fun n _ hx => hx | succ t ih => rw [iterateSubdivision]; exact MapsInto.comp ih a
def iteratedHomotopy : ∀ t, ChainHomotopy (Hom.id _) (iterateSubdivision (k := k) (X := X) t)
 | 0 => by rw [iterateSubdivision]; exact ⟨0, fun x => by rw [LinearMap.zero_apply, map_zero, sub_self], fun x => by rw [LinearMap.zero_apply, LinearMap.zero_apply, map_zero, add_zero, sub_self]⟩
 | t+1 => (iteratedHomotopy t).trans (by rw [iterateSubdivision]; exact ChainHomotopy.pre (g := subdivisionMap) subdivisionHomotopy (iterateSubdivision t))
-- actually avoid use PreservesSubcomplex rewind via iterate ChainHomotopy in sub/rel algebra on homologyMap
lemma identity_preserves (A : Subcomplex (chain k X)) : MapsInto A A (.id _) := fun _ => le_rfl
lemma iterateSubdivision_subcomplex_homology {A : Subcomplex (chain k X)}
    (a : MapsInto A A subdivisionMap) (b : subdivisionHomotopy.PreservesSubcomplex A A) (t) :
    (subcomplexMap (iterateSubdivision_mapsInto a t)).homologyMap n=LinearMap.id := by
 induction t with
 | zero => simp only [iterateSubdivision]; rw [subcomplexMap_ident, Hom.homologyMap_id]
 | succ t ih =>
   simp only [iterateSubdivision]
   have h := subcomplexMap_dec (iterateSubdivision_mapsInto a t) (q := a); rw [← h, Hom.homologyMap_comp, ih, ←(subdivisionHomotopy.restrictHomotopy (identity_preserves _) a b).homologous, subcomplexMap_ident, Hom.homologyMap_id]; rfl
lemma iterateSubdivision_relative_homology {A : Subcomplex (chain k X)}
    (a : MapsInto A A subdivisionMap) (b : subdivisionHomotopy.PreservesSubcomplex A A) (t) :
    (relativeMap (iterateSubdivision_mapsInto a t)).homologyMap n=LinearMap.id := by
 induction t with
 | zero => simp only [iterateSubdivision]; rw [relativeMap_ident, Hom.homologyMap_id]
 | succ t ih =>
   simp only [iterateSubdivision]
   have h := relativeMap_dec (iterateSubdivision_mapsInto a t) (q := a); rw [← h, Hom.homologyMap_comp, ih, ←(subdivisionHomotopy.quotientHomotopy (identity_preserves _) a b).homologous, relativeMap_ident, Hom.homologyMap_id]; rfl
end AlgebraicTopology.AugmentedSingular.Subdivide

end

end

end OAI
