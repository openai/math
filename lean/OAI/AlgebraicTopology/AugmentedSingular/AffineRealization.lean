module

public import OAI.AlgebraicTopology.FaceSystem.TupleChains
public import OAI.AlgebraicTopology.AugmentedSingular.Complex
public import Mathlib.Analysis.Normed.Module.Basic

namespace OAI
open OAI.AlgebraicTopology.SimplexGeometry

@[expose] public section

/-!
Interpolation on a simplex realizes tuples of vertices as singular chains.
-/
set_option autoImplicit false
noncomputable section
namespace AlgebraicTopology.AugmentedSingular
open Function Set Topology TopologicalSpace AugmentedComplex FaceSystem FaceSystem.Tuple
universe u v w w'
variable {k : Type u} [CommRing k]
variable {X : Type v} {Y : Type w} {Z : Type w'} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {n m : ℕ}
structure SimplexInterpolation (X : Type v) [TopologicalSpace X] where
  κ : ∀ {n}, (Fin n → X) → Simplex X n
  map_vertex : ∀ {n} (a) (i : Fin n), κ a (vertex i) = a i
  map_face : ∀ {n} a (i : Fin (n+1)), (κ a).comp (faceInclusion i) = κ (deleteCoord i a)
  const : ∀ {n} (x : X) (w : Δ n), κ (fun _ => x) w = x
namespace SimplexInterpolation
variable (A : SimplexInterpolation X) (B : SimplexInterpolation Y)
def Respect (f : X → Y) := ∀ n (a : Fin n → X) w, f (A.κ a w) = B.κ (f ∘ a) w
def realize : (complex k X).Hom (chain k X) := FaceSystem.map (f := fun _ => A.κ) (fun _ i x => A.map_face x i)
lemma realize_basis (a : Fin n → X) : A.realize.f (Tuple.generator a) =
    (basis (A.κ a) : ChainGroup k X n) := by
  change FaceSystem.linearExtension (A := Tuple X) (fun a => (basis (A.κ a) : ChainGroup k X n)) (Tuple.generator a) = _
  exact free_on ..

variable {A B}
lemma respect {f : C(X, Y)} (p : Respect A B f) (x : (complex k X).M n) : (mapChains f).f
    (A.realize.f x) = B.realize.f ((push f).f x) := by
  refine DFunLike.congr_fun (show (mapChains f).f ∘ₗ A.realize.f=B.realize.f ∘ₗ (push f).f (n:=n) (k:=k) from ?_) x
  apply Tuple.ext_tupleMap; intro a
  rw [LinearMap.comp_apply, LinearMap.comp_apply, realize_basis, map_basis, push_axis, realize_basis]
  exact congrArg _ (ContinuousMap.ext (p n a))

-- cases and morphisms
variable (A B)
def prod : SimplexInterpolation (X × Y) where
  κ a := (A.κ (Prod.fst ∘ a)).prodMk (B.κ (Prod.snd ∘ a))
  map_vertex a i := Prod.ext (A.map_vertex _ i) (B.map_vertex _ i)
  map_face a i := by ext t : 1; apply Prod.ext; exacts [DFunLike.congr_fun (A.map_face _ i) t, DFunLike.congr_fun (B.map_face _ i) t]
  const x w := Prod.ext (A.const _ _) (B.const _ _)
lemma prod_l (a : Fin n → X×Y) (w) : ((A.prod B).κ a w).1 = A.κ (Prod.fst ∘ a) w := rfl
lemma prod_r (a : Fin n → X×Y) (w) : ((A.prod B).κ a w).2 = B.κ (Prod.snd ∘ a) w := rfl
lemma Respect.prod {μ : SimplexInterpolation Z} {f : X → Y} (p : Respect A B f) : Respect
    (μ.prod A) (μ.prod B) (Prod.map _root_.id f) :=
  fun n a w => Prod.ext rfl (p n (Prod.snd ∘ a) w)
lemma embed (x : X) : Respect B (A.prod B) (fun y => (x, y)) :=
  fun _ _ w => Prod.ext (A.const x w).symm rfl

section Convex
variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E}
open LinearMap
nonrec def linearCombination (a : Fin n→ U) : (Fin n→ℝ) →ₗ[ℝ] E := ∑ i : Fin n, (LinearMap.proj i).smulRight (a i).val
lemma linearCombination_apply (a : Fin n → U) (x : Fin n → ℝ) :
    linearCombination a x =∑ i, x i • (a i).val := by simp [linearCombination, LinearMap.sum_apply]
lemma linearCombination_vertex (a : Fin n → U) (i) : linearCombination a (vertex i).1 =
    (a i).1 := by change linearCombination a (Pi.single i 1) = _; simp [linearCombination_apply, Pi.single_apply]
lemma ext_vertices {f g : (Fin n → ℝ) →ₗ[ℝ] E}
    (w : ∀ i : Fin n, f (vertex i).val=g (vertex i).val) : f=g := by
 apply LinearMap.pi_ext; intro i r
 rw [show Pi.single i r = r • (vertex i).val by change Pi.single i r = r • Pi.single i (1 : ℝ); ext j; by_cases h : i = j <;> simp_all, map_smul, map_smul, w]

lemma linearCombination_precomp (a : Fin n → U) (f : Fin m → Fin n) : linearCombination
    (a ∘ f)=linearCombination a ∘ₗ FunOnFinite.linearMap ℝ ℝ f := by
  apply ext_vertices; intro i; rw [linearCombination_vertex]; change (a (f i)).val = linearCombination a (lift f (vertex i)).val; rw [lift_vertex, linearCombination_vertex]

def ofConvex (h : Convex ℝ U) : SimplexInterpolation (↥U) where
  κ a := {
    toFun := fun w => ⟨linearCombination a w.val, (linearCombination_apply a _).symm ▸ h.sum_mem (fun i _ => w.property.1 i) w.property.2 (fun i _ => (a i).property)⟩
    continuous_toFun := by
      apply Continuous.subtype_mk
      simp_rw [linearCombination_apply]; exact continuous_finsetSum _ (fun i _ => ((continuous_apply i).comp continuous_subtype_val).smul continuous_const) }
  map_vertex a i := Subtype.ext (linearCombination_vertex a i)
  map_face a i := ContinuousMap.ext (fun x => Subtype.ext (LinearMap.congr_fun (linearCombination_precomp a i.succAbove).symm x.val))
  const x w := Subtype.ext (show linearCombination (fun _ => x) w.val = x.1 by rw [linearCombination_apply,← Finset.sum_smul, w.property.2, one_smul])
lemma ofConvex_apply (h : Convex ℝ U) (a : Fin n → U) (w : Δ n) :
    ((ofConvex h).κ a w).1 = linearCombination a w.val := rfl
end Convex

def standard (n) : SimplexInterpolation (Δ n) := ofConvex (convex_simplexSet ..)
lemma interpolate_vertices : (standard n).κ vertex = ContinuousMap.id _ := by
  have q : linearCombination (U:=simplexSet (Fin n)) vertex=LinearMap.id := ext_vertices fun i => linearCombination_vertex _ i
  apply ContinuousMap.ext; intro t; apply Subtype.ext; change linearCombination vertex t.1 = t.val; rw [q]; rfl
lemma realize_vertices : (realize (standard n) (k := k)).f (Tuple.generator vertex) = basis
    (ContinuousMap.id _) := by rw [realize_basis, interpolate_vertices]
-- an associative mixture respects all simplex combinations. Examples below
abbrev Associative (A : SimplexInterpolation X) := ∀ n (a : Fin n → X), Respect (standard n) A (A.κ a)
lemma associative_convex {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E}
    (h : Convex ℝ U) : Associative (ofConvex h) := by
 intro n a m b w
 let c := ((ofConvex h).κ a ∘ b)
 have q : linearCombination c=linearCombination a ∘ₗ linearCombination b := by
   apply ext_vertices; intro i; rw [linearCombination_vertex, LinearMap.comp_apply, linearCombination_vertex]; rfl
 apply Subtype.ext; change linearCombination a (linearCombination b w.1) = linearCombination c w.1; rw [q]; rfl
lemma associative_standard : Associative (standard n) := associative_convex _
def cylinder : SimplexInterpolation unitInterval := ofConvex (convex_Icc (𝕜 := ℝ) 0 1)
lemma respects_lift (f : Fin m → Fin n) : Respect (standard m) (standard n) (lift f) := by
  suffices e : lift f = (standard n).κ (vertex ∘ f) by rw [e]; apply associative_standard
  have W : linearCombination (U := simplexSet (Fin n)) (vertex ∘ f) = FunOnFinite.linearMap ℝ ℝ f := by
    apply ext_vertices; intro i; rw [linearCombination_vertex]; exact congrArg Subtype.val (lift_vertex f i).symm
  apply ContinuousMap.ext; intro x; exact Subtype.ext (LinearMap.congr_fun W.symm x.val)
end SimplexInterpolation
end AlgebraicTopology.AugmentedSingular

end

end

end OAI
