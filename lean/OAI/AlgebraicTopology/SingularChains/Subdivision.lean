module

public import OAI.AlgebraicTopology.SingularChains.Diameter
public import Mathlib.Analysis.SpecificLimits.Basic

namespace OAI

open AlgebraicTopology.SimplexGeometry

@[expose] public section
/-!
The subdivision chain map and diameter estimates for chains subordinate to open covers.
-/
namespace AlgebraicTopology.SingularChains.Subdivision
open Set Function Topology Filter unitInterval Chains Diameter
noncomputable section
variable (R : Type*) [CommRing R] {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {n m : ℕ}
-- coop with desired contraction exactly
def simplexFaces : UniversalFaces.{0} :=
 { X := DomainSimplex
   j := facet
   face_comp_face := fun _ _ t => facet_facet t }
def barycentricContraction : simplexFaces.ContractionData := ⟨barycenter, contractToBarycenter⟩
def identityEvaluation : simplexFaces.Evaluation X X := ⟨fun {_} t=>t, fun _ _=> rfl⟩ -- binder

def identityChains : simplexFaces.Chain R where
 x n := generator (ContinuousMap.id (DomainSimplex n))
 boundary_eq_alternatingPushforward n := by
   change boundary R n (generator _)=simplexFaces.alternatingPushforward R n n (generator _); erw [boundary_generator,simplexFaces.alternatingPushforward_apply R]; apply Finset.sum_congr rfl; intro i w; exact congrArg (fun c : Chains R (DomainSimplex (n+1)) n => (-1:R)^i.val • c) (pushforward_generator R (facet i) (ContinuousMap.id (DomainSimplex n))).symm -- defeq topology instances?

def subdivisionChains : simplexFaces.Chain R :=
    barycentricContraction.extension ((identityChains R).x 0)
def subdividedSimplex (n) : Chains R (DomainSimplex n) n := (subdivisionChains R).x n
lemma subdividedSimplex_zero : subdividedSimplex R 0 = generator
    (ContinuousMap.id (DomainSimplex 0)) := rfl
lemma subdividedSimplex_succ (n) : subdividedSimplex R (n+1) = cone R
    (contractToBarycenter (n+1)) n
    (∑ i, (-1 : R)^i.val • pushforward R (facet i) n (subdividedSimplex R n)) := by
 have h : (subdivisionChains R).x (n+1) = cone R (barycentricContraction.h (n+1)) n (simplexFaces.alternatingPushforward R n n ((subdivisionChains R).x n)) := by rw [show (subdivisionChains R).x = barycentricContraction.extendedChains ((identityChains R).x 0) from rfl, UniversalFaces.ContractionData.extendedChains]
 rw [simplexFaces.alternatingPushforward_apply R] at h; exact h

def subdivision : ChainMap (singularComplex R X) (singularComplex R X) :=
    identityEvaluation.chainMap (subdivisionChains R)
abbrev subdivide (n) : Chains R X n →ₗ[R] Chains R X n := (subdivision R).f n
lemma subdivide_generator (f : SingularSimplex X n) : subdivide R n
    (generator f) = pushforward R f n (subdividedSimplex R n) :=
    identityEvaluation.evaluate_generator ((subdivisionChains R).x n) f
lemma base_old : (identityEvaluation (X := X)).chainMap (identityChains R) = ChainMap.id
    (singularComplex R X) := by
  apply ChainMap.ext; funext n; apply Chains.ext; intro t; change (identityEvaluation (X := X)).evaluateChains _ (generator t) = generator t; rw [UniversalFaces.Evaluation.evaluate_generator]; change pushforward _ _ _ (generator _) = generator t; erw [pushforward_generator]; rfl
-- use **step formulas** on all X. wants `RelativeHomotopy` map with support control.
lemma augmentation_eq : Chains.augmentation R ((identityChains R).x 0)=Chains.augmentation R ((subdivisionChains R).x 0) := rfl -- instances

def subdivisionHomotopy :=
    (identityEvaluation (X := X)).chainHomotopy (identityChains R) (subdivisionChains R) barycentricContraction (augmentation_eq R)
abbrev homotopyMap (n) : Chains R X n→ₗ[R] Chains R X (n+1) := (subdivisionHomotopy R).h n
lemma homotopy_zero (x : Chains R X 0) : x-subdivide R 0 x = boundary R 0 (homotopyMap R 0 x) := by
  have h := (subdivisionHomotopy R).zero x; rw [show ((identityEvaluation (X := X)).chainMap (identityChains R)).f 0 = (ChainMap.id (singularComplex R X)).f 0 from congrArg (fun z => z.f 0) (base_old (X := X) R)] at h; exact h
lemma homotopy_succ (x : Chains R X (n+1)) : x-subdivide R (n+1) x = boundary R _
    (homotopyMap R _ x) + homotopyMap R n (boundary R n x) := by
  have h := (subdivisionHomotopy R).suc n x; rw [show ((identityEvaluation (X := X)).chainMap (identityChains R)).f (n+1) = (ChainMap.id (singularComplex R X)).f (n+1) from congrArg (fun z => z.f (n+1)) (base_old (X := X) R)] at h; exact h
lemma evaluation_support (x : simplexFaces.modelChains R n m) (U : Set X) : supportedIn R U n ≤
    (supportedIn R U m).comap (identityEvaluation.evaluateChains x) := by
 apply carrier_le; intro f h; change identityEvaluation.evaluateChains x (generator f) ∈ supportedIn R U m; rw [UniversalFaces.Evaluation.evaluate_generator]; exact pushforward_support R (identityEvaluation.act f) (fun u _ => h u) m (mem_supportedIn_univ x)
lemma subdivide_support (U : Set X) (n) : supportedIn R U n ≤ (supportedIn R U n).comap
    (subdivide R n) := evaluation_support R _ _
lemma homotopy_support (U : Set X) (n) : supportedIn R U n ≤ (supportedIn R U (n+1)).comap
    (homotopyMap R n) := evaluation_support R _ _

lemma subdivide_pushforward (f : C(X, Y)) (x : Chains R X n) : subdivide R n
    (pushforward R f n x) = pushforward R f n (subdivide R n x) :=
    DFunLike.congr_fun (show (subdivide R n).comp (pushforward R f n) = (pushforward R f n).comp (subdivide R n) from ext fun t => by simp [subdivide_generator, pushforward_comp]) x

def smallSimplices (f : SingularSimplex (DomainSimplex m) n) (k : ℕ) (a : ℝ) : Submodule R
    (Chains R (DomainSimplex n) k) := carrier R { t | IsAffine t ∧ DiameterLE (f.comp t) (meshRatio k*a) }
lemma subdivision_mem_smallSimplices (f : SingularSimplex (DomainSimplex m) n) (a : ℝ)
    (h : IsAffine f) (z : DiameterLE f a) : subdividedSimplex R n ∈ smallSimplices R f n a := by
 induction n with
 | zero =>
   rw [subdividedSimplex_zero]; apply of_generator; refine ⟨flat_id _, fun x y =>?_⟩; rw [@Subsingleton.elim _ (inferInstanceAs (Subsingleton ↥(simplexSet (Fin 1)))) x y, dist_self]; simp [meshRatio]
 | succ n ih =>
   rw [subdividedSimplex_succ, map_sum]; apply Submodule.sum_mem; intro i _; rw [map_smul]; apply Submodule.smul_mem
   refine carrier_le (M := (smallSimplices R f (n+1) a).comap ((cone R (contractToBarycenter (n+1)) n).comp (pushforward R (facet i) n))) ?_ (ih (f.comp (facet i)) (affine_comp _ _ h (affine_face i)) (fun u v => z _ _))
   rintro t ⟨u,w⟩; change cone R _ _ (pushforward R (facet i) _ (generator t)) ∈ smallSimplices R f (n+1) a; rw [pushforward_generator,cone_generator]; have H:= affine_comp _ _ (affine_face i) u; exact of_generator ⟨affine_cone _ H,diameterLE_cone a ((facet i).comp t) f h z H w⟩ -- associativity defeq

def smallAffineChains (n m : ℕ) (a : ℝ) :=
    carrier R {f : SingularSimplex (DomainSimplex n) m | IsAffine f ∧ DiameterLE f a}
lemma subdivide_diameter (a : ℝ) : smallAffineChains R n m a ≤
    (smallAffineChains R n m (meshRatio m*a)).comap (subdivide R m) := by
 apply carrier_le; rintro f ⟨h, z⟩; change subdivide R _ (generator f) ∈ smallAffineChains R n m (meshRatio m*a); rw [subdivide_generator]; refine carrier_le (M := (smallAffineChains R _ _ _).comap (pushforward R f m)) ?_ (subdivision_mem_smallSimplices R f a h z); rintro t ⟨u, b⟩; change pushforward R f m (generator t) ∈ smallAffineChains R n m (meshRatio m*a); rw [pushforward_generator]; exact of_generator ⟨affine_comp _ _ h u, b⟩

def iterate (k n : ℕ) : Chains R X n →ₗ[R] Chains R X n := subdivide R n ^ k
lemma iterate_zero (x : Chains R X n) : iterate R 0 n x = x := rfl
lemma iterate_succ (k : ℕ) (x : Chains R X n) : iterate R (k+1) n x = subdivide R n
    (iterate R k n x) := by unfold iterate; rw [pow_succ']; rfl
lemma iterate_pushforward (k) (f : C(X, Y)) (x : Chains R X n) : iterate R k n
    (pushforward R f n x) = pushforward R f n (iterate R k n x) := by
 induction k with
 | zero => rfl
 | succ k ih => rw [iterate_succ, iterate_succ, ih, subdivide_pushforward]
lemma iterate_generator (f : SingularSimplex X n) (k : ℕ) : iterate R k n
    (generator f) = pushforward R f n
    (iterate R k n (generator (ContinuousMap.id (DomainSimplex n)))) := by rw [← iterate_pushforward, pushforward_generator, ContinuousMap.comp_id]

lemma iterate_diameter_bound (k) : iterate R k n
    (generator (ContinuousMap.id (DomainSimplex n))) ∈ smallAffineChains R n n (meshRatio n^k) := by
 induction k with
 | zero => rw [iterate_zero]; apply of_generator; refine ⟨flat_id _, fun x y =>?_⟩; rw [pow_zero]; exact (Metric.dist_le_diam_of_mem (bounded_simplexSet _) x.prop y.prop).trans diam_simplexSet_le
 | succ k ih => rw [iterate_succ, pow_succ']; exact subdivide_diameter R _ ih
end
end AlgebraicTopology.SingularChains.Subdivision

end

end OAI
