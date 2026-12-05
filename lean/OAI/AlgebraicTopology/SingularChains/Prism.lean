module

public import OAI.AlgebraicTopology.SingularChains.Restriction
public import Mathlib.Analysis.Convex.Contractible

namespace OAI

open AlgebraicTopology.SimplexGeometry

@[expose] public section
/-!
# Homotopies on chains: prism operations
-/
namespace AlgebraicTopology.SingularChains
open Set Function Topology Filter Chains unitInterval
noncomputable section
variable (R : Type*) [CommRing R] {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {f g : C(X, Y)}
namespace Prism
def prism : UniversalFaces.{0} :=
 { X := fun n => I × DomainSimplex n
   j := fun i => ContinuousMap.prodMk .fst ((facet i).comp .snd)
   face_comp_face := fun _ _ a => ContinuousMap.ext fun w => Prod.ext (Eq.refl w.1) (DFunLike.congr_fun (facet_facet a) w.2) }
instance contractible_simplex (n) : ContractibleSpace (DomainSimplex n) :=
    (convex_simplexSet _).contractibleSpace ⟨_, (vertex (0 : Fin (n+1))).prop⟩
instance contractible_interval : ContractibleSpace I :=
    (convex_Icc (𝕜 := ℝ) 0 (1 : ℝ)).contractibleSpace (nonempty_Icc.mpr zero_le_one)
lemma nullHomotopic_prism (n) : (ContinuousMap.id (prism.X n)).Nullhomotopic :=
    id_nullhomotopic (I× DomainSimplex n)
def prismExtension : prism.ContractionData :=
    ⟨fun n => (nullHomotopic_prism n).choose, fun n => (nullHomotopic_prism n).choose_spec.some⟩
def timeSlice (t : I) (n) : SingularSimplex (I× DomainSimplex n) n :=
    ContinuousMap.prodMk (.const _ t) (.id _)
def sliceChain (t : I) : prism.Chain R where
 x n := generator (timeSlice t n)
 boundary_eq_alternatingPushforward n := by erw [boundary_generator,prism.alternatingPushforward_apply R]; apply Finset.sum_congr rfl; intro i w; exact DFunLike.congr_arg (LinearMap.lsmul R (Chains R (prism.X (n+1)) n) ((-1:R)^i.val)) (pushforward_generator R (prism.j i) (timeSlice t n)).symm -- type
lemma augmentation_face (t : I) : Chains.augmentation R ((sliceChain R t).x 0) = 1 :=
    augmentation_generator R (timeSlice t 0)
variable (T : ContinuousMap.Homotopy f g)
def prismEvaluation : prism.Evaluation X Y where
 act t := T.toContinuousMap.comp (ContinuousMap.prodMk ContinuousMap.fst (t.comp .snd))
 step _ _ := rfl
lemma via_eq (i : I) (z : C(X, Y)) (h : ∀ x, T (i, x) = z x) : (prismEvaluation T).chainMap
    (sliceChain R i) = inducedMap R z := by
 apply ChainMap.ext; funext n; apply Chains.ext; intro w; change (prismEvaluation T).evaluateChains _ (generator w) = pushforward R z n _; rw [UniversalFaces.Evaluation.evaluate_generator]; change pushforward _ ((prismEvaluation T).act w) _ (generator (timeSlice i n)) = _; erw [pushforward_generator, pushforward_generator]; exact congrArg _ (ContinuousMap.ext fun s => h (w s))
lemma map_zero : (prismEvaluation T).chainMap (sliceChain R 0) = inducedMap R f :=
    via_eq R T _ f (by simp)
lemma map_one : (prismEvaluation T).chainMap (sliceChain R 1) = inducedMap R g :=
    via_eq R T _ g (by simp)
def prismHomotopy : ChainMap.Homotopy ((prismEvaluation T).chainMap (sliceChain R 0))
    ((prismEvaluation T).chainMap (sliceChain R 1)) :=
    (prismEvaluation T).chainHomotopy (sliceChain R 0) (sliceChain R 1) prismExtension (by rw [augmentation_face, augmentation_face])
include T in
lemma homologyMap_eq (n) : (inducedMap R f).homologyMap n =
    (inducedMap R g).homologyMap n := by rw [← map_zero R T,← map_one R T]; exact ChainMap.homologous _ _ (prismHomotopy R T) n

-- movement in pairs
variable {U : Set X} {V : Set Y} (k : ∀ t : I, ∀ x ∈ U, T (t, x) ∈ V)
abbrev prismOperator (n) : Chains R X n→ₗ[R] Chains R Y (n+1) := (prismHomotopy R T).h n
lemma homotopy_eq_zero_degree (x) : pushforward R f 0 x-pushforward R g 0 x = boundary R 0
    (prismOperator R T 0 x) := by
 have e := (prismHomotopy R T).zero x; rw [show ((prismEvaluation T).chainMap (sliceChain R 0)).f 0 = (inducedMap R f).f 0 from congrArg (fun z => z.f 0) (map_zero R T), show ((prismEvaluation T).chainMap (sliceChain R 1)).f 0 = (inducedMap R g).f 0 from congrArg (fun z => z.f 0) (map_one R T)] at e; exact e
lemma homotopy_eq_succ_degree (n x) : pushforward R f (n+1) x-pushforward R g
    (n+1) x = boundary R (n+1) (prismOperator R T (n+1) x) + prismOperator R T n (boundary R n x) := by
 have e := (prismHomotopy R T).suc n x; rw [show ((prismEvaluation T).chainMap (sliceChain R 0)).f (n+1) = (inducedMap R f).f _ from congrArg (fun z => z.f (n+1)) (map_zero R T), show ((prismEvaluation T).chainMap (sliceChain R 1)).f (n+1) = (inducedMap R g).f _ from congrArg (fun z => z.f (n+1)) (map_one R T)] at e; exact e
include k in
lemma preserves_support (n) : supportedIn R U n ≤ (supportedIn R V (n+1)).comap
    (prismOperator R T n) := by
 apply carrier_le; intro u w; change (prismEvaluation T).evaluateChains _ (generator u) ∈ supportedIn R V (n+1); rw [UniversalFaces.Evaluation.evaluate_generator]; exact pushforward_support R ((prismEvaluation T).act u) (fun t _ => k t.1 (u t.2) (w _)) _ (mem_supportedIn_univ _)
variable (p : MapsTo f U V) (q : MapsTo g U V) (n : ℕ)
def relativeHomotopy : ChainMap.Homotopy (Rel.inducedRelativeMap R U V f p)
    (Rel.inducedRelativeMap R U V g q) where
 h n := (supportedIn R U n).mapQ (supportedIn R V (n+1)) (prismOperator R T n) (preserves_support R T k n)
 zero x := by obtain ⟨x, rfl⟩ := (subcomplexOf R U).shortExact.sur _ x; change (supportedIn R V 0).mkQ (pushforward R f 0 x)-(supportedIn R V 0).mkQ (pushforward R g 0 x) = (supportedIn R V 0).mkQ (boundary R 0 (prismOperator R T 0 x)); erw [← map_sub, homotopy_eq_zero_degree R T]
 suc n x := by
   obtain ⟨x, rfl⟩ := (subcomplexOf R U).shortExact.sur _ x; change (supportedIn R V (n+1)).mkQ (pushforward R f (n+1) x)-(supportedIn R V (n+1)).mkQ (pushforward R g (n+1) x) = (supportedIn R V (n+1)).mkQ (boundary R (n+1) (prismOperator R T (n+1) x))+(supportedIn R V (n+1)).mkQ (prismOperator R T n (boundary R n x)); erw [← map_sub, homotopy_eq_succ_degree R T, map_add]

include k in
theorem relativeHomologyMap_eq : (Rel.inducedRelativeMap R U V f p).homologyMap n =
    (Rel.inducedRelativeMap R U V g q).homologyMap n :=
    ChainMap.homologous _ _ (relativeHomotopy R T k p q) n
end Prism
namespace Homology
abbrev inducedLinearMap (f : C(X,Y)) (n) : Homology R X n→ₗ[R] Homology R Y n :=
    (inducedMap R f).homologyMap n
lemma m_comp (f : C(X, Y)) (g : C(Y, Z)) (n) : inducedLinearMap R (g.comp f) n =
    (inducedLinearMap R g n).comp
    (inducedLinearMap R f n) := by simp only [inducedLinearMap, inducedMap_comp, ChainMap.homologyMap_comp]
lemma m_id (X : Type*) [TopologicalSpace X] (n) : inducedLinearMap R
    (ContinuousMap.id X) n=LinearMap.id := by rw [inducedLinearMap,inducedMap_id,ChainMap.homologyMap_id]
lemma map_eq_of_homotopy (h : ContinuousMap.Homotopic f g) (n) :
    inducedLinearMap R f n = inducedLinearMap R g n := Prism.homologyMap_eq R h.some n
theorem via_inv (f : C(X, Y)) (g : C(Y, X)) (u : (g.comp f).Homotopic (.id X))
    (v : (f.comp g).Homotopic (.id Y)) : (inducedMap R f).IsQuasiIso := by
 intro n; have l : (inducedLinearMap R g n).comp (inducedLinearMap R f n)=LinearMap.id:= by rw [← m_comp,map_eq_of_homotopy R u,m_id]
 have r : (inducedLinearMap R f n).comp (inducedLinearMap R g n)=LinearMap.id:= by rw [← m_comp,map_eq_of_homotopy R v,m_id]
 exact ⟨LeftInverse.injective (g := inducedLinearMap R g n) (fun x => DFunLike.congr_fun l x), RightInverse.surjective (g := inducedLinearMap R g n) (fun x => DFunLike.congr_fun r x)⟩
lemma via_he (e : ContinuousMap.HomotopyEquiv X Y) : (inducedMap R e.toFun).IsQuasiIso :=
    via_inv R _ e.invFun e.left_inv e.right_inv
def homeomorphEquiv (e : X ≃ₜ Y) (n) : Homology R X n ≃ₗ[R] Homology R Y n := (inducedMap R e.toHomotopyEquiv.toFun).homologyEquiv (via_he R e.toHomotopyEquiv) n -- name
end Homology
end
end AlgebraicTopology.SingularChains

end

end OAI
