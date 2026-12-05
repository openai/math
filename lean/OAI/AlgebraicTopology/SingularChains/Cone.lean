module

public import Mathlib.Analysis.Normed.Module.Basic
public import OAI.AlgebraicTopology.SingularChains.Singular
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Tactic.Linarith

namespace OAI

open AlgebraicTopology.SimplexGeometry

@[expose] public section
/-!
A contracting homotopy gives conical bounding operators. Use join decomposition of a simplex;
proves existence also for arbitrary topological space with ContractibleSpace structure.
-/
namespace AlgebraicTopology.SingularChains
open Set Function Topology unitInterval Chains
noncomputable section
namespace SimplexCone
variable {n : ℕ}
lemma mem_simplexSet (t : I) (x : DomainSimplex n) :
    (Fin.cons (t : ℝ) (fun i => (1-(t : ℝ))* x i) : Fin (n+2) → ℝ) ∈ simplexSet (Fin (n+2)) := by
 refine ⟨?_,?_⟩
 · intro i; induction i using Fin.cases with
   | zero => exact t.2.1
   | succ i => simp only [Fin.cons_succ]; exact mul_nonneg (unitInterval.one_minus_nonneg t) (simplexSet.zero_le x _)
 rw [Fin.sum_univ_succ]; simp [← Finset.mul_sum]
def coneMap (n) : C(I× DomainSimplex n, DomainSimplex (n+1)) where
 toFun p := ⟨_, mem_simplexSet p.1 p.2⟩
 continuous_toFun := by
   apply Continuous.subtype_mk; apply Continuous.finCons
   · exact continuous_subtype_val.comp continuous_fst
   apply continuous_pi; intro i; refine Continuous.mul (continuous_const.sub (continuous_subtype_val.comp continuous_fst)) ((continuous_apply i).comp ?_); exact continuous_subtype_val.comp continuous_snd
lemma coneMap_zero_coord (t x) : coneMap n (t, x) 0 = (t : ℝ) := rfl
lemma coneMap_succ_coord (t x j) : coneMap n (t, x) j.succ = (1-(t : ℝ))*x j := by change Fin.cons (t : ℝ) (α := fun _ => ℝ) (fun i => (1-(t : ℝ))*x i) j.succ = _; simp
lemma cone_parameter_unique {t s : I} {x y : DomainSimplex n}
    (h : coneMap n (t, x) = coneMap n (s, y)) : t = s := Subtype.ext (DFunLike.congr_fun h 0)
lemma isQuotientMap_coneMap (n) : IsQuotientMap (coneMap n) := by
 refine .of_surjective_continuous ?_ (map_continuous _); intro z; let t : I := ⟨z 0, simplexSet.zero_le z 0, simplexSet.le_one z 0⟩
 have s : ∑ i : Fin (n+1), z i.succ = 1-(t : ℝ) := by
   have h := simplexSet.sum_eq_one z; rw [Fin.sum_univ_succ] at h; change _ = 1-z 0; linarith
 have u := (unitInterval.one_minus_nonneg t); by_cases v : 1-(t : ℝ) = 0
 · refine ⟨(t, vertex 0), DFunLike.ext _ _ (fun i => Fin.cases rfl (fun j =>?_) i)⟩; rw [coneMap_succ_coord, v, zero_mul]; apply le_antisymm (simplexSet.zero_le z _); exact (Finset.single_le_sum (fun i (_ : i ∈ Finset.univ) => simplexSet.zero_le z i.succ) (Finset.mem_univ j)).trans (s.trans v).le
 let x : DomainSimplex n := ⟨fun i=> z i.succ/(1-(t:ℝ)), fun i=> div_nonneg (simplexSet.zero_le z _) u, by simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul,s,mul_inv_cancel₀ v]⟩; refine ⟨(t,x), DFunLike.ext _ _ (fun i=> Fin.cases rfl (fun j=>?_) i)⟩; rw [coneMap_succ_coord]; exact mul_div_cancel₀ (z j.succ) v -- multiply order

lemma facet_coord_self (i : Fin (n+2)) x : facet i x i = 0 := by
 change simplexSet.map _ x i = 0; simp [FunOnFinite.linearMap_apply_apply, Fin.succAbove_ne]
lemma facet_succAbove (i : Fin (n+2)) x j : facet i x (i.succAbove j) = x j := by
 change simplexSet.map _ x _=x j; simp [FunOnFinite.linearMap_apply_apply,Finset.filter_eq'] -- check orientation
lemma coneMap_zero (x : DomainSimplex n) : facet 0 x = coneMap n (0, x) := by
 apply DFunLike.ext; intro i; obtain rfl|⟨j, rfl⟩ := Fin.eq_self_or_eq_succAbove 0 i; exact facet_coord_self ..; rw [facet_succAbove, Fin.succAbove_zero_apply, coneMap_succ_coord]; simp
lemma coneMap_one (x : DomainSimplex n) : coneMap n (1, x) = vertex 0 := by
 apply DFunLike.ext; intro i; cases i using Fin.cases with
 | zero => rfl
 | succ i => rw [coneMap_succ_coord]; simp only [vertex, simplexSet.vertex_coe]; simp
lemma facet_coneMap (i : Fin (n+2)) (t : I) x : facet i.succ (coneMap n (t, x)) = coneMap (n+1)
    (t, facet i x) := by
 apply DFunLike.ext; intro k; cases k using Fin.cases with
 | zero => nth_rw 1 [← Fin.succ_succAbove_zero i]; rw [facet_succAbove]; rfl
 | succ k =>
   rw [coneMap_succ_coord]; obtain rfl|⟨j, rfl⟩ := Fin.eq_self_or_eq_succAbove i k
   · rw [facet_coord_self, facet_coord_self, mul_zero]
   rw [facet_succAbove,← Fin.succ_succAbove_succ, facet_succAbove, coneMap_succ_coord]
end SimplexCone
open SimplexCone
variable (R : Type*) [CommRing R] {X : Type*} [TopologicalSpace X] {n : ℕ}
namespace Chains
def augmentation : Chains R X 0 →ₗ[R] R := linearExtend (fun _=> (1:R))
@[simp] lemma augmentation_generator (g : SingularSimplex X 0) : augmentation R (generator g) = 1 := by simp [augmentation]
@[simp] lemma augmentation_boundary (x : Chains R X 1) : augmentation R (boundary R 0 x) = 0 := DFunLike.congr_fun (show (augmentation R).comp (boundary (X := X) R 0) = 0 from ext (fun t => by simp [Fin.sum_univ_two])) x

abbrev ContractionTo (x : X) := ContinuousMap.Homotopy (ContinuousMap.id X) (ContinuousMap.const X x)
variable {w : X} (H : ContractionTo w) (t : SingularSimplex X n)
def coneOnCylinder : C(I×DomainSimplex n, X) :=
    H.toContinuousMap.comp (ContinuousMap.prodMk ContinuousMap.fst (t.comp .snd))
lemma factorsThrough_cone : FactorsThrough (coneOnCylinder H t) (coneMap n) := by
 rintro ⟨s, x⟩ ⟨t', y⟩ u; obtain rfl := cone_parameter_unique u; change H (s, t x) = H (s, t y); by_cases v : s = 1; rw [v]; simp
 have h : x = y := DFunLike.ext _ _ (fun i => by
   have l := DFunLike.congr_fun u i.succ; rw [coneMap_succ_coord, coneMap_succ_coord] at l; apply mul_left_cancel₀ _ l; intro e; apply v; exact Subtype.ext (sub_eq_zero.mp e).symm); rw [h]
def coneSimplex : SingularSimplex X (n+1) :=
    (SimplexCone.isQuotientMap_coneMap n).lift (coneOnCylinder H t) (factorsThrough_cone H t)
lemma coneSimplex_apply (u x) : coneSimplex H t (coneMap n (u, x)) = H (u, t x) :=
    DFunLike.congr_fun ((SimplexCone.isQuotientMap_coneMap n).lift_comp (coneOnCylinder H t) (factorsThrough_cone H t)) (u, x)
lemma coneSimplex_apex : coneSimplex H t
    (vertex 0) = w := by rw [← SimplexCone.coneMap_one (vertex (0 : Fin (n+1))), coneSimplex_apply]; simp
lemma coneSimplex_face_zero : (coneSimplex H t).comp (facet 0) = t :=
    ContinuousMap.ext fun x => by rw [ContinuousMap.comp_apply, coneMap_zero, coneSimplex_apply]; simp
lemma coneSimplex_face_succ (c : SingularSimplex X (n+1)) (i : Fin (n+2)) :
    (coneSimplex H c).comp (facet i.succ) = coneSimplex H (c.comp (facet i)) := by
 apply ContinuousMap.ext; intro x; obtain ⟨⟨u, x⟩, rfl⟩ := (SimplexCone.isQuotientMap_coneMap n).surjective x; rw [ContinuousMap.comp_apply, facet_coneMap, coneSimplex_apply, coneSimplex_apply]; rfl
lemma coneSimplex_face_one (c : SingularSimplex X 0) : (coneSimplex H c).comp
    (facet 1) = ContinuousMap.const (DomainSimplex 0) w := by
 apply ContinuousMap.ext; intro x; have : Subsingleton (DomainSimplex 0) := inferInstanceAs (Subsingleton (↥(simplexSet (Fin 1)))); rw [show x = vertex 0 from Subsingleton.elim .., ContinuousMap.comp_apply, face_vertex]; exact coneSimplex_apex H c

def cone (n) : Chains R X n →ₗ[R] Chains R X (n+1) := linearExtend fun c=> generator (coneSimplex H c)
@[simp] lemma cone_generator : cone R H n (generator t) = generator (coneSimplex H t) := by simp [cone]
lemma boundary_cone_zero (x : Chains R X 0) : boundary R 0
    (cone R H 0 x) = x-augmentation R x • generator (ContinuousMap.const (DomainSimplex 0) w) := by
 refine DFunLike.congr_fun (show (boundary R 0).comp (cone R H 0)=LinearMap.id-(LinearMap.toSpanSingleton R _ (generator (R:=R) (ContinuousMap.const (DomainSimplex 0) w))).comp (augmentation R) from ext (fun t=>?_)) x; simp [Fin.sum_univ_two,coneSimplex_face_one,coneSimplex_face_zero,sub_eq_add_neg]
lemma boundary_cone_succ (x : Chains R X (n+1)) : boundary R _ (cone R H _ x) = x-cone R H _
    (boundary R _ x) := by
 refine DFunLike.congr_fun (show (boundary R (n+1)).comp (cone R H (n+1))=LinearMap.id-(cone R H n).comp (boundary R n) from ext (fun t=>?_)) x; simp only [LinearMap.comp_apply,LinearMap.id_coe,id_eq,LinearMap.sub_apply,cone_generator,boundary_generator]; rw [Fin.sum_univ_succ]; simp [pow_succ,coneSimplex_face_zero,coneSimplex_face_succ,map_sum,sub_eq_add_neg]
-- convex contraction to be used on simplices for subdivision.
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {s : Set V}
def linearContraction (h : Convex ℝ s) (z : s) : ContractionTo z where
 toFun p := ⟨(1-(p.1 : ℝ)) • p.2.val + (p.1 : ℝ) • z.val, h p.2.prop z.prop (unitInterval.one_minus_nonneg _) (unitInterval.nonneg _) (by simp)⟩
 continuous_toFun := by fun_prop
 map_zero_left := by intro; ext1; simp
 map_one_left := by intro; ext1; simp

theorem vanishes_of_contractible [ContractibleSpace X] (n) : Subsingleton (Homology R X (n+1)) := by
 obtain ⟨w, ⟨H⟩⟩ := id_nullhomotopic X; rw [Homology, (singularComplex R X).void_iff]; intro x hx; rw [(singularComplex R X).cycle_succ_iff] at hx; refine ⟨cone R H _ x,?_⟩; change boundary R _ x = 0 at hx; change boundary R _ _ = x; erw [boundary_cone_succ, hx, map_zero, sub_zero]
end Chains
end
end AlgebraicTopology.SingularChains

end

end OAI
