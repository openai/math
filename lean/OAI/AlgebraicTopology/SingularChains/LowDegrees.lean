module

public import OAI.AlgebraicTopology.SingularChains.Prism
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

namespace OAI

open AlgebraicTopology.SimplexGeometry

@[expose] public section
/-!
Computing degree-zero homology and proving the vanishing of degree-one homology for simply
connected spaces.
-/
namespace AlgebraicTopology.SingularChains
open Set Function Topology Filter Chains unitInterval
noncomputable section
namespace Paths
variable (R : Type*) [CommRing R] {X : Type*} [TopologicalSpace X]
abbrev intervalHomeomorph := simplexSetHomeomorphUnitInterval
def intervalSimplex : SingularSimplex (↥I) 1 := ⟨intervalHomeomorph, intervalHomeomorph.continuous⟩
instance : Subsingleton (DomainSimplex 0) := inferInstanceAs (Subsingleton ↥(simplexSet (Fin 1)))
lemma zeroSimplex_constant (t : SingularSimplex X 0) : t = ContinuousMap.const _
    (t (vertex 0)) := ContinuousMap.ext fun x => by rw [Subsingleton.elim x (vertex 0)]; rfl
lemma terminal_face (p : SingularSimplex X 1) : p.comp (facet 0) = ContinuousMap.const _
    (p (vertex 1)) := (zeroSimplex_constant _).trans (by rw [ContinuousMap.comp_apply, face_vertex]; rfl)
lemma initial_face (p : SingularSimplex X 1) : p.comp (facet 1) = ContinuousMap.const _
    (p (vertex 0)) := (zeroSimplex_constant _).trans (by rw [ContinuousMap.comp_apply, face_vertex]; rfl)
abbrev pointChain (x : X) : Chains R X 0 := generator (ContinuousMap.const _ x)
lemma boundary_intervalSimplex (p : C(↥I, X)) : boundary R 0
    (generator (p.comp intervalSimplex)) = pointChain R (p 1)-pointChain R (p 0) := by
 rw [boundary_generator,Fin.sum_univ_two,terminal_face,initial_face]; change _=pointChain R ((p.comp intervalSimplex) (vertex 1))-pointChain R ((p.comp intervalSimplex) (vertex 0)); simp [pointChain,sub_eq_add_neg] -- beta def? yes
abbrev pathChain {x y : X} (p : Path x y) : Chains R X 1 :=
    generator (p.toContinuousMap.comp intervalSimplex)
lemma boundary_pathChain {x y : X} (p : Path x y) : boundary R 0 (pathChain R p)=pointChain R y-pointChain R x := by unfold pathChain; rw [boundary_intervalSimplex,p.coe_toContinuousMap,p.source,p.target] -- dot notation
lemma exists_pathChain (t : SingularSimplex X 1) : ∃ x y, ∃
    (p : Path x y), generator t = pathChain R p := by
 let f : C(↥I, X) := t.comp ⟨intervalHomeomorph.symm, intervalHomeomorph.symm.continuous⟩; refine ⟨f 0, f 1, ⟨f, rfl, rfl⟩, congrArg _ (ContinuousMap.ext fun s =>?_ )⟩; change t s = t (intervalHomeomorph.symm (intervalHomeomorph s)); simp
variable [PathConnectedSpace X]
def chosenPath (x y : X) : Path x y := (PathConnectedSpace.joined x y).some
def pathContraction (x : X) : Chains R X 0 →ₗ[R] Chains R X 1 :=
    linearExtend fun f => pathChain R (chosenPath x (f (vertex 0)))
lemma pathContraction_point (x y : X) : pathContraction R x (pointChain R y) = pathChain R
    (chosenPath x y) := linearExtend_generator _ _
lemma boundary_pathContraction (x : X) (c : Chains R X 0) : boundary R 0
    (pathContraction R x c) = c-Chains.augmentation R c • pointChain R x := by
 refine DFunLike.congr_fun (show (boundary R 0).comp (pathContraction R x)=LinearMap.id-(LinearMap.toSpanSingleton R _ (pointChain R x)).comp (Chains.augmentation R) from ext ?_) c; intro t; generalize e : t (vertex 0)=y; rw [(zeroSimplex_constant t).trans (congrArg (ContinuousMap.const _) e)]; simp only [LinearMap.comp_apply,LinearMap.sub_apply,augmentation_generator,LinearMap.toSpanSingleton_apply,one_smul]; exact (by rw [← pointChain,pathContraction_point,boundary_pathChain]; rfl)
end Paths
namespace Homology
open Paths
variable (R : Type*) [CommRing R] {X : Type*} [TopologicalSpace X]
def augmentation : Homology R X 0 →ₗ[R] R := ((singularComplex R X).boundariesInCycles 0).liftQ ((Chains.augmentation R).comp (((singularComplex R X).Z 0).subtype : ((singularComplex R X).Z 0) →ₗ[R] Chains R X 0)) (fun ⟨_,h⟩ (v : _) => by obtain ⟨x,e⟩:=v; subst_vars; exact Chains.augmentation_boundary R x) -- rcases
lemma augmentation_class (x h) : augmentation R
    ((singularComplex R X).cl x h) = Chains.augmentation R x := rfl
@[simp] lemma aug_move (f : C(X, X)) (x) : augmentation R (inducedLinearMap R f 0 x) = augmentation R x := by obtain ⟨x, h, rfl⟩ := (singularComplex R X).exists_representative _ x; exact augmentation_step ..
variable (X)
def degreeZeroEquiv [PathConnectedSpace X] : Homology R X 0 ≃ₗ[R] R :=
    LinearEquiv.ofBijective (augmentation R) (by
 let x : X := Classical.arbitrary X; constructor
 · apply LinearMap.ker_eq_bot.mp; apply eq_bot_iff.mpr; intro c t; obtain ⟨c, h, rfl⟩ := (singularComplex R X).exists_representative _ c; erw [Submodule.mem_bot, ChainComplex.class_eq_zero_iff]; change Chains.augmentation R c = 0 at t; exact ⟨Paths.pathContraction R x c, by change boundary R 0 _ = c; erw [Paths.boundary_pathContraction, t, zero_smul, sub_zero]⟩
 intro r; refine ⟨r • ((singularComplex R X).cl (pointChain R x) ((singularComplex R X).cycle_zero _)),?_⟩; erw [map_smul, augmentation_class, augmentation_generator]; exact mul_one _)
end Homology
namespace Paths
variable (R : Type*) [CommRing R] {X : Type*} [TopologicalSpace X] {x y z : X}
lemma boundary_of_supported_point (w : X) : supportedIn R {w} 1 ≤ LinearMap.range
    (boundary (X := X) R 1) := by
 apply carrier_le; intro f h; rw [show f = ContinuousMap.const (DomainSimplex 1) w from ContinuousMap.ext h]; refine ⟨generator (ContinuousMap.const _ w),?_⟩; simp [Fin.sum_univ_succ, ContinuousMap.const_comp]
lemma boundary_path_difference {p q : Path x y} (T : p.Homotopy q) :
    pathChain R p-pathChain R q∈LinearMap.range (boundary R 1) := by
 rw [show pathChain R p = pushforward R p.toContinuousMap 1 (generator intervalSimplex) from (pushforward_generator ..).symm, show pathChain R q = pushforward R q.toContinuousMap 1 (generator intervalSimplex) from (pushforward_generator ..).symm, Prism.homotopy_eq_succ_degree R T.toHomotopy]; apply Submodule.add_mem (LinearMap.range (boundary (X := X) R 1)) (LinearMap.mem_range_self (boundary R 1) _)
 rw [show boundary R 0 (generator intervalSimplex) = pointChain R 1-pointChain R (0 :↥I) from boundary_intervalSimplex R (ContinuousMap.id _), map_sub]; apply Submodule.sub_mem
 · exact boundary_of_supported_point R y (Prism.preserves_support R T.toHomotopy (U := {1}) (by rintro t _ (h : _ = 1); subst_vars; exact T.target t) _ (of_generator (fun _ => rfl)))
 exact boundary_of_supported_point R x (Prism.preserves_support R T.toHomotopy (U := {0}) (by rintro t _ (h : _ = 0); subst_vars; exact T.source t) _ (of_generator (fun _ => rfl)))
def start : C(↥I,↥I) := ⟨fun t => ⟨(t : ℝ)/2, div_nonneg t.prop.1 (by norm_num), by linarith [t.prop.2]⟩, by fun_prop⟩
def stop : C(↥I,↥I) := ⟨fun t => ⟨((t : ℝ)+1)/2, by constructor <;> linarith [t.prop.1, t.prop.2]⟩, by fun_prop⟩
variable (p : Path x y) (q : Path y z)
instance : ContractibleSpace I :=
    (convex_Icc (𝕜 := ℝ) 0 (1 : ℝ)).contractibleSpace (nonempty_Icc.mpr zero_le_one)
lemma boundary_interval_subdivision : generator intervalSimplex-generator
    (start.comp intervalSimplex)-generator (stop.comp intervalSimplex) ∈ LinearMap.range
    (boundary R 1) := by
 apply ((singularComplex R (↥I)).void_iff 1).1 (Chains.vanishes_of_contractible R 0); apply ((singularComplex R (↥I)).cycle_succ_iff ..).2; change boundary R 0 _ = 0; rw [map_sub, map_sub, show boundary R 0 (generator intervalSimplex) = pointChain R (1 :↥I)-pointChain R (0 :↥I) from boundary_intervalSimplex R (ContinuousMap.id _), boundary_intervalSimplex, boundary_intervalSimplex, show start 0 = 0 from Subtype.ext (by simp [start]), show start 1 = stop 0 from Subtype.ext (by simp [start, stop]), show stop 1 = 1 from Subtype.ext (by norm_num [stop])]; abel
lemma boundary_of_concatenation : pathChain R
    (p.trans q)-pathChain R p-pathChain R q ∈ LinearMap.range (boundary R 1) := by
 have s : (p.trans q).toContinuousMap.comp start = p.toContinuousMap := by
   apply ContinuousMap.ext; intro t; change p.trans q (start t) = p t; rw [← Path.extend_extends', Path.extend_trans_of_le_half p q (by change (t : ℝ)/2 ≤ 1/2; linarith [t.prop.2])]; convert p.extend_extends' t using 2; change 2*((t : ℝ)/2) = _; ring
 have t : (p.trans q).toContinuousMap.comp stop = q.toContinuousMap := by
   apply ContinuousMap.ext; intro t; change p.trans q (stop t) = q t; rw [← Path.extend_extends', Path.extend_trans_of_half_le p q (by change 1/2 ≤ ((t : ℝ)+1)/2; linarith [t.prop.1])]; convert q.extend_extends' t using 2; change 2*(((t : ℝ)+1)/2)-1 = _; ring
 have h : pushforward R (p.trans q).toContinuousMap 1 (generator intervalSimplex - generator (start.comp intervalSimplex) - generator (stop.comp intervalSimplex)) ∈ LinearMap.range (boundary R 1) := (inducedMap R _).boundaries (show _ from boundary_interval_subdivision R); rw [map_sub, map_sub, pushforward_generator, pushforward_generator, pushforward_generator, ← ContinuousMap.comp_assoc, s, ← ContinuousMap.comp_assoc, t] at h; exact h

variable [SimplyConnectedSpace X]
lemma boundary_after_contraction_path : pathChain R p-pathContraction R z
    (boundary R 0 (pathChain R p))∈LinearMap.range (boundary R 1) := by
 let u := chosenPath z x; let v := chosenPath z y; have a := boundary_of_concatenation R u p; have H : (u.trans p).Homotopic v := Path.Homotopic.Quotient.eq.mp (Subsingleton.elim ..); have h := boundary_path_difference R H.some; rw [boundary_pathChain, map_sub, pathContraction_point, pathContraction_point]; exact Eq.mp (by congr 1; change pathChain R _-_ - (pathChain R _-_-_) = pathChain R _-(pathChain R v-pathChain R u); abel) (Submodule.sub_mem _ h a)
-- binder z maybe implicit ok?
lemma boundary_after_contraction (z : X) (x : Chains R X 1) : x-pathContraction R z
    (boundary R 0 x) ∈ LinearMap.range (boundary R 1) := by
 refine mem_of_generators (M := (LinearMap.range (boundary (X := X) R 1)).comap (LinearMap.id-(pathContraction R z).comp (boundary R 0))) ?_ x; intro f; obtain ⟨x, y, p, r⟩ := exists_pathChain R f; rw [r]; exact boundary_after_contraction_path _ _
theorem vanishes_first : Subsingleton (Homology R X 1) := by
 erw [Homology, (singularComplex R X).void_iff]; intro c h; erw [ChainComplex.cycle_succ_iff] at h; change boundary R 0 c = 0 at h; have a := boundary_after_contraction R (Classical.arbitrary X) c; erw [h, map_zero, sub_zero] at a; exact a
end Paths
end
end AlgebraicTopology.SingularChains

end

end OAI
