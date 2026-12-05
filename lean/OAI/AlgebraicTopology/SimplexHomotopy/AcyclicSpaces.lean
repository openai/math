module

public import OAI.AlgebraicTopology.SimplexHomotopy.Skeleton

/-! Every based simplex of a simply connected acyclic space is null-homotopic relative to its boundary. -/

namespace OAI

open AlgebraicTopology.SimplexGeometry

@[expose] public section
/-!
# A simply connected acyclic space has the trimming property on arbitrary finite families of
singular simplices

Track coherences at all faces, so this is genuine null motion of the entire carrier.
The condition includes *all* simplices of finitely bounded dimension at once.
-/
namespace AlgebraicTopology.SimplexHomotopy.SkeletalHomotopy
open Set Function Filter Topology TopologicalSpace SingularChains SingularChains.Chains Faces
open scoped unitInterval
noncomputable section
variable {X : Type} [TopologicalSpace X] {n m : ℕ} {x : X} {p : ℕ → Prop}
namespace ContractionSystem
variable (t : ContractionSystem x p m)
def endpoint (f : SingularSimplex X n) : SingularSimplex X n :=
    (t.homotopy n f).comp (ContinuousMap.prodMk (.const _ 1) (.id _))
section
variable (h : n+1 ≤ m) (v : p n)
include h v
def basedEndpoint (f : SingularSimplex X (n+1)) : BasedSimplex x (n+1) where
 act := endpoint t f
 front y w := by obtain ⟨i, v'⟩ := w; obtain ⟨y, rfl⟩ := (mem_range_facet y i).2 v'; exact (t.face_compat n h f 1 y i).trans (t.at_one n (by omega) v (f.comp (facet i)) y)
lemma class_eq_endpoint (f : BasedSimplex x (n+1)) : f.toClass =
    (basedEndpoint t h v f.act).toClass := BasedSimplex.class_eq_iff.mpr (by
   refine ⟨{ toContinuousMap := t.homotopy _ f.act
             map_zero_left := t.at_zero _ h _
             map_one_left _ := rfl
             prop' s:= fun x w=>?_ }⟩; obtain ⟨i,q⟩:=w; obtain ⟨x,rfl⟩:= (mem_range_facet _ i).2 q; exact ((t.face_compat n h _ s x i).trans (show t.homotopy n (f.act.comp (facet i)) (s,x)=_ from by rw [show f.act.comp (facet i)=ContinuousMap.const _ _ from ContinuousMap.ext (fun z=> f.front (facet i z) (facet_mem_boundary ..))]; exact t.const n (by omega) _)).trans (f.front _ (facet_mem_boundary ..)).symm) -- w shadow stale
end
include t in
theorem nullHomotopic_succ (h : n+2 ≤ m) (e : n ≥ 1) (v : p n)
    (k : Subsingleton (Homology ℤ X (n+1))) : NullHomotopicRelBoundary x (n+1) := by
 have h' : n+1 ≤ m := by omega
 let := (BasedSimplex.shellRelation x (n+1)).addCommGroup (by omega); let Z : Chains ℤ X (n+1) →ₗ[ℤ] BasedSimplex.HomotopyClass x (n+1) := linearExtend (fun y=> (basedEndpoint t h' v y).toClass)
 have E : Z.comp (boundary ℤ (n+1)) = 0 := by
    apply Chains.ext; intro y; let F : Fin (n+3) → BasedSimplex x (n+1) := fun i => basedEndpoint t h' v (y.comp (facet i)); have t' := BasedSimplex.alternating_sum_classes x (n+1) (by omega) F (by exact ⟨endpoint t y, fun i => ContinuousMap.ext (fun x => t.face_compat _ h y 1 x i)⟩); rw [LinearMap.comp_apply, boundary_generator, map_sum]; unfold Z; simp_rw [map_smul, linearExtend_generator]; exact t'
 intro f; let V : BasedSimplex x (n+1) := BasedSimplex.constant ..; have C : generator (R := ℤ) f.act - generator V.act ∈ (singularComplex ℤ X).Z (n+1) := by
    rw [ChainComplex.cycle_succ_iff]; change boundary ℤ n (generator (R := ℤ) f.act-generator V.act) = 0; rw [map_sub, sub_eq_zero, boundary_generator, boundary_generator]; refine Finset.sum_congr rfl (fun i t =>?_); rw [show f.act.comp (facet i) = V.act.comp (facet i) from ContinuousMap.ext (fun y => f.front _ (facet_mem_boundary ..))]
 obtain ⟨z,H⟩:= ChainComplex.void_iff .. |>.1 k C -- syntax test
 refine BasedSimplex.class_eq_iff.mp ?_; apply sub_eq_zero.mp; rw [class_eq_endpoint t h' v f, class_eq_endpoint t h' v V]; rw [show (basedEndpoint t h' v f.act).toClass = Z (generator f.act) from (linearExtend_generator (fun q => BasedSimplex.toClass (basedEndpoint t h' v q)) _).symm, show (basedEndpoint t h' v V.act).toClass = Z (generator V.act) from (linearExtend_generator (fun q => BasedSimplex.toClass (basedEndpoint t h' v q)) _).symm, ← map_sub,← show boundary ℤ (n+1) z = (generator f.act - generator V.act) from H]; exact DFunLike.congr_fun E z
end ContractionSystem
variable [SimplyConnectedSpace X]
namespace Base
-- dims below. use usual mathlib Path group relation
lemma nullHomotopic_zero : NullHomotopicRelBoundary x 0 := by
 intro f; let a : DomainSimplex 0 := vertex 0; have : Subsingleton (DomainSimplex 0) := inferInstanceAs (Subsingleton (↥(simplexSet (Fin 1)))); let p : Path (f.act a) x := (PathConnectedSpace.joined ..).some;
 refine ⟨{ toContinuousMap := p.toContinuousMap.comp .fst
           map_zero_left t := ?_
           map_one_left _ := p.target
           prop' t := fun _ h => (boundary_zero ▸ h).elim }⟩; rw [Subsingleton.elim t a]; exact p.source
lemma boundary_one (x : DomainSimplex 1) : x ∈ boundary 1 ↔ x = vertex 0 ∨ x = vertex 1 := by
 constructor; intro y; obtain ⟨i, y⟩ := y; obtain ⟨x, rfl⟩ := (Faces.mem_range_facet x i).2 y; have : Subsingleton (DomainSimplex 0) := inferInstanceAs (Subsingleton ↥(simplexSet (Fin 1))); rw [Subsingleton.elim x (vertex 0), face_vertex]; fin_cases i; exact Or.inr rfl; exact Or.inl rfl
 rintro (rfl|rfl); exact ⟨1, rfl⟩; exact ⟨0, rfl⟩
lemma nullHomotopic_one : NullHomotopicRelBoundary x 1 := by
 intro f; let h := SingularChains.Paths.intervalHomeomorph; let g : Path x x := ⟨f.act.comp ⟨h.symm, h.symm.continuous⟩, by
   change f.act (h.symm 0) = _; rw [show h.symm 0 = vertex 0 from (h.symm_apply_eq.mpr rfl)]; exact f.front _ ⟨1, rfl⟩, by change f.act (h.symm 1) = _; rw [show h.symm 1 = vertex 1 from (h.symm_apply_eq.mpr rfl)]; exact f.front _ ⟨0, rfl⟩⟩
 obtain ⟨p⟩ := Path.Homotopic.Quotient.eq.mp (show Path.Homotopic.Quotient.mk g = Path.Homotopic.Quotient.mk (.refl x) from Subsingleton.elim ..)
 have G (y : DomainSimplex 1) : f.act y = g (h y) := by change _ = f.act (h.symm (h y)); rw [Homeomorph.symm_apply_apply]
 refine ⟨{ toContinuousMap := p.toHomotopy.toContinuousMap.comp (ContinuousMap.prodMk .fst (SingularChains.Paths.intervalSimplex.comp .snd))
           map_zero_left y := (p.map_zero_left _).trans (G y).symm
           map_one_left y := p.map_one_left (h y)
           prop' t := fun y u => ?_ }⟩
 change p (t, h y) = _; rw [f.front y u]; rcases (boundary_one y).1 u with k|k; rw [k]; exact p.source t; rw [k]; exact p.target t
end Base

variable (x : X) (k : ∀ i, Subsingleton (Homology ℤ X (i+1)))
include k
lemma nullHomotopic_all_dimensions : ∀ i, NullHomotopicRelBoundary x i := by
 intro n; induction n using Nat.strong_induction_on with | h n ih =>
   cases n with
   | zero => exact Base.nullHomotopic_zero
   | succ n =>
     cases n with
     | zero => exact Base.nullHomotopic_one
     | succ n =>
       have t : Nonempty (ContractionSystem x (fun i => i ≤ (n+1)) (n+3)) := ContractionSystem.exists_through_dimension (fun i _ k => ih _ (by omega)) (fun i _ k => by exact Nat.le_trans (Nat.le_succ i) k); exact ContractionSystem.nullHomotopic_succ t.some le_rfl (by omega) (by exact le_rfl) (k _)
-- package result
lemma exists_contractionSystem (n : ℕ) : Nonempty (ContractionSystem x (fun _ => True) n) :=
    ContractionSystem.exists_through_dimension (fun i _t _ => nullHomotopic_all_dimensions x k i) (fun _ _ _ => trivial)
end
end AlgebraicTopology.SimplexHomotopy.SkeletalHomotopy

end

end OAI
