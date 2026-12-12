module

public import OAI.AlgebraicGeometry.ZilberPink.Listing.ComputableInstances
public import Mathlib.Topology.Compactness.Compact

/-!
# Semidecision by compact sampling

Let unknowns y(x) range independently in a nonempty compact set
for each x, with a constraint for each pair of unknowns. The
constraint is closed, at each fixed pair. If a statement about
y(x), open at fixed x, holds uniformly over satisfying assignments,
there is already a finite certificate. In the case of effective
semialgebraic data, we can semidecide the existence of such x.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Listing

open OAI.NumberTheory.Transcendence Effective Geo

open Set Classical

variable {X Y : Type}

structure Puzzle (X Y : Type) where
  ok : X → Y → Prop
  edge : X → X → Y → Y → Prop

namespace Puzzle
variable (P : Puzzle X Y)

def valid (f : X → Y) := (∀ x, P.ok x (f x)) ∧ ∀ x y, P.edge x y (f x) (f y)

def Good [TopologicalSpace Y] : Prop :=
  (∀ x, IsCompact {v | P.ok x v}) ∧
  (∀ x y, IsClosed {p : Y × Y | P.edge x y p.1 p.2}) ∧
  (∀ x, ∃ v, P.ok x v)

def certificate (T : X → Y → Prop) (n : ℕ) : Prop :=
  ∃ k : Fin n, ∃ x : Fin n → X, ∀ v : Fin n → Y,
    (∀ i, P.ok (x i) (v i)) → (∀ i j, P.edge (x i) (x j) (v i) (v j)) → T (x k) (v k)

variable [TopologicalSpace Y]

lemma certificate_iff (h : P.Good) (T : X → Y → Prop)
    (o : ∀ x, IsOpen {v | T x v}) :
    (∃ n, P.certificate T n) ↔ ∃ x, ∀ f, P.valid f → T x (f x) := by
  constructor
  · rintro ⟨n,k,x,c⟩
    exact ⟨_,fun f v => c (f ∘ x) (fun _ => v.1 _) (fun _ _ => v.2 _ _)⟩
  · rintro ⟨x,t⟩
    let edge (p : X × X) := {f : X → Y | P.edge p.1 p.2 (f p.1) (f p.2)}
    obtain ⟨u,e⟩ := ((isCompact_univ_pi h.1).inter_right
      ((o x).isClosed_compl.preimage (continuous_apply x))).elim_finite_subfamily_closed edge
        (fun p => (h.2.1 p.1 p.2).preimage
          (show Continuous (fun f : X → Y => (f p.1, f p.2)) by fun_prop))
        (Set.disjoint_left.mpr fun f ⟨a,b⟩ c =>
          b (t f ⟨fun _ => a _ trivial,fun x y => mem_iInter.mp c (x,y)⟩))
    let S := insert x (u.image Prod.fst ∪ u.image Prod.snd)
    have hx : x ∈ S := Finset.mem_insert_self ..
    let r := Fintype.equivFin S
    refine ⟨_,r ⟨x,hx⟩,fun i => r.symm i,fun v ok step => ?_⟩
    simp only [r.symm_apply_apply]
    choose d hd using h.2.2
    let f y := if hy : y ∈ S then v (r ⟨y,hy⟩) else d y
    by_contra bad
    refine eq_empty_iff_forall_notMem.mp (Set.disjoint_iff_inter_eq_empty.mp e) f ⟨⟨?_,?_⟩,?_⟩
    · intro y _
      change P.ok y (f y)
      unfold f
      split_ifs with hy
      · simpa using ok (r ⟨y,hy⟩)
      · exact hd _
    · change ¬ T x (f x)
      simpa only [f,dite_eq_left hx]
    · refine mem_iInter₂.mpr (fun p hp => ?_)
      have a : p.1 ∈ S := Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ hp))
      have b : p.2 ∈ S := Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ hp))
      simpa [edge,f,a,b] using step (r ⟨_,a⟩) (r ⟨_,b⟩)

variable [SACode X] [SACode Y]
lemma can_test (h : P.Good)
    (ok : Can (esa (fun p : X × Y => P.ok p.1 p.2)))
    (edge : Can (esa (fun p : X × X × Y × Y => P.edge p.1 p.2.1 p.2.2.1 p.2.2.2)))
    (xx : Can (saQuant X)) (yy : Can (saQuant Y)) :
    Can (ALL (T : X → Y → Prop) (_ : ∀ x, IsOpen {v | T x v}),
      esa (fun p : X × Y => T p.1 p.2) ⟶ₑ
        semi (∃ x, ∀ f, P.valid f → T x (f x))) := by
  eff_intro T o _
  rw [← P.certificate_iff h T o]
  eff_have : getE (P.certificate T)
  · eff_intro n
    eff_apply esa.decide
    unfold certificate
    esa_eff
  eff

end Puzzle
end OAI.AlgebraicGeometry.ZilberPink.Listing
