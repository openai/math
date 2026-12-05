module

public import OAI.AlgebraicTopology.SimplexHomotopy.ShellRelations

namespace OAI

@[expose] public section
/-!
Extending homotopies from the boundary of a simplex with prescribed endpoint data.
-/
namespace AlgebraicTopology.SimplexHomotopy
open Function Set Filter Topology TopologicalSpace SingularChains SingularChains.Chains Faces
open scoped unitInterval
noncomputable section
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Set X}
namespace RadialExpansion
variable (p : RadialExpansion A)
-- H fixed elsewhere, change at top. No filler assumption for all boundary (only top rel hom).
include p
lemma extend_at_endpoint (f : C(I × X, Y)) (g : C(X, Y)) (u : C(I × X, Y))
    (v : ∀ x : X, u (0, x) = f (1, x)) (w : ∀ x : X, u (1, x) = g x) (q : ∀ t : I,∀ x ∈ A, u (t, x) = f (1, x)) : ∃ H : C(I × X, Y),
     (∀ t ∈ ({0} : Set (↥I)),∀ x : X, H (t, x) = f (t, x)) ∧ (∀ t : I,∀ x ∈ A, H (t, x) = f (t, x)) ∧ ∀ x : X, H (1, x) = g x := by
 let W := endpoints ×ˢ (univ : Set X) ∪ univ ×ˢ A; let z := interval.product p; let L : Set (I × W) := {x | x.2.val.1 = 1}; let V : Set (I × W) := {x | x.2.val.1 = 0 ∨ x.2.val.2 ∈ A};
 let h (x:V):= f x.val.2.val; let a (x:L):= u (x.val.1,x.val.2.val.2); have e {x:I × W} (b : x∈L) (k:x∈V) : h ⟨x,k⟩=a ⟨x,b⟩ := by
   rcases k with o|o; exact zero_ne_one (o.symm.trans b) |>.elim
   unfold h a; dsimp; rw [q x.1 _ o]; exact congrArg f (Prod.ext b rfl) -- .. args
 have i : IsClosed V := (isClosed_eq (by fun_prop) continuous_const).union (p.closed.preimage (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))); have l : IsClosed L := isClosed_eq (by fun_prop) continuous_const
 have j : V ∪ L = univ := by
   apply eq_univ_of_forall; intro x; rcases (show x.2.val ∈ endpoints ×ˢ (univ : Set X) ∪ univ ×ˢ A from x.2.prop) with b|b; rcases b.1 with z|h; exact Or.inl (.inl z); exact Or.inr h; exact Or.inl (.inr b.2)
 obtain ⟨G, p0, t⟩ := paste_closed i l j ⟨h, by unfold h; fun_prop⟩ ⟨a, by unfold a; fun_prop⟩ (fun _ c d => e d c); let K (x : W) : f x.val = G (0, x) := by
     rcases (show (0, x) ∈ V ∪ L from j ▸ mem_univ _) with b|b; exact (p0 ⟨(0, x), b⟩).symm; have k : (1, x.val.2) = x.val := Prod.ext (Eq.symm (show x.val.1 = 1 from b)) rfl; exact ((t ⟨(0, x), b⟩).trans ((v _).trans (congrArg f k))).symm
 obtain ⟨J, c, Z⟩ := z.extend_homotopy f G K; refine ⟨J.comp (ContinuousMap.prodMk (.const _ 1) (.id _)),?_,?_,?_⟩; intro t b x; let X' : W := ⟨(t, x), Or.inl ⟨Or.inl (show t = 0 from b), mem_univ _⟩⟩; exact (Z (1, X')).trans (p0 ⟨(1, X'), Or.inl (show t = 0 from b)⟩); intro t x k; let K : W := ⟨(t, x), Or.inr ⟨mem_univ _, k⟩⟩; exact (Z (1, K)).trans (p0 ⟨(1, K), Or.inr k⟩); intro x; let L : W := ⟨(1, x), Or.inl ⟨Or.inr (show (1 :↥I) ∈ ({1} : Set (↥I)) from rfl), mem_univ _⟩⟩; exact (Z (1, L)).trans ((t ⟨(1, L), rfl⟩).trans (w _))
end RadialExpansion
namespace SkeletalHomotopy
variable {X : Type} [TopologicalSpace X] (x : X) (n : ℕ)
def NullHomotopicRelBoundary :=
    ∀ (f : BasedSimplex x n), f.act.HomotopicRel (BasedSimplex.constant x n).act (boundary n)
variable {x n} {p : ℕ → Prop}
abbrev IsConstantAt (a : SingularSimplex X n) : Prop := ∀ y, a y=x -- arg x implicit? simplify binder
-- arrangement up to degree k cells, compatible faces and preserving constants
structure ContractionSystem (x : X) (p : ℕ → Prop) (m : ℕ) where
    homotopy : ∀ n : ℕ, SingularSimplex X n → C(I × DomainSimplex n,X) -- total but restrict props < budget. classical pick later.
    at_zero (n : ℕ) (v : n ≤ m) (f : SingularSimplex X n) (t) : homotopy n f (0, t) = f t
    at_one (n : ℕ) (v : n ≤ m) (u : p n) (f : SingularSimplex X n) (t) : homotopy n f (1, t) = x
    const (n : ℕ) (v : n ≤ m) (t) : homotopy n (ContinuousMap.const _ x) t = x
    face_compat (n : ℕ) (v : n+1 ≤ m) (f : SingularSimplex X (n+1)) (t : I) (s : DomainSimplex n) (i) : homotopy (n+1) f (t, facet i s) = homotopy n (f.comp (facet i)) (t, s)

section
-- face extension along p. If demand target fixed, require solved NullHomotopicRelBoundary and *all face-ends x*.
variable (r : BasedSimplex x n)
def terminalSlice (F : C(I× DomainSimplex n, X)) : C(DomainSimplex n, X) :=
    F.comp (ContinuousMap.prodMk (.const _ 1) (.id _))
theorem extend_boundary_homotopy (d : SingularSimplex X n) (L : C(I×(boundary n), X))
    (w : ∀ x:boundary n,d x.val=L (0,x)) (k : p n → ∀ x': boundary n,L (1,x')=x)
    (h : p n→ NullHomotopicRelBoundary x n) : ∃ V:C(I×DomainSimplex n,X), (∀ x,V (0,x)=d x) ∧
    (∀ a:I, ∀ t : boundary n,V (a,t.val)=L (a,t)) ∧ (p n→ ∀ t: DomainSimplex n,V (1,t)=x) := by
 let z := RadialExpansion.Simplex.radialExpansion n; obtain ⟨g, F, H⟩ := z.extend_homotopy d L w; by_cases v : p n; swap; exact ⟨g, F, fun a t => H (a, t), fun t => (v t).elim⟩
 let r : BasedSimplex x n := ⟨terminalSlice g, fun y b => (H (1, ⟨y, b⟩)).trans (k v _)⟩; obtain ⟨Y⟩ := h v r; obtain ⟨G, l, q, a⟩ := z.extend_at_endpoint g (ContinuousMap.const _ x) Y.toHomotopy.toContinuousMap (fun x => Y.map_zero_left x) (fun x => Y.map_one_left x) (fun t x v => Y.eq_fst _ v);
 exact ⟨G, fun y => (l 0 rfl y).trans (F y), fun x t => (q x t t.prop).trans (H (x, t)), fun _ => a⟩
end
end SkeletalHomotopy
end
end AlgebraicTopology.SimplexHomotopy

end

end OAI
