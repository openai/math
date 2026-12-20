module
public import OAI.NumberTheory.EllipticRank.SAM.BarrierStd

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}

namespace Barrier
variable {I J A : NSA.Obj.{0}} {n : ℕˢ}
variable (p : Net I J)

abbrev W (n : ℕˢ) (J A : NSA.Obj.{0}) := Trail n J ×ᵢ A
/-- Lazy walk data plus auxiliary randomness. -/
abbrev Seed (n : ℕˢ) (I J A : NSA.Obj.{0}) := I ×ᵢ W n J A
abbrev Ticket (n : ℕˢ) (J A : NSA.Obj.{0}) := Hinge.Ticket (W n J A)

@[internal] def vertex (s : ℕˢ) : Seed n I J A ⟶ᵢ I := ★(Std.vertex p s)

theorem vertex_walk (s : ℕˢ) (z : Seed n I J A) :
    vertex p s z = walk p (ifst (isnd z)) s (ifst z) := by standardize; rfl

@[internal] def frame (t : ℕˢ) : HPerm (Seed n I J A) := ★(Std.frame p t)

theorem balanced (n) (A : NSA.Obj.{0}) (s : ℕˢ) :
    Balanced (vertex (n:=n) (A:=A) p s) := by
  standardize; exact ⟨_,Std.frame p s,fun _ => rfl⟩

@[internal] def left (k : HFin n) : Net (W n J A) (W n J A) := ★(Std.left k)
@[internal] def right (k : HFin n) : Net (W n J A) (W n J A) := ★(Std.right k)
@[internal] def swap (k : HFin n) : HPerm (Seed n I J A) := ★(Std.swap p k)

/-- Net of permutations each keeping one side of the walk fixed
(`fixed_vertex`); lift mild expansion from base expansion via hinge
in frame at k (`swap_projects`, `mild`). See BarrierStd for moves. -/
@[internal] def gate (k : HFin n) : Net (Seed n I J A) (Ticket n J A) :=
  ★(Std.gate p k)

theorem fixed_vertex (k : HFin n) (t : Ticket n J A) (z : Seed n I J A)
    (s : ℕˢ) (l : s ≤ n)
    (h : ifst (ifst t) = std true ↔ hval k < s) :
    vertex p s (gate p k t z) = vertex p s z := by
  standardize with l h; exact Std.fixed _ _ _ _ _ l h

variable [Testable I] [Testable J] [Testable A] [Nonempty I] [Nonempty J] [Nonempty A]
variable [Testable (Trail n J)]

theorem swap_projects (k : HFin n) :
    Hinge.Projects p V (swap (A:=A) p k) := by
  intro F l
  let f i (x : Trail n J) (a : A) := (F i).d (F (ifst (swap p k (ipair i (ipair x a))))) ^ 2
  have lf : Legal f := by unfold f; legal
  have eq :
      gap (fun z => F (ifst z)) (fun z => F (ifst (swap (A:=A) p k z))) =
        ravg (fun i => ravg (fun x => ravg (fun a => f i x a))) := by
    unfold gap; rw [ravg_pair _]; congr; funext; rw [ravg_pair _]; simp [f]
  rw [eq, ravg_swap _]
  rw [ravg_put k _]

  symm; focus_sum; intro x
  rw [ravg_pair _]
  unfold edge
  focus_sum; intro j
  rw [←ravg_const (I:=Bit) (ravg (fun i => (F i).d (F (p j i)) ^ 2))]
  focus_sum; intro b

  classical
  have v (i : I) (a : A) :
      ifst (swap p k (ipair i (ipair (put x k (ipair j b)) a))) =
        if b = std true then p j i else hsymm (p j) i := by
    standardize
    rw [Std.swap_vertex _ _ _ j b (by simp)]
    cases b <;> simp
  simp_rw [f,v,ravg_const]
  split_ifs
  · rfl
  · rw [←ravg_equiv (p j) _]
    congr; funext; rw [hsymm_apply_apply,Flag.d_comm]

theorem mild {c : Clock G} (ex : Expands c.d V p) (k : HFin n) :
    Mix.Mild c V (gate (A:=A) p k) := by
  have j : HFinite J := inferInstance; have a : HFinite A := inferInstance
  have j' : Nonempty J := inferInstance; have a' : Nonempty A := inferInstance
  have both : ∀ w : W n J A, Function.Bijective fun u => left k u (right k u w) := by
    change (∀ w, Function.Injective _ ∧ Function.Surjective _)
    unfold Function.Injective Function.Surjective
    standardize with j a j' a'
    exact Std.both k
  apply (Hinge.mild _ _ _ ex both (swap_projects p k)).equiv (hsymm (frame p (hval k)))
  standardize; intro t z
  simp [Std.gate,Std.act]

end Barrier
end OAI.NumberTheory.EllipticRank.SAM
