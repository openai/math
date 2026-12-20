module
public import OAI.NumberTheory.EllipticRank.SAM.Hinge

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

namespace Barrier.Std

open Classical _root_.OAI.NumberTheory.EllipticRank.SAM.Path

variable {I J A : Type} {n : ℕ}

def Regular (r : A → Equiv.Perm A) := ∀ a, Function.Bijective (fun u => r u a)

def rot (A : Type) : A → Equiv.Perm A :=
  if h : ∃ r : A → Equiv.Perm A, Regular r then h.choose else fun _ => .refl _

theorem regular (A : Type) [Finite A] [Nonempty A] : Regular (rot A) := by
  let _ := Fintype.ofFinite A
  let n := Fintype.card A
  have : NeZero n := ⟨Fintype.card_pos.ne'⟩
  let e : A ≃ Fin n := Fintype.equivFin A
  have h : ∃ r : A → Equiv.Perm A, Regular r := by
    refine ⟨fun u => e.trans ((Equiv.addLeft (e u)).trans e.symm), fun a => ?_⟩
    exact (e.trans ((Equiv.addRight (e a)).trans e.symm)).bijective
  rw [rot,dite_eq_left h]; exact h.choose_spec

abbrev W (n : ℕ) (J A : Type) := (Fin n → J × Bool) × A
abbrev Seed (n : ℕ) (I J A : Type) := I × W n J A

/-- Refresh part of residual, holding the left walk segment (through vertex k)
fixed when applied in frame at k. -/
def left (k : Fin n) (u : W n J A) : Equiv.Perm (W n J A) :=
  (Equiv.piCongrRight fun r =>
    if r < k then .refl _ else rot _ (u.1 r)).prodCongr (rot A u.2)

/-- Complementary refresh, holding right fixed. -/
def right (k : Fin n) (u : W n J A) : Equiv.Perm (W n J A) :=
  (Equiv.piCongrRight fun r =>
    if r < k then rot _ (u.1 r) else .refl _).prodCongr (.refl A)

theorem both (k : Fin n) [Finite J] [Nonempty J] [Finite A] [Nonempty A]
    (w : W n J A) : Function.Bijective fun u => left k u (right k u w) := by
  let e (α : Type) [Finite α] [Nonempty α] (x : α) :=
    Equiv.ofBijective _ (regular α x)
  let E := (Equiv.piCongrRight fun r => e _ (w.1 r)).prodCongr (e A w.2)
  convert E.bijective using 1
  funext u
  refine Prod.ext ?_ rfl
  funext r
  by_cases h : r < k <;> simp [left,right,h,E,e]

def flip (k : Fin n) : Equiv.Perm (W n J A) :=
  (Equiv.piCongrRight fun r =>
    if r=k then (Equiv.refl J).prodCongr (Equiv.swap false true)
    else .refl _).prodCongr (.refl A)

/-- change vertex frame without changing residual walk data -/
def change (g : A → Equiv.Perm I) : Equiv.Perm (I × A) where
  toFun z := (g z.2 z.1,z.2)
  invFun z := ((g z.2).symm z.1,z.2)
  left_inv _ := by simp
  right_inv _ := by simp

variable (p : J → Equiv.Perm I)

def crossed (k : Fin n) : Equiv.Perm (Seed n I J A) :=
  change fun w => stepK p (w.1 k)

/-- Flip laziness at crossing, holding right fixed. Works in kth vertex frame. -/
def swap (k : Fin n) : Equiv.Perm (Seed n I J A) :=
  (crossed p k).trans (((Equiv.refl I).prodCongr (flip k)).trans (crossed p k).symm)

theorem swap_vertex (k : Fin n) (z : Seed n I J A) (j : J) (b : Bool) (h : z.2.1 k = (j,b)) :
    (swap p k z).1 = (if b then p j else (p j).symm) z.1 := by
  cases b <;> simp [swap,crossed,change,flip,h,stepK]

def frame (t : ℕ) : Equiv.Perm (Seed n I J A) :=
  change fun w => follow (stepK p) w.1 t

abbrev Ticket (n : ℕ) (J A : Type) := (Bool × Bool) × W n J A

def act (k : Fin n) (t : Ticket n J A) : Equiv.Perm (Seed n I J A) :=
  Hinge.Std.move (left k) (right k) (swap p k) t

def gate (k : Fin n) (t : Ticket n J A) : Equiv.Perm (Seed n I J A) :=
  (frame p k.val).trans ((act p k t).trans (frame p k.val).symm)

def vertex (s : ℕ) (z : Seed n I J A) := follow (stepK p) z.2.1 s z.1

theorem vertex_step (s : ℕ) (sn : s < n) (z : Seed n I J A) :
    vertex p (s+1) z = stepK p (z.2.1 ⟨s,sn⟩) (vertex p s z) := by simp [vertex,follow,sn]

theorem along {s t : ℕ} (l : s ≤ t) (tn : t ≤ n) {z w : Seed n I J A}
    (e : ∀ r : Fin n, s ≤ r.val → r.val < t → z.2.1 r = w.2.1 r) :
    vertex p s z = vertex p s w ↔ vertex p t z = vertex p t w := by
  induction t, l using Nat.le_induction with
  | base => rfl
  | succ t st ih =>
    rw [ih (by omega) (fun _ a b => e _ a (by omega)),
      vertex_step _ t tn, vertex_step _ t tn,e _ st (show t < t+1 from by omega)]
    exact (Equiv.apply_eq_iff_eq _).symm

theorem fixed (k : Fin n) (t : Ticket n J A) (z : Seed n I J A) (s : ℕ) (sn : s ≤ n)
    (h : t.1.1 = true ↔ k.val < s) :
    vertex p s (gate p k t z) = vertex p s z := by
  have f : frame p k.val (gate p k t z) = act p k t (frame p k.val z) := by simp [gate]
  have v := congrArg Prod.fst f
  change vertex p k.val (gate p k t z) = _ at v
  have w := congrArg Prod.snd f
  change (gate p k t z).2 = _ at w
  rcases t with ⟨⟨_|_,b⟩,u⟩
  · simp at h
    apply (along p h k.isLt.le ?_).mpr v
    intro r _ l; rw [w]
    have : r < k := l
    simp [act,Hinge.Std.move,left,this,frame,change]
  · simp at h
    cases b
    · apply (along p h.le sn ?_).mp v
      intro r l _; rw [w]
      have : ¬r < k := not_lt_of_ge (show k ≤ r from l)
      simp [act,Hinge.Std.move,right,this,frame,change]
    · refine (along p (show k.val+1 ≤ s from h) sn ?_).mp ?_
      · intro r l _; rw [w]
        have : r ≠ k := by intro e; rw [e] at l; omega
        simp [act,Hinge.Std.move,swap,crossed,change,flip,this,frame]

      · rw [vertex_step _ _ k.isLt,vertex_step _ _ k.isLt,w,v]
        exact (Equiv.apply_symm_apply _ _)

end Barrier.Std
end OAI.NumberTheory.EllipticRank.SAM
