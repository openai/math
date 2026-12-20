module
public import OAI.NumberTheory.EllipticRank.XTR.Lab.Cable

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Lab
open NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {E : Lab C}
variable {H : Scale} {κ' : HX.Sig H} {C' : HX H κ'} {D : Lab C'}
variable {p : G.R} {q : H.R}

structure Parse (p : G.R) (q : H.R) (rel : E.Cut → D.Cut → Prop) : Prop where
  top : rel ⊤ ⊤
  bot : rel ⊥ ⊥
  inf {a b u v} : rel a u → rel b v → rel (a ⊓ b) (u ⊓ v)
  sup {a b u v} : rel a u → rel b v → rel (a ⊔ b) (u ⊔ v)
  mono {a b u v} : rel a u → rel b v → wall p a ≤ wall p b → wall q u ≤ wall q v

namespace Parse
variable {rel : E.Cut → D.Cut → Prop} (h : Parse p q rel)
include h

theorem eq {a b u v} (x : rel a u) (y : rel b v)
    (e : wall p a = wall p b) : wall q u = wall q v :=
  le_antisymm (h.mono x y e.le) (h.mono y x e.ge)

theorem compl {a b u v} (x : rel a u) (y : rel b v)
    (e : IsCompl (wall p a) (wall p b)) : IsCompl (wall q u) (wall q v) := by
  simp only [isCompl_iff,disjoint_iff,codisjoint_iff,← wall_inf,← wall_sup,
    ← wall_bot,← wall_top] at e ⊢
  exact ⟨h.eq (h.inf x y) h.bot e.1,h.eq (h.sup x y) h.top e.2⟩

theorem go {a a' b b' c u u' v v' w} (x : rel a u) (x' : rel a' u')
    (y : rel b v) (y' : rel b' v') (z : rel c w)
    (g : Go p a a' b b' c) : Go q u u' v v' w := by
  refine ⟨h.compl x x' g.left,h.compl y y' g.right,?_,?_⟩
  · exact h.mono x (h.sup (h.inf x y) (h.inf x y')) g.ports
  · exact h.mono (h.inf x y) z g.horn

end Parse

namespace Ports
variable {L : Type*} [Lattice L] {x y a b : L}

theorem symm (h : Ports x a b) : Ports x b a := by rwa [Ports,sup_comm]

theorem sup (h : Ports x a b) (k : Ports y a b) : Ports (x ⊔ y) a b :=
  sup_le (h.trans (sup_le_sup (inf_le_inf le_sup_left le_rfl) (inf_le_inf le_sup_left le_rfl)))
    (k.trans (sup_le_sup (inf_le_inf le_sup_right le_rfl) (inf_le_inf le_sup_right le_rfl)))

theorem sup_eq (h : Ports x a b) : x ⊔ b = (x ⊓ a) ⊔ b :=
  le_antisymm (sup_le (h.trans (sup_le_sup le_rfl inf_le_right)) le_sup_right)
    (sup_le_sup inf_le_left le_rfl)

variable [BoundedOrder L] [IsModularLattice L] (c : IsCompl a b)

include c

theorem cancel (e : x ≤ a) : (x ⊔ b) ⊓ a = x := by
  rw [sup_inf_assoc_of_le _ e,c.symm.inf_eq_bot,sup_bot_eq]

theorem inf_eq (h : Ports x a b) : (x ⊔ b) ⊓ a = x ⊓ a := by
  rw [h.sup_eq,cancel c inf_le_right]

theorem sup_inf (h : Ports x a b) (k : Ports y a b) :
    (x ⊔ y) ⊓ a = (x ⊓ a) ⊔ (y ⊓ a) := by
  rw [← (h.sup k).inf_eq c,
    show x ⊔ y ⊔ b = (x ⊓ a) ⊔ (y ⊓ a) ⊔ b by
      rw [sup_assoc,k.sup_eq,← sup_assoc,sup_right_comm,h.sup_eq,sup_right_comm],
    cancel c (sup_le inf_le_right inf_le_right)]

theorem inf_sup (h : Ports x a b) (k : Ports y a b) :
    (x ⊓ y) ⊔ a = (x ⊔ a) ⊓ (y ⊔ a) := by
  refine le_antisymm (le_inf (sup_le_sup inf_le_left le_rfl) (sup_le_sup inf_le_right le_rfl)) ?_
  rw [h.symm.sup_eq,sup_comm (x ⊓ b),sup_inf_assoc_of_le _ le_sup_right,
    inf_assoc, inf_comm b, k.symm.inf_eq c.symm,← inf_assoc,sup_comm a]
  exact sup_le_sup inf_le_left le_rfl

theorem inf (h : Ports x a b) (k : Ports y a b) : Ports (x ⊓ y) a b := by
  let z := x ⊓ y
  have e : (z ⊔ b) ⊓ a ≤ z :=
    le_inf
      ((inf_le_inf (sup_le_sup inf_le_left le_rfl) le_rfl).trans
        ((h.inf_eq c).le.trans inf_le_left))
      ((inf_le_inf (sup_le_sup inf_le_right le_rfl) le_rfl).trans
        ((k.inf_eq c).le.trans inf_le_left))
  change z ≤ _
  have g : z ≤ z ⊓ a ⊔ b := by
    calc
      _ ≤ (b ⊔ a) ⊓ (z ⊔ b) := le_inf (by rw [c.symm.sup_eq_top]; exact le_top) le_sup_left
      _ ≤ _ := by
        rw [sup_inf_assoc_of_le _ le_sup_right,sup_comm b,inf_comm a]
        exact sup_le_sup (le_inf e inf_le_right) le_rfl
  exact (show z ≤ (z ⊓ a ⊔ b) ⊓ z from le_inf g le_rfl).trans (by
    rw [sup_inf_assoc_of_le _ inf_le_left,inf_comm b])

end Ports
end OAI.NumberTheory.RankCircuits.XTR.Lab
