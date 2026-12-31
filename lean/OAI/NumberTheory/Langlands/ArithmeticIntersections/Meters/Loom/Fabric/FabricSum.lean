module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Loom.FabricOps

/-!
# Loom: mutually exclusive branches
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters


namespace Loom

open Patchwork Measurements Directed
open scoped Ac Classical

variable {D : Ac.{0}} [Tensor D] {good : D → Prop} {N Ω : Type}
variable {p : Ω → Scene D (RayStar N) good} {w : Finset (Book N)}
variable {X Y K J : Type} [Finite X] [Finite Y]

namespace Fabric

def toL : X ⊕ Y → Option X := Sum.elim some (fun _ => none)
def toR : X ⊕ Y → Option Y := Sum.elim (fun _ => none) some

variable (w) in
@[implicit_reducible] def add (x : Fabric p X K) (y : Fabric p Y J) :
    Fabric p (X ⊕ Y) (K ⊕ J) where
  tag := Sum.map x.tag y.tag
  raw u := Mosaic.paste ((p u).canvas w).guard (x.raw u) (y.raw u)
  pad f u := x.pad (fun i => (f i).bind toL) u ⊔ y.pad (fun i => (f i).bind toR) u

lemma Tight.add {x : Fabric p X K} {y : Fabric p Y J} (h : x.Tight w) (l : y.Tight w) :
    (x.add w y).Tight w where
  idle e u := by
    simp only [Fabric.add,State.pull_sup,back_sup]
    rw [h.idle,l.idle,sup_idem]
    all_goals intro i; rw [e]; rfl
  run {L I} _ _ {f g} a k e e' u := by
    simp only [Fabric.add,State.pull_sup,back_sup]
    cases k with
    | inl k =>
      have step i : ∃ z, a i = Sum.inl z ∧ x.tag z = k := by
        have := e' i
        cases eq : a i <;> rw [eq] at this
        · exact ⟨_,rfl,Sum.inl.inj this⟩
        · contradiction
      choose b hb htag using step
      rw [h.run b k _ htag,l.idle,back_infog, show a = Sum.inl ∘ b from funext hb,
        State.pull_comp,Mosaic.paste_inl]
      all_goals intro i; rw [e,hb]; rfl
    | inr k =>
      have step i : ∃ z, a i = Sum.inr z ∧ y.tag z = k := by
        have := e' i
        cases eq : a i <;> rw [eq] at this
        · contradiction
        · exact ⟨_,rfl,Sum.inr.inj this⟩
      choose b hb htag using step
      rw [sup_comm,l.run b k _ htag,h.idle,back_infog, show a = Sum.inr ∘ b from funext hb,
        State.pull_comp,Mosaic.paste_inr]
      all_goals intro i; rw [e,hb]; rfl
  guard _ u := (h.guard _ u).sup (l.guard _ u)

end Fabric
end Loom
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
