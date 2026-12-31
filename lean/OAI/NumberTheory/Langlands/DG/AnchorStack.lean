module

public import OAI.NumberTheory.Langlands.DG.Anchor.AnchorBinary
import OAI.NumberTheory.Langlands.DG.CurryAssoc

/-! Layering anchors and readings. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.DG

open Shape

variable {A B C C' : DGCat.{0}} {I J K J' K' P Q R : Shape}

@[instance_reducible]
def Shape.IsoK.pull (e : IsoK I J) (A : DGCat.{0}) :
    StrictIso (J ⤇ A) (I ⤇ A) where
  hom := e.hom.pull A
  inv := e.inv.pull A
  left := by rw [← Hom.comp_pull, e.inv_hom, Hom.id_pull]
  right := by rw [← Hom.comp_pull, e.hom_inv, Hom.id_pull]

namespace Anchor

variable (a : Anchor B I A) (b : Anchor C J B) (c : Anchor C K A)

/-- Two steps of expansion agree with a single step. -/
def Stack (σ : Spl J I K) : Prop :=
  c.hom = (σ.pull A).comp ((a.expand J).hom.comp b.hom)

/-- Solve for the top step. -/
def top (e : IsoK K (J ⋄ₖ I)) : Anchor C J B :=
  c.trans ((a.expand J).trans (e.pull A)).symm

theorem stack_top (e : IsoK K (J ⋄ₖ I)) :
    Stack a (top a c e) c e.hom := by
  let u := (a.expand J).trans (e.pull A)
  rw [Stack, ← Strict.comp_assoc]
  change c.hom = u.hom.comp (u.inv.comp c.hom)
  rw [← Strict.comp_assoc, u.right, Strict.id_comp]

theorem stack_one_top :
    Stack a (one B) a (Shape.one.inc I) := by
  unfold Stack
  rw [← Strict.comp_assoc]
  change a.hom = (((I.inr Shape.one.v).pull A).comp _).comp _
  rw [inr_expand, Strict.comp_assoc]
  exact (congrArg a.hom.comp (one B).left).symm

theorem stack_one_base :
    Stack (one A) c c (K.inl Shape.one.v) := by
  unfold Stack
  rw [← Strict.comp_assoc, one_expand, Strict.id_comp]

namespace Stack

variable {a b c} {σ : Spl J I K} (w : Stack a b c σ)

include w

theorem eq : c.hom = (σ.pull A).comp ((a.expand J).hom.comp b.hom) := w

theorem res_comp {b' : Anchor C' J' B} {c' : Anchor C' K' A} {τ : Spl J' I K'}
    (w' : Stack a b' c' τ) {j : J.Hom J'} {k : K.Hom K'}
    (h : Splines σ τ j (𝟙ₖ I) k) :
    c.res c' k = b.res b' j := by
  apply c.comp_cancel
  rw [res_comm, w.eq, w'.eq, ← Strict.comp_assoc, ← Hom.comp_pull, h.eq, Hom.comp_pull]
  rw [Strict.comp_assoc, ← Strict.comp_assoc b'.hom, ← expand_pull]
  rw [Strict.comp_assoc b'.hom, ← res_comm b b']
  rw [Strict.comp_assoc, Strict.comp_assoc]

open Strict (comp_assoc comp_post)

-- Explicit assoc rewrites rather than defeq to keep kernel checking light.
theorem expand_eq (P : Shape) :
    (c.expand P).hom =
      ((𝟙ₖ P ⊗ₖ σ ≫ₖ unassoc ..).pull A).comp
        ((a.expand (P ⋄ₖ J)).hom.comp (b.expand P).hom) := by
  rw [expand_hom, expand_hom, expand_hom]
  rw [w.eq, expand_hom, comp_post, comp_post, comp_post,
    ← comp_assoc, uncurry_pull_right]
  rw [Hom.comp_pull, comp_assoc, comp_assoc, comp_assoc, comp_assoc]
  rw [← comp_assoc _ ((uncurry ..).post _), uncurry_uncurry]
  rw [comp_assoc, comp_assoc]
  rw [← comp_assoc _ ((a.hom.post _).post _), uncurry_post, comp_assoc]

variable {s : (P ⋄ₖ J).Hom Q} {t : (Q ⋄ₖ I).Hom R}

theorem reads {Z : Diag P C} {Y : Diag Q B} {X : Diag R A}
    (g : b.Reads s Z Y) (f : a.Reads t Y X) :
    c.Reads (stackK σ s t) Z X := by
  rw [Reads, out, w.expand_eq, Strict.comp_obj, Strict.comp_obj]
  rw [← Hom.act, ← out, ← out]
  rw [g.eq, out_act, f.eq, ← Hom.comp_act, ← Hom.comp_act]
  rfl

theorem threads {z : Cord (P ⤇ C)} {y : Cord (Q ⤇ B)} {x : Cord (R ⤇ A)}
    (g : b.Threads s z y) (f : a.Threads t y x) :
    c.Threads (stackK σ s t) z x := by
  rw [Threads, thread, w.expand_eq, Strict.comp_wire, Strict.comp_wire]
  rw [← Hom.walk, ← thread, ← thread]
  rw [g.eq, thread_walk, f.eq, ← Hom.comp_walk, ← Hom.comp_walk]
  rfl

theorem eval_eq : c.eval = stackK σ b.eval a.eval := by
  unfold eval
  change (c.out C.eta).barMap = stackK σ b.eval a.eval
  rw [(w.reads b.reads_eta a.reads_eta).eq, Hom.act_barMap, DGCat.eta_barMap_id]
  rfl

end Stack
end Anchor
end OAI.NumberTheory.Langlands.DG
