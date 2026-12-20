module
public import OAI.NumberTheory.BSD.C11.E.Grid.Reservoir
public import OAI.NumberTheory.BSD.C11.E.Grid.Coherent
public import OAI.NumberTheory.BSD.C08.Slot.Action
public import OAI.NumberTheory.BSD.C08.Slot.Nary
public import OAI.NumberTheory.BSD.Cat.Mat.KLin
import OAI.NumberTheory.BSD.C08.Slot.Canonical

/-!
# Coloring grids

Slot relays; mosaics (finite colors) on powers. Operation of coloring
a spectator grid by commuting projectors.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C11
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj D

variable {C : Stage} [C.Tensor]
variable {X Y Z : C.Obj} {α P S : Type}

namespace GridAux

lemma lin_slot (k : C.KLin Kalg) (p : Slot X Y) (c : Kalg) :
    p.end (k.map X c) = k.map Y c :=
  (k.tensRight_linear p.aux).rel_scalar (Slot.facLink p.fac) c

variable [C.TensorVol] [C.Strict]

lemma apart_comm {p : Slot X Z} {q : Slot Y Z} (h : p.Apart q) (a b) :
    Commute (p.end a) (q.end b) := by
  obtain ⟨r, rfl, rfl⟩ := h
  rw [Slot.comp_end, Slot.comp_end, Slot.left_end, Slot.right_end]
  apply Commute.map
  exact (Hom.tens_comp ..).symm.trans (Hom.tens_comp X.id a b Y.id)

def Relay.slots {I : Type} (s : I → Slot X Y) (hs : Slot.Joint s) :
    Relay I X.End Y.End where
  act i := (s i).end
  comm h := apart_comm (hs.apart h)
end GridAux

open GridAux

variable [Slot.Core C]

/-- Insert a power into a word. -/
def Word.swatch (w : Word Y α) (p : Slot X Y) :
    Slot (tensor (fun _ : w.idx => X)) w.obj :=
  (Slot.iso w.repr.symm).comp (Slot.tensor (fun _ => p))

lemma Word.swatch_single (w : Word Y α) (p : Slot X Y) (i : w.idx) :
    (w.swatch p).comp (Slot.single _ i) = (w.slot i).comp p := by
  simp [swatch, slot]

lemma Word.swatch_inject (u v : Word Y α) (p : Slot X Y)
    (j : u.idx ↪ v.idx) (q : Slot u.obj v.obj)
    (hq : ∀ i, q.comp (u.slot i) = v.slot (j i)) :
    q.comp (u.swatch p) = (v.swatch p).comp (Slot.inject (fun _ => X) j) :=
  Slot.ext_single fun i => by
    rw [Slot.comp_assoc, swatch_single, ← Slot.comp_assoc, hq, Slot.comp_assoc (v.swatch p),
      Slot.inject_comp_single, swatch_single]

lemma Word.swatch_apart (w : Word (X ⊗ₒ Y) α) :
    (w.swatch (Slot.left X Y)).Apart (w.swatch (Slot.right X Y)) := by
  unfold swatch
  apply Slot.Apart.post
  rw [← Slot.iso_tensorTens_symm_comp_left, ← Slot.iso_tensorTens_symm_comp_right]
  exact (Slot.apart_left_right ..).post _

variable [C.TensorVol] [C.Strict]

def Word.relay (w : Word X α) : Relay w.idx X.End w.obj.End :=
  .slots _ w.joint_slot

namespace PowGrid

omit [C.Strict] in
theorem Coherent.integral [C.Full] [Fintype α] [DecidableEq α]
    {g : PowGrid X α P S} (h : g.Coherent) (T : Script X α)
    (hw : ∀ w, (g.word w).Integral (T.col w)) : g.Integral T where
  word := hw
  one := {
    rho a := by
      have he := h.one.rho a
      rw [id_eq] at he
      rw [he]
      exact (hw _).rho _
    shift b := by
      have he := h.one.shift (b ∘ Prod.snd) (fun i hi => (hi ⟨i.2, rfl⟩).elim)
      change g.one.shift b = _ at he
      rw [he]
      exact (hw _).shift _
  }

variable [Fintype S]

/-- A palette of colors commuting with a spectator grid. -/
structure Palette (g : PowGrid X α P Unit) (S : Type) [Fintype S] where
  m : Mosaic S X.End
  one (s) : g.one.Lands (Commute (m.proj s))
  slot (w : Word X α) (i : w.idx) (s) :
    (g.word w).Lands (Commute ((w.slot i).end (m.proj s)))

namespace Palette
variable {g : PowGrid X α P Unit} (c : g.Palette S)

lemma word (w : Word X α) (t : w.idx → S) :
    (g.word w).Lands (Commute ((c.m.power w.relay).proj t)) where
  rho a := (w.relay.commute_stack _ _ (fun i => ((c.slot w i (t i)).rho a).symm)).symm
  shift a := (w.relay.commute_stack _ _ (fun i => ((c.slot w i (t i)).shift a).symm)).symm

def paint : PowGrid X α P S where
  one := g.one.color c.m c.one
  word w := (g.word w).color _ (c.word w)

lemma coherent (h : g.Coherent) : c.paint.Coherent where
  scal := h.scal
  single w i :=
    Display.amplifies_color _ _ c.one _ _ (c.word w) _ _ _ _ (h.single w i)
      (fun t => c.m.refine_single w.relay t i)
  embed u v j p hj hp :=
    Display.amplifies_color _ _ (c.word u) _ _ (c.word v) _ _ _ _ (h.embed u v j p hj hp)
      (c.m.refine_power u.relay v.relay p.end j
        (fun i a => (Slot.comp_end ..).symm.trans (congrArg (fun q => q.end a) (hp i))))

lemma lands_one (R : Subring X.End) (hg : g.one.Lands (· ∈ R))
    (hm : ∀ s, c.m.proj s ∈ R) :
    c.paint.one.Lands (· ∈ R) :=
  Display.color_lands _ _ c.one R hg hm

lemma lands_word (w : Word X α) (R : Subring w.obj.End) (hg : (g.word w).Lands (· ∈ R))
    (hm : ∀ i s, (w.slot i).end (c.m.proj s) ∈ R) :
    (c.paint.word w).Lands (· ∈ R) :=
  Display.color_lands _ _ (c.word w) R hg (fun t =>
    w.relay.stack_induction _ (· ∈ R) R.one_mem (fun _ _ => R.mul_mem) (fun i => hm i (t i)))

lemma rho (a : (P → Tors) → Kalg) :
    c.paint.one.ρ (fun x => a x.2) = g.one.ρ (fun x => a x.2) :=
  g.one.color_independent c.m c.one a

end Palette

variable (B : S → C.Obj)
variable (g : PowGrid ((C.pi B) ⊗ₒ Y) α P Unit)

/-- Supported on the spectator slots. -/
structure Right : Prop where
  one : g.one.Lands (· ∈ Set.range (Slot.right (C.pi B) Y).end)
  word (w : Word ((C.pi B) ⊗ₒ Y) α) :
    (g.word w).Lands (· ∈ Set.range (w.swatch (Slot.right (C.pi B) Y)).end)

variable {B g}

namespace Right

def palette (h : g.Right B) : g.Palette S where
  m := (Mosaic.pi B).map (Slot.left _ _).end
  one s := h.one.mono (by
    rintro _ ⟨_, rfl⟩; exact apart_comm (Slot.apart_left_right ..) ..)
  slot w i s := (h.word w).mono (by
    rintro _ ⟨a, rfl⟩
    change Commute ((w.slot i).end ((Slot.left _ _).end _)) _
    rw [← Slot.comp_end, ← Word.swatch_single, Slot.comp_end]
    exact apart_comm w.swatch_apart ..)

lemma proj (h : g.Right B) (U : Set S) :
    h.palette.paint.one.proj U = maskHom B U ⊗ₕ Y.id := by
  classical
  rw [← Slot.left_end]
  refine (Display.color_proj g.one _ h.palette.one U).trans ?_
  change ∑ s ∈ _, (Slot.left _ Y).end (maskHom B {s}) = _
  rw [← map_sum, sum_maskHom]
  simp

lemma mask (h : g.Right B) (s : S) :
    h.palette.m.proj s = maskHom B {s} ⊗ₕ Y.id :=
  Slot.left_end (maskHom B {s}) _

lemma independent (h : g.Right B) (a : (P → Tors) → Kalg) :
    ∃ f, h.palette.paint.one.ρ (fun x => a x.2) = (C.pi B).id ⊗ₕ f := by
  obtain ⟨f, hf⟩ := h.one.rho (fun x => a x.2)
  refine ⟨f, ?_⟩
  rw [h.palette.rho a, ← hf, Slot.right_end]

lemma shift (h : g.Right B) (b : P → Tors) :
    ∃ f, h.palette.paint.one.shift b = (C.pi B).id ⊗ₕ f := by
  obtain ⟨f, hf⟩ := h.one.shift b
  exact ⟨f, hf.symm.trans (Slot.right_end ..)⟩

end Right
end PowGrid
end OAI.NumberTheory.BSD.C11
