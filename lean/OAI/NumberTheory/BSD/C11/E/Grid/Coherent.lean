module

public import OAI.NumberTheory.BSD.C11.E.Grid.Integral
public import OAI.NumberTheory.BSD.C11.E.Grid.WordSlotAPI
public import OAI.NumberTheory.BSD.C08.Slot.Core
import OAI.NumberTheory.BSD.C08.Slot.Action

/-!
# Coherence lemmas for grids
-/

public section
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage
namespace OAI.NumberTheory.BSD.C11.PowGrid.Coherent
open D

variable {C : Stage} [C.Tensor] [Slot.Core C] [C.TensorVol] [C.Strict]
variable {V : C.Obj} {α P S : Type} {g : PowGrid V α P S}

theorem one [Fintype α] [DecidableEq α] (h : g.Coherent) :
    g.one.Amplifies (g.word (.one ..)) id (Prod.mk ()) (fun s => s ()) := by
  have he := h.single (.one ..) ()
  rw [Word.one_slot, show ⇑(Slot.id V).end = id from funext Slot.id_end] at he
  exact he

theorem add_left (h : g.Coherent) (w v : Word V α) :
    (g.word w).Amplifies (g.word (w.add v)) (fun f => f ⊗ₕ v.obj.id)
      (Prod.map Sum.inl id) (fun s => s ∘ Sum.inl) := by
  rw [show (fun f : w.obj.End => f ⊗ₕ v.obj.id) = (Slot.left w.obj v.obj).end from
    funext fun f => (Slot.left_end f v.obj).symm]
  exact h.embed w (w.add v) Sum.inl _ Sum.inl_injective
    (fun i => (w.add_slot_inl v i).symm)

theorem add_right (h : g.Coherent) (w v : Word V α) :
    (g.word v).Amplifies (g.word (w.add v)) (fun f => w.obj.id ⊗ₕ f)
      (Prod.map Sum.inr id) (fun s => s ∘ Sum.inr) := by
  rw [show (fun f : v.obj.End => w.obj.id ⊗ₕ f) = (Slot.right w.obj v.obj).end from
    funext fun f => (Slot.right_end w.obj f).symm]
  exact h.embed v (w.add v) Sum.inr _ Sum.inr_injective
    (fun i => (w.add_slot_inr v i).symm)

omit [C.TensorVol] [C.Strict] in
theorem group (h : g.Coherent) (w : Word V α) :
    (g.group w).Coherent where
  scal v := (h.scal (w.bind v)).trans (h.scal w).symm
  single v i := by
    have e := h.embed w (w.bind v) (Prod.mk i) (v.slot i) (Prod.mk_right_injective i)
      (fun j => (w.bind_slot v (i,j)).symm)
    exact e.reshapeRight (Equiv.prodAssoc ..) Function.curry (fun s => s i) (fun _ => rfl)
  embed u v j p hj hp := by
    have hslot (k : u.idx × w.idx) :
        p.comp ((w.bind u).slot k) = (w.bind v).slot (Prod.map j id k) := by
      rw [Word.bind_slot, Word.bind_slot, ← Slot.comp_assoc, hp]; rfl
    have e := h.embed (w.bind u) (w.bind v) (Prod.map j id) p
      (hj.prodMap Function.injective_id) hslot
    exact (e.reshapeLeft (Equiv.prodAssoc ..) Function.curry).reshapeRight
      (Equiv.prodAssoc ..) Function.curry (fun s => s ∘ j) (fun _ => rfl)

end OAI.NumberTheory.BSD.C11.PowGrid.Coherent
