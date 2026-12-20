module

public import OAI.NumberTheory.BSD.C11.E.Grid.Spectator
import OAI.NumberTheory.BSD.C11.E.Grid.Paint
import OAI.NumberTheory.BSD.C11.E.Grid.IntegralRing
import OAI.NumberTheory.BSD.C08.Slot.TransferOps

/-!
# Constructing the spectator

Finite grids of tiny columns, then limit, extending to all words.
For products we take commuting slot actions. Finite site tuples give
a mosaic of orthogonal idempotents, so even full functions act; not
just those in the algebraic tensor product of the separate function rings.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.C11
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj D

namespace GridAux
open Transport.Link (relSlot_inject relSlot_iso)

variable {I : Type} {C N : Stage} [C.Tensor] [N.Tensor]
  {P : Transport (fun _ : I => C) N} [P.Monoidal]
  {X : I → C.Obj} {x : N.Obj}

def wordLink (l : P.Link X x) (w : Word x Unit) :
    P.Link (fun i => tensor (fun _ : w.idx => X i)) w.obj :=
  (Transport.Link.tensor (fun _ => l)).relink w.repr.symm

variable [C.TensorVol] [N.TensorVol] [C.Strict] [N.Strict]

lemma word_inject (l : P.Link X x) (w v : Word x Unit)
    (j : w.idx ↪ v.idx) (p : Slot w.obj v.obj)
    (hp : ∀ i, p.comp (w.slot i) = v.slot (j i)) :
    (wordLink l w).relSlot (wordLink l v) (fun i => Slot.inject (fun _ => X i) j) p := by
  have he : p = (Slot.iso v.repr.symm).comp
      ((Slot.inject (fun _ => x) j).comp (Slot.iso w.repr.symm.symm)) := by
    apply w.ext_slot
    intro i
    rw [hp]
    simp [Word.slot]
  rw [he]
  have r (w : Word x Unit) := (Transport.Link.tensor (fun _ => l)).rel_relink w.repr.symm
  refine ((relSlot_iso (r v)).comp ((relSlot_inject (fun _ => l) j).comp
    (relSlot_iso (r w).symm))).congr (fun i => ?_)
  simp

variable [P.Exact] {k : C.KLin Kalg} {k' : N.Scalars Kalg}
variable (c : Canal P k.toScalars k') {A : Type} [Fintype A] [DecidableEq A]
variable {B : I → C.Obj}
variable (l : P.Link (fun i => Pool.box A (c.n i) (B i)) x)

def window (w : Word x Unit) :
    Display w.obj (w.idx × A) (w.idx → Unit) :=
  c.lim (wordLink l w) fun _ =>
    Pool.tent _ (.slots _ (Slot.joint_single _))

lemma embed (w v : Word x Unit) (j : w.idx ↪ v.idx) (p : Slot w.obj v.obj)
    (hp : ∀ i, p.comp (w.slot i) = v.slot (j i)) :
    (window c l w).Amplifies (window c l v) p.end (Prod.map j id) (fun s => s ∘ j) := by
  refine Canal.amplifies _ _ _ _ _ _ _ (fun _ _ => (word_inject l w v j p hp).end) (fun i => ?_)
  refine Pool.amplifies _ _ _ _ j j.injective (lin_slot k _) (fun i a => ?_)
  simp only [Relay.slots]
  rw [← Slot.comp_end, Slot.inject_comp_single]

def grid : PowGrid x Unit A Unit where
  one := (window c l (.one ..)).reshape (Equiv.punitProd _) (fun s => s ())
  word := window c l

lemma coherent : (grid c l).Coherent where
  scal _ := rfl
  embed w v j p hj hp := embed c l w v ⟨j, hj⟩ p hp
  single w i :=
    (embed c l (.one ..) w ⟨fun _ => i, fun _ _ _ => rfl⟩ (w.slot i) (fun _ => by
      rw [Word.one_slot, Slot.comp_id]; rfl)).reshapeLeft (Equiv.punitProd _) (fun s => s ())

end GridAux

namespace PowGrid
open GridAux

public theorem spectatorAPI : SpectatorAPI where
  has P _ _ _ hu hfree k k' hlin hv α A _ := by
    classical
    let := hu.strict
    let := Fintype.ofFinite A
    obtain ⟨c⟩ := Canal.inhabited hu hfree hlin
    obtain ⟨_, x, ⟨l⟩, hx⟩ := c.pool A hv
    exact ⟨x, _, hx, (coherent c l).rebase α, rfl⟩

end PowGrid
end OAI.NumberTheory.BSD.C11
