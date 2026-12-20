module

public import OAI.NumberTheory.BSD.C11.E.Grid.Transfer
import OAI.NumberTheory.BSD.C11.E.Grid.Paint
import OAI.NumberTheory.BSD.C11.Script.WarpSlot
import OAI.NumberTheory.BSD.C11.E.Grid.IntegralRing
import OAI.NumberTheory.BSD.C08.Slot.TransferOps

/-!
# Installing a spectator

Suppose we have all-word grids in a source category. Our new letter has a
slot with a copy of the image of the source letter. We transport the grid
actions coherently across the functor and into this slot. Finally we color
by the sectors of the new letter.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.C11.PowGrid
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj D GridAux

namespace Port

variable {N M : Stage} [N.Tensor] [M.Tensor]
variable {F : AddFun N M}
variable {G G' : N.Obj} {g X : M.Obj}

def act (l : F.Link G g) (q : Slot g X) : G.End →+* X.End :=
  q.end.comp (klinLinkRing l)

omit [N.Tensor] in
lemma act_linear (l : F.Link G g) (q : Slot g X)
    {k : M.KLin Kalg} {u : N.Scalars Kalg} (h : F.Linear u k.toScalars) (a : Kalg) :
    act l q (u.map G a) = k.map X a :=
  (congrArg q.end (h.rel_scalar l a).eq).trans (lin_slot k q a)

variable [F.Monoidal] [M.TensorVol] [M.Strict]

lemma act_square {g' X' : M.Obj} {l : F.Link G g} {l' : F.Link G' g'}
    {q : Slot g X} {q' : Slot g' X'}
    {p : Slot G G'} {s : Slot g g'} {r : Slot X X'}
    (h : l.relSlot l' p s) (he : r.comp q = q'.comp s) (a : G.End) :
    r.end (act l q a) = act l' q' (p.end a) := by
  change r.end (q.end _) = q'.end (l'.map l' _)
  rw [← Slot.comp_end, he, Slot.comp_end, (h.end (l.rel_map l a)).eq]
  rfl

variable {α P : Type} (l : F.Link G g) (q : Slot g X)
  {t : PowGrid G α P Unit} (ht : t.Coherent)
  {k : M.KLin Kalg} (h : F.Linear t.one.scal k.toScalars)

def load : PowGrid X α P Unit where
  one := t.one.push k.toScalars (act l q) (act_linear l q h)
  word w := (t.word (w.toShape.word G)).push k.toScalars
    (act (AddFun.Link.tensor (fun _ => l)) (w.swatch q))
    (act_linear _ _ (by rw [ht.scal]; exact h))

lemma coherent [N.TensorVol] [N.Strict] :
    (load l q ht h).Coherent where
  scal _ := rfl
  single w i := by
    have h' := ht.single (w.toShape.word G) i
    rw [Word.word_slot] at h'
    dsimp only [load]
    refine h'.push _ _ _ _ _ ?_
    exact act_square (AddFun.Link.relSlot_single (fun _ => l) i)
      (w.swatch_single q i).symm
  embed w v j p hj hp := by
    dsimp only [load]
    refine (ht.embed (w.toShape.word G) (v.toShape.word G) j (Slot.inject (fun _ => G) ⟨j, hj⟩) hj (fun i => by
      rw [Word.word_slot, Word.word_slot, Slot.inject_comp_single]
      rfl)).push _ _ _ _ _ ?_
    exact act_square (AddFun.Link.relSlot_inject (fun _ => l) ⟨j, hj⟩)
        (w.swatch_inject v q ⟨j, hj⟩ p hp)

variable {S : Type} [Fintype S] (b : S → M.Obj)

omit [M.TensorVol] [M.Strict] in
lemma right : (load l (Slot.right (M.pi b) g) ht h).Right b where
  one := ⟨fun _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩⟩
  word _ := ⟨fun _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩⟩

end Port

public theorem transferAPI : TransferAPI where
  get {N M _ _ _ _ _ _ _ _ α P S _ _ _ F _ G g} l {t} ht k hlin {b s} hs hm hh := by
    let := Fintype.ofFinite S
    have r := Port.right l ht hlin b
    have c := r.palette.coherent (Port.coherent ..)
    refine ⟨_, c, c.integral s (fun w => ?_), rfl, ⟨r.proj, r.independent, r.shift⟩⟩
    refine r.palette.lands_word w (s.col w).integralRing
      ⟨fun a => hh w _ (w.swatch_single _) _, fun z => hh w _ (w.swatch_single _) _⟩ ?_
    intro i x
    rw [r.mask]
    intro y
    exact hs.integral_slot w y i (hm _ _)

end OAI.NumberTheory.BSD.C11.PowGrid
