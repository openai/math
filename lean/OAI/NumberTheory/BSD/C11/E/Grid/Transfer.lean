module

public import OAI.NumberTheory.BSD.C11.E.Grid.Integral
public import OAI.NumberTheory.BSD.C11.Script.Warps
public import OAI.NumberTheory.BSD.Cat.Mat.Mask

public section

namespace OAI.NumberTheory.BSD.C11.PowGrid

open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj

structure Layered {M : Stage} [M.Tensor] {α P S : Type} [Finite S]
    {b : S → M.Obj} {g : M.Obj}
    (t : PowGrid (M.pi b ⊗ₒ g) α P S) : Prop where
  proj (I : Set S) : t.one.proj I = maskHom b I ⊗ₕ g.id
  rho (a) : ∃ f, t.one.ρ (a ∘ Prod.snd) = (M.pi b).id ⊗ₕ f
  shift (z) : ∃ f, t.one.shift z = (M.pi b).id ⊗ₕ f

class TransferAPI : Prop where
  get {N M : Stage}
      [N.Tensor] [N.TensorFlat] [N.TensorVol] [N.Strict]
      [M.Tensor] [M.TensorFlat] [M.TensorVol] [M.Full]
      {α P S : Type} [Fintype α] [DecidableEq α] [Finite S]
      {F : AddFun N M} [F.Monoidal] {G : N.Obj} {g : M.Obj}
      (l : F.Link G g)
      {t : PowGrid G α P Unit} (ht : t.Coherent)
      (k : M.KLin Kalg) (hlin : F.Linear t.one.scal k.toScalars)
      {b : S → M.Obj} {s : Script (M.pi b ⊗ₒ g) α} (hs : s.Warps)
      (hm : ∀ I, s.base.Integral (maskHom b I ⊗ₕ g.id))
      (hh : ∀ (w : Word (M.pi b ⊗ₒ g) α)
        (p : Slot (tensor (fun _ : w.idx => g)) w.obj)
        (_ : ∀ i, p.comp (Slot.single _ i) = (w.slot i).comp (Slot.right (M.pi b) g))
        (e : (tensor (fun _ : w.idx => G)).End),
        let li := AddFun.Link.tensor (fun _ : w.idx => l)
        (s.col w).Integral (p.end (li.map li e))) :
      ∃ u : PowGrid (M.pi b ⊗ₒ g) α P S,
        u.Coherent ∧ u.Integral s ∧ u.one.scal = k.toScalars ∧ u.Layered

end OAI.NumberTheory.BSD.C11.PowGrid
