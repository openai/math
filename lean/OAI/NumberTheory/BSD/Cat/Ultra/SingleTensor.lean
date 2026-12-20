module

public import OAI.NumberTheory.BSD.Cat.Ultra.Single
import OAI.NumberTheory.BSD.Cat.NaryLink
import OAI.NumberTheory.BSD.Cat.Ultra.Wiring

/-!
# Single transport respects n-ary tensor links

Via compatibility with the same canonical isos on both sides.
-/

public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.AddFun.Link

variable {C D : Stage} [C.Tensor] [D.Tensor] {F : AddFun C D} [F.Monoidal]

theorem transport_pack {n : ℕ} {X : Fin n → C.Obj} {x : Fin n → D.Obj}
    (l : ∀ i, F.Link (X i) (x i)) :
    (pack l).transport = Transport.Link.pack (fun i => (l i).transport) := by
  induction n with
  | zero =>
      symm
      exact Transport.Link.eq_of_mono
        (Transport.Link.rel_packZero fun i => (l i).transport).hom
        (rel_packZero l).hom
        (Obj.packZero x).injective
  | succ n ih =>
      symm
      refine Transport.Link.eq_of_mono
        (Transport.Link.rel_packSucc fun i => (l i).transport).hom
        ?_ (Obj.packSucc x).injective
      rw [← ih (fun i => l i.succ)]
      exact (rel_packSucc l).hom

theorem transport_tensor {ι : Type*} [Finite ι] {X : ι → C.Obj} {x : ι → D.Obj}
    (l : ∀ i, F.Link (X i) (x i)) :
    (tensor l).transport = Transport.Link.tensor (fun i => (l i).transport) :=
  transport_pack (fun i => l (BSD.Cat.enumFin ι i))

end OAI.NumberTheory.ShaFiniteness.Stage.AddFun.Link
