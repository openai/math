module
public import OAI.NumberTheory.BSD.Cat.TensorBasic
public import OAI.NumberTheory.BSD.Cat.Ultra.Square.Monoidal
import OAI.NumberTheory.BSD.Cat.Ultra.Square.Prism

/-!
# Identifying intermediate functors

Tiny wrapper for existence of a monoidal natural isomorphism.
Used when rebracketing across several arithmetic extensions.
-/

@[expose] public section

namespace OAI.NumberTheory.BSD.C08.Split
open ShaFiniteness Stage

variable {A B C D : Stage} [A.Tensor] [B.Tensor] [C.Tensor] [D.Tensor]

def Via (F G : AddFun A B) [F.Monoidal] [G.Monoidal] : Prop :=
  ∃ e : F.NatIso G, e.IsMonoidal

namespace Via

variable {F G H : AddFun A B} [F.Monoidal] [G.Monoidal] [H.Monoidal]

theorem refl (F : AddFun A B) [F.Monoidal] : Via F F :=
  ⟨.refl F, AddFun.TCompatible.refl F⟩

theorem symm (h : Via F G) : Via G F :=
  let ⟨e, he⟩ := h
  ⟨e.symm, he.symm⟩

theorem trans (h : Via F G) (k : Via G H) : Via F H :=
  let ⟨e, he⟩ := h
  let ⟨d, hd⟩ := k
  ⟨e.trans d, he.trans hd⟩

theorem pre (h : Via F G) (P : AddFun C A) [P.Monoidal] : Via (F.comp P) (G.comp P) :=
  let ⟨e, he⟩ := h
  ⟨e.whiskerRight P, he.pre P (fun _ _ t => e.sq t)⟩

theorem post (h : Via F G) (Q : AddFun B C) [Q.Monoidal] : Via (Q.comp F) (Q.comp G) :=
  let ⟨e, he⟩ := h
  ⟨e.whiskerLeft Q, he.post Q⟩

theorem assoc (R : AddFun C D) (Q : AddFun B C) (P : AddFun A B)
    [P.Monoidal] [Q.Monoidal] [R.Monoidal] :
    Via ((R.comp Q).comp P) (R.comp (Q.comp P)) := by
  rw [AddFun.compMonoidal_assoc]
  exact refl (R.comp (Q.comp P))

private theorem of_square {k : AddFun A C} {L : AddFun B D} {J : AddFun C D}
    [k.Monoidal] [L.Monoidal] [J.Monoidal]
    {s : AddFun.Square k L F J} (h : s.IsMonoidal) :
    Via (L.comp F) (J.comp k) :=
  ⟨s.toNatIso, h⟩

variable {I : Type}
variable {k : AddFun A C} [k.Monoidal]
variable {L : AddFun B D} [L.Monoidal]
variable {J : AddFun C D} [J.Monoidal]
variable {P : Transport (fun _ : I => A) B} [P.Monoidal]
variable {Q : Transport (fun _ : I => C) D} [Q.Monoidal]

theorem diag {a : P.Accompanies F (fun _ => AddFun.id A)} (ha : a.IsMonoidal)
    {b : Q.Accompanies J (fun _ => AddFun.id C)} (hb : b.IsMonoidal)
    {σ : Transport.Square id (fun _ => k) L P Q} (hσ : σ.IsMonoidal) :
    Via (L.comp F) (J.comp k) :=
  let s (_ : I) := AddFun.Square.refl k
  of_square (hσ.outer s ha hb (fun _ => AddFun.Square.isMonoidal_refl k))

end Via

end OAI.NumberTheory.BSD.C08.Split
