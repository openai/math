module
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Word
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Tensor
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Unzip

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11
open Sheet

variable {N C : Sheet} [N.Tensor] [C.Tensor] {Φ : N.Map C} [Φ.Sym]

/-- Action of a spectator word endomorphism on words over `X * l.tgt`. -/
def spectatorArr (X : C.Ob) (l : Φ.Link) (I : Type) [Fintype I] (a : N.Arr) : C.Arr :=
  let u := Ob.unzipTen Finset.univ (fun _ : I => X) (fun _ => l.tgt)
  let m := Finset.univ.ten (fun _ : I => l)
  u.inv ⊚ (X.word I).id * m.arr m a ⊚ u

/-- Intended for `W = X * l.tgt`. -/
def Words.Spectates {W : C.Ob} {U : Type} (d : Words W U) (X : C.Ob) (l : Φ.Link) : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (x : I → U) {a : N.Arr},
    (a :ₒ l.src.word I ⟶ l.src.word I) →
    (d.chart x).Integral (W.word I).oneCol (W.word I).oneCol (spectatorArr X l I a)

end OAI.NumberTheory.BSD.RADCOM.C11
