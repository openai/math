module
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Pack
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Tensor

/-! Packs on external coefficients. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet Diag

variable {ι : Type*} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
    {W V D : Coh} [W.Strict] [V.Strict] {F : W.Strong V} {L : Joint U V D}
    {N : Sheet} [N.Tensor] {Φ : N.Map D.G} [Φ.PP] [Φ.Sym]

structure ExtLaw (ext : Φ.Link → Pack F L) : Prop where
  nl (y) : (ext y).NL
  base (y) : (ext y).base = y.tgt
  graph (y z : Φ.Link) {f : N.Arr} :
    (f :ₒ y.src ⟶ z.src) → (ext y).Graph (ext z) (y.arr z f)
  zero : (ext 0).Same 0
  one : (ext 1).Same 1
  plus (y z) : (ext (y ⊞ z)).Same (ext y + ext z)
  mul (y z) : (ext (y * z)).Same (ext y * ext z)

end OAI.NumberTheory.BSD.RADCOM.C10
