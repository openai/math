module
public import OAI.NumberTheory.BSD.RADCOM.Hub.Trim.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Integral
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.FreeReplacement

/-!
# Aliasing principle

A strong map admits aliasing with triangle lift property over the generic
functor, comparison seen on bundles as well.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Alias

open Sheet

class Base : Prop where
  aliasing {V W : Coh} [V.Core] [W.Core] [V.Dense] [V.Trimmed]
      (H : Strong V W) :
    ∃ (D : Coh) (_ : D.Core) (_ : D.Dense) (_ : D.Trimmed)
      (r : Strong D V) (_ : r.Trim)
      (H' : Strong D W) (_ : H'.g.IsoFib)
      (α : (H.g.comp r.g).Trans H'.g),
      Map.IsAliasing α ∧
      ∀ A, D.Bundle A →
        W.Isom (H.c.ob (r.c.ob A)) (H'.c.ob A) (α.app (D.η.ob A))

end OAI.NumberTheory.BSD.RADCOM.Coh.Alias
