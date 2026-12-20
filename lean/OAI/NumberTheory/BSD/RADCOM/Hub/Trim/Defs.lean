module
public import OAI.NumberTheory.BSD.RADCOM.C03.Strong.Defs

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet

variable {Z W V : Coh}

namespace Strong

/-- `G ∘ F = H`. -/
structure CompEq [Z.Strict] [W.Strict] [V.Strict]
    (G : Strong W V) (F : Strong Z W) (H : Strong Z V) : Prop where
  g_ob (x) : G.g.ob (F.g.ob x) = H.g.ob x
  g_arr (x) : G.g.arr (F.g.arr x) = H.g.arr x
  g_cut (x) : G.g.cut (F.g.cut x) = H.g.cut x
  c_ob (x) : G.c.ob (F.c.ob x) = H.c.ob x
  c_arr (x) : G.c.arr (F.c.arr x) = H.c.arr x
  c_cut (x) : G.c.cut (F.c.cut x) = H.c.cut x

/-- Strong map exhibiting the source as a trimming. -/
class Trim [W.Core] [W.Dense] [W.Trimmed] [V.Core] (F : Strong W V) : Prop where
  equiv : F.c.IsEquiv
  surj : Function.Surjective F.c.ob
  liftCut {A X} : W.Bundle A → V.Visible (F.c.ob A) X →
    ∃ Y, Y ≤ (W.η.ob A).full ∧ F.g.cut Y = X
  liftIso {A f} : f.src = F.g.ob A → f.Iso →
    ∃ g, g.src = A ∧ g.Iso ∧ F.g.arr g = f

attribute [instance] Trim.equiv

end Strong

/-- Existence of trims and strict factorization property.
Proof separate. -/
class TrimTheory : Prop where
  exists_trim (V : Coh) [V.Core] :
    ∃ (W : Coh) (_ : W.Core) (_ : W.Dense) (_ : W.Trimmed) (F : Strong W V), F.Trim
  factor {Z W V : Coh} [Z.Core] [Z.Dense] [Z.Trimmed]
      [W.Core] [W.Dense] [W.Trimmed] [V.Core]
      (F : Strong W V) [F.Trim] (H : Strong Z V) :
    ∃ G : Strong Z W, F.CompEq G H

end OAI.NumberTheory.BSD.RADCOM.Coh
