module

public import OAI.NumberTheory.BSD.C03.Strong.Map
public import OAI.NumberTheory.BSD.C03.Tensor
public import OAI.NumberTheory.BSD.Cat.TensorBasic

/-!
Tensor structure on arithmetic maps.
-/

@[expose] public section
noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.AC

namespace Map

variable {A A' : AC} [A.Tensor] [A'.Tensor]

class Monoidal (F : Map A A') where
  [monoidalG : F.G.Monoidal]
  [monoidalC : F.C.Monoidal]
  monoidalSq : F.sq.toNatIso.IsMonoidal

attribute [implicit_reducible] Monoidal.monoidalG Monoidal.monoidalC
attribute [instance] Monoidal.monoidalG Monoidal.monoidalC

theorem monoidal_sq (F : Map A A') [F.Monoidal] : F.sq.toNatIso.IsMonoidal :=
  Monoidal.monoidalSq

namespace Fiber

variable {G : AddFun A.G A'.G} [G.Monoidal]

/-- Tensor structure over a prescribed one on the generic functor. -/
structure MonoidalOver (s : Fiber A A' G) where
  [monoidalC : s.C.Monoidal]
  monoidalSq : s.sq.toNatIso.IsMonoidal

@[implicit_reducible]
def MonoidalOver.toMonoidal {s : Fiber A A' G} (m : MonoidalOver s) :
    s.toMap.Monoidal where
  monoidalG := inferInstanceAs G.Monoidal
  monoidalC := m.monoidalC
  monoidalSq := m.monoidalSq

end Fiber

end Map
end OAI.NumberTheory.BSD.AC
