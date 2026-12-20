module
public import OAI.NumberTheory.BSD.C12.Test.Gen
public import OAI.NumberTheory.BSD.C12.Test.Defs
public import OAI.NumberTheory.BSD.C06.Poly.Degree
public import OAI.NumberTheory.BSD.C12.BLex.BoxDefs
public import OAI.NumberTheory.BSD.C12.BLex.Width
public import OAI.NumberTheory.BSD.Cat.Neutral.Linear

/-! The degree form. No normalization by base volume. -/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage
open OAI.NumberTheory.RankCircuits.EC

namespace OAI.NumberTheory.BSD
open EP

structure BLex.Regular {E : Geo} {A : AC} [A.Tensor]
    {s : Scope} (F : BLex (widthChart E s) A) (k : A.KLin Kalg) : Prop where
  linear : F.IsLinear k
  hasGood : F.HasGood

namespace Probes

variable {E : Geo} {A : AC} [A.Tensor] [A.Ntensor]

variable (P : Probes E A.N)

@[implicit_reducible]
def manyB (k : A.KLin Kalg) (T : Finset Test) := BLex.ofNeutral (P.many k.N T)

def dxp (k : A.KLin Kalg) {s} (F : BLex (widthChart E s) A) : Family :=
  fun T => (F.box (s ∪ axes T) (P.manyB k T)).degreeEuler

variable {s : Scope} (F : BLex (widthChart E s) A)

def dread (t : Test) : Poly :=
  (F.box (s ∪ t.scope) (P.oneB t)).degreeEuler

def dH (W : Width) : QPair :=
  readH s (P.dread F) W

open scoped Quaternion

/-- Pairing of unary families on distinct axes. -/
def pair {i j : Axis} (F : BLex (widthChart E {i}) A) (G : BLex (widthChart E {j}) A) : ℍ :=
  (P.dH (F.box ({i} ∪ {j}) G) 0).entry i j

end Probes
end OAI.NumberTheory.BSD
