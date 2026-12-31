module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IsogenyMap
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimBridge

/-! Passing isogenies under a realization -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Passage

open scoped Ac

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}

def IsogenyEcho (p : Passage U R S) (u : ∀ i, (R i).Isogeny) (v : S.Isogeny) : Prop :=
  ∃ (a : Bridge p (fun i => (u i).src) v.src)
    (b : Bridge p (fun i => (u i).tgt) v.tgt), a.mor b (fun i => (u i).f) = v.f

variable {H : Arith}

/-- Echo under common realization. -/
def Retells (p : Passage U (fun _ => S) S) (m : Map H S)
    (u : I → H.Isogeny) (v : H.Isogeny) : Prop :=
  p.IsogenyEcho (fun i => m.isogeny (u i)) (m.isogeny v)
