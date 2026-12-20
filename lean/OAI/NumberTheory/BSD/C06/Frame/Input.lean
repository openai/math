module

public import OAI.NumberTheory.BSD.C06.Orient.RankStage
public import OAI.NumberTheory.BSD.C06.Poly.Euler
public import OAI.NumberTheory.BSD.C06.Frame.Good
public import OAI.NumberTheory.BSD.C06.Forge.TestDef

@[expose] public section
noncomputable section

open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.C06.Frame

/-- Finite edge systems of each color and arbitrarily large arity with real extremality
and a uniform phase gap, tested on all distinct pairs. -/
def Input (E : Geo) (S : RankStage) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ (c : Color) (n : ℕ), ∃ s : Finset Edge,
    n ≤ s.card ∧
    (∀ e ∈ s, e.a.color = c) ∧
    (s : Set Edge).PairwiseDisjoint Edge.scope ∧
    (let t := s.biUnion Edge.scope
     ∃ F : LexMod (widthChart E t) S.C,
       F.IsLinear S.k.toScalars ∧ F.GoodPD ∧
       (∀ x, F.volEuler (diagW t x) = ∏ e ∈ s, (x e.a + x e.b)) ∧
       ∀ e ∈ s, ∀ e' ∈ s, e ≠ e' →
         testPair e e' (EP.shift (dflt t) • F.volEuler) = 1 ∧
         (c = .M → testPhase e e' (EP.shift (dflt t) • F.volEuler) ≤ 1 - δ))

end OAI.NumberTheory.BSD.C06.Frame
