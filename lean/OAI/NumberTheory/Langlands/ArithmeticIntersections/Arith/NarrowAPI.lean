module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RichDefs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Tile
public import OAI.NumberTheory.Langlands.InkLaw

/-!
# Wide recut

For P5. Approximate Ink over fresh torsion quotients of neutrals gives exact Ink over tiled torsion,
for input to despecialization.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open CategoryTheory.Langlands
open scoped Ac
open Law

variable {R : Arith}

def Sheltered (X : R.C) : Prop :=
  ∃ U : R.N, ∃ p : Mor (R.nObj U) X, p.Epic

def ShelteredSolution (s : (Map.id R).Spec) {ι κ : Type} [Fintype ι]
    {Y : κ → R.RatCat} (k : ∀ t, Ink ι (Y t)) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (X : (Map.id R).Disj) (x : ι → Mor X X), len _ X = 1 ∧
      Sheltered ((Map.id R).disjIncl X) ∧ ∀ t, (k t).Near s.ratAct.toBiAF x ε

def ReflectsHere (s : (Map.id R).Spec) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {Y : κ → R.RatCat}
    (k : ∀ t, Ink ι (Y t)),
    ShelteredSolution s k → Ink.Soluble (tensorBi R.RatCat) k

class NarrowAPI : Prop where
  recut {R : Arith} [R.HRich]
    (s : (Map.id R).Spec) {ι κ : Type} [Fintype ι] [Fintype κ]
    {Y : κ → R.RatCat} (k : ∀ t, Ink ι (Y t))
    (sol : ShelteredSolution s k) :
    ∃ (r : R.Radix) (T : (Map.id R).Disj) (x : ι → Mor T T),
      r.Tiled ((Map.id R).disjIncl T) ∧ len _ T = 1 ∧
      ∀ t, (k t).Holds s.ratAct.toBiAF x

theorem reflects_here [NarrowAPI] {R : Arith} [R.HRich] (s : (Map.id R).Spec)
    (d : ∀ (r : R.Radix) (T : (Map.id R).Disj),
      r.Tiled ((Map.id R).disjIncl T) → len _ T = 1 → Ink.Reflects s.ratAct.toBiAF T) :
    ReflectsHere s := by
  intro ι κ _ _ Y k sol
  obtain ⟨r,T,x,h,e,g⟩ := NarrowAPI.recut s k sol
  exact d r T h e k x g

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
