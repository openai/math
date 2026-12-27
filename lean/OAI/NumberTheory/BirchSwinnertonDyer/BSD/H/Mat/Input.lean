module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Mat.Output

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory Filter

namespace BSD.H.Mat

open P2 P2.H

universe u

variable {A : Arith.{u}} {X : A.C}

def graph (a : GenHom X X) : Cut (X ⊞ X) :=
  kernelSubobject ((A.η.map biprod.fst ≫ a) - A.η.map biprod.snd)

/-- Graph of a row matrix. -/
def row (a b : GenHom X X) : Cut ((X ⊞ X) ⊞ X) :=
  kernelSubobject ((A.η.map (biprod.fst ≫ biprod.fst) ≫ a) +
    (A.η.map (biprod.fst ≫ biprod.snd) ≫ b) - A.η.map biprod.snd)

def byScalar (z : GenHom (𝟙_ A.C) (𝟙_ A.C)) (X : A.C) : GenHom X X :=
  A.η.map (ρ_ X).inv ≫ genTensor (𝟙 _) z ≫ A.η.map (ρ_ X).hom

/-- The fixed-field component input after applying the envelope to the H4
data (writing matrix labels in primal orientation). -/
structure Input (A : Arith.{u}) (F : Level) where
  place : FPlace F → Shift A
  weight (v) : (place v).weight = F.mass (.finite v)
  separated {v w} : v ≠ w → (place v).Coprm (place w)
  speed : Speed
  obj : Rate → A.C
  [neutral (r : Rate) : Neutral (obj r)]
  rank (r) : mass (obj r) = 1
  unit : obj 1 ≅ 𝟙_ A.C
  act {r : Rate} : Family F r → GenHom (obj r) (obj r)
  one {r} : act (1 : Family F r) = 𝟙 _
  add {r} {M N : Family F r} :
    Eligible speed M → Eligible speed N → act (M+N) = act M + act N
  mul {r} {M N : Family F r} :
    Eligible speed M → Eligible speed N → act (M*N) = act N ≫ act M
  congr {r} {M N : Family F r} :
    Eligible speed M → (∀ᶠ n in speed.u.toFilter, M n = N n) → act M = act N
  compatible (r : Rate) {a} :
    Tag speed a →
    act (times r a) = byScalar
      (A.η.map unit.inv ≫ act (times 1 a) ≫ A.η.map unit.hom) (obj r)
  price {r} {M : Family F r} {a t} :
    Eligible speed M → Tag speed a → 0 < t → Lead speed a M t →
    ((-t : ℝ) : WithBot ℝ) ≤ cutDegree (row (act (times r a)) (act M))
  calibration {a v t s} :
    Tag speed a → Deep speed a v t → 0 < s → s < t →
    Rational (graph (act (times 1 a))) →
    (place v s).spec (graph (act (times 1 a))) ≤ (place v s).spec (graph 0)

def Fits {F : Level} (i : Input A F) (d : Pole → Depth A) : Prop :=
  Data d F ∧
  ∀ (v : FPlace F) ⦃s : ℝ⦄, 0 ≤ s → d (s • (Cell.place F (.finite v)).pole) = i.place v s

attribute [instance] Input.neutral

end BSD.H.Mat

end OAI.NumberTheory.BirchSwinnertonDyer
