module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Tariff.Pocket

/-!
# Landing and pay

Finish off a trajectory from an arbitrary station, by going from the
landing pad to final pad, scanning, and charging terminal fees.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch

open _root_.CategoryTheory LatticeModifications Supply Emission Rush

variable {E : Type} [Field E] [NumberField E]
  {g : FieldSetup E} {p : Nat.Primes} {l : g.Scope p} {y : ℕ → g.QuakeShape}
  {J : Type}
  {K : Ac.{0}} [Tensor K] {S : Script} [Serre.Available.{0}]

variable (V : UFrame J)

section

variable (q : Film l K S) (D : Depot K)

def tail (F : Face) (T : J → Terrain l y) (W : J → ℝ)
    (n : (S.theme (StageIdx J)).Pad (stage V)) :
    (D.hub (q.finalYears W) F n).C ⟶ (q.collection D V F F T W).book.C :=
  D.walk (q.finalYears W) (q.finalPatch T) F F n (q.finalPad V F T) ≫
    D.scan (W := V) (Z := fun _ => frame) (q.finalYears W) (.id _) F (q.finalPad V F T).data

end

variable {q : Film l K S} {D : Depot K}

def pay (a : q.Tariff D) (F : Face) (T : J → Terrain l y) (W : J → ℝ)
    (n : (S.theme (StageIdx J)).Pad (stage V))
    {A : Lab.Venue (orth F)} (G : A.C ⟶ (D.hub (q.finalYears W) F n).C) :
    A.C.Obj → ℂ :=
  Lab.Venue.bill V _ (G ≫ tail V q D F T W n) (a.fees F F T W)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch
