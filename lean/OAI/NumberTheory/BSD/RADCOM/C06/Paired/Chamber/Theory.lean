module
public import OAI.NumberTheory.BSD.RADCOM.C06.Paired.Chamber.Reading
public import OAI.NumberTheory.BSD.RADCOM.Hub.Sat.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Neutral
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.NarrowLinear
public import OAI.NumberTheory.BSD.RADCOM.Cat.FreeUl

namespace OAI.NumberTheory.BSD.RADCOM.Paired

open SF

/-- Asymptotics of chamber readings. -/
public class StageTheory : Prop where
  stage {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W : Coh} {P : GoodSet}
    [W.Coords] [W.Dense] [W.Trimmed] [W.Monster] [W.TorComplete] [W.Scaled]
    [W.RRegular P] {h : Color} {v : VMark T h W P} {p : Finset Pos} {K : ℝ}
    {U : Ultrafilter ℕ} [FreeUl U] {k : ℕ → Chamber} :
    Session v p K → Chamber.Shrinks U k →
      Series (fun i => (k i).readings v p) U ∧
      ∃ F : Pen T W.N, Displays (fun i => (k i).readings v p) U F

/-- The inert-prime estimate. Here all horizontal marks have color M,
the auxiliary curve. -/
public class AntiTheory : Prop where
  test {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W : Coh} {P : GoodSet}
    [W.Coords] [W.Dense] [W.Trimmed] [W.Monster] [W.TorComplete] [W.Scaled]
    [W.RRegular P] {v : VMark T .M W P} {p : Finset Pos} {K : ℝ}
    {k k' : Chamber} {q : Nat.Primes}
    (σ : Pin p) {A : HMat ℕ} :
    Session v p K → k.Good → k'.Good →
    k.Double k' q → q ∈ P → q.val % 4 = 3 →
    Sound (k.readings v p) → Sound (k'.readings v p) →
    Fit σ.rest A → Anti (k.readings v p) (k'.readings v p) σ A

end OAI.NumberTheory.BSD.RADCOM.Paired
