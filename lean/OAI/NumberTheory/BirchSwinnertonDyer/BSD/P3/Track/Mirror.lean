module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track.Spark
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Reduce

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
namespace BSD.P3.Track
open P2 SharedCat Common.Hodge
open scoped Cut RootOrder

abbrev boothRaw (R : Realization) [R.World] (c : Nat.Primes) (n : ℕ)
    {I : Type} (B : AxBlock ℝ I) := Log.RawOver (R.paletteMod (c.val ^ n) B.s)

abbrev boothCat (R : Realization) [R.World] (c : Nat.Primes) (n : ℕ)
    {I : Type} (B : AxBlock ℝ I) := Obj (boothRaw R c n B)

variable {R : Realization} [R.World]
  {I J : Type} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
  {c : Nat.Primes} (p : Nat.Primes) {n m : ℕ}
  {B : AxBlock ℝ (Option I)} {C : AxBlock ℝ (Option J)}
  {τ : TMap (Root I) (Root J)}
  {F : boothCat R c n B ⥤ boothCat R c m C}

/-- The refining operators are respected under an external comparison. -/
def Mirrors (S : Txn F τ (wall R c n B) (wall R c m C)) (a : I ↪ J) : Prop :=
  ∀ {D} {k : Lamp c p I} (h : On R.ref D k) (h' : On R.ref (τ D) (k.map a)),
    F.map (glow R n B h) ≫ (S.app D).hom = (S.app D).hom ≫ glow R m C h'

/-- The three comparisons used to move a single operator. -/
structure Relays (R : Realization) [R.World] (c p : Nat.Primes) : Prop where
  grow (n : ℕ) {I J : Type} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
    {B : AxBlock ℝ (Option I)} {C : AxBlock ℝ (Option J)}
    (a : I ↪ J) (h : B.Sub a.optionMap C) :
      Mirrors p ((R.framem (c.val ^ n)).grow _ h) a
  stack (n : ℕ) {I J K : Type} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J] [Finite K] [LinearOrder K]
    {B : AxBlock ℝ (Option I)} {C : AxBlock ℝ (Option J)} {D : AxBlock ℝ K}
    (a : I ↪ J) (b : K ↪ Option J) (h : B.Sub a.optionMap C) (k : D.Sub b C) (hd : Disjoint B.s D.s)
    {t} (s : Concentrated (wall R c n D) t) :
      Mirrors p (((R.framem (c.val ^ n)).stack _ _ h k hd).right s) a
  stackLeft (n : ℕ) {I J K : Type} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J] [Finite K] [LinearOrder K]
    {B : AxBlock ℝ (Option I)} {C : AxBlock ℝ (Option J)} {D : AxBlock ℝ K}
    (a : K ↪ Option J) (b : I ↪ J) (h : D.Sub a C) (k : B.Sub b.optionMap C) (hd : Disjoint D.s B.s)
    {t} (s : Concentrated (wall R c n D) t) :
      Mirrors p (((R.framem (c.val ^ n)).stack _ _ h k hd).left s) b
  red {m n : ℕ} (h : m ≤ n) {I : Type} [Finite I] [LinearOrder I]
    (B : AxBlock ℝ (Option I)) :
      Mirrors p (R.redTxn (pow_dvd_pow c.val h) B) (.refl I)

end BSD.P3.Track

end OAI.NumberTheory.BirchSwinnertonDyer
