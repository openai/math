module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.HEligible
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.HT
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Tax
public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Cover

/-!
# Pixel: wide seam windows and port pins

P9 TP.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pixel



open Light Studio Filter Scale TimeGroup

abbrev Bells (I : ℕ → Type) := ∀ n, I n → Nat.Primes

def pier (q : Nat.Primes) : Place ℚ := (FinPlace.ratEquiv.symm q).toPlace

variable {I : ℕ → Type}

def Portable (q : Bells I) : Prop := RowQP (fun n i => ((q n i).val : ℝ))

section
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

def RingsCoin (q : Bells I) (h : HB I) (x : HP I K) : Prop :=
  Draw x (fun n i => coin K (pier (q n i)) (reps h n i))

structure Tower (q : Bells I) (t : HT I) (E : HS I K) : Prop where
  nn : 0 ≤ E
  short : E.Short
  support : ∀ᶠ n in uf.f, ∀ i (z : TimeGroup K), 0 < (reps E n i : Seam K) z →
    |z.1.toAdd - reps t n i| ≤ logPrime (q n i) / 2 + 1/5

def Hails (q : Bells I) (a b : HB I) (E : HS I K) : Prop :=
  ∀ᶠ n in uf.f, ∀ i,
    let v := pier (q n i)
    0 < v.period ∧ ∃ c, ∀ z : TimeGroup K,
      z.1.toAdd ∈ Set.Ico c (c + v.period) →
      max (4*reps a n i) (4*reps b n i/scale z) ≤ v.period * (reps E n i : Seam K) z

end
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

structure Soundings (l : LieQuotient K) (q : Bells I) : Prop where
  qp : Portable q
  good : ∀ᶠ n in uf.f, ∀ i, Good l (q n i)


variable (K) in
structure TowerAPI : Prop where
  raise {I : ℕ → Type} {q : Bells I} {l : LieQuotient K}
      {t : HT I} {E F : HS I K} (a b : HB I) :
    Soundings l q → Tower q t E → Tower q t F →
    ∃ P : HS I K, E ≤ P ∧ F ≤ P ∧ Tower q t P ∧ Hails q a b P
  port {I : ℕ → Type} {q : Bells I} {P : HS I K} {a b x y i j} :
    0 ≤ P → P.Short → Hails q a b P → i ≠ j → 0 ≤ a → 0 ≤ b →
    RingsCoin q a x → RingsCoin q b y →
    HEligible (mark i x) (mark j y) (seam i j P)
  erase {I : ℕ → Type} {q : Bells I} {a : HB I} {E : HS I K} :
    Portable q → 0 ≤ a → 0 ≤ E → E.Short →
    ∃ c : HB I, 0 ≤ c ∧ ∀ {b x y i j}, c ≤ b →
      RingsCoin q a x → RingsCoin q b y → i ≠ j →
      HEligible (seam i j E) (mark i x) (mark j y)

end OAI.NumberTheory.Langlands.BlochKato.TP.Pixel

