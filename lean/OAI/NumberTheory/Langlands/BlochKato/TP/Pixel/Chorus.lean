module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Tower
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Chimes
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Brush
public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Echo

/-!
# Pixel: wind packets

P9 TP.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pixel



open Studio Light Filter Scale

def Aligned (q : Nat.Primes) {J : Type} (c : J → ℝ) : Prop :=
  ∀ i j, ∃ w : ℤ, c j = c i + w * logPrime q

section
variable {I : ℕ → Type} {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

variable (I K) in
structure Chorus (J : Type) where
  e : ∀ n, I n → J → Echo K

def Chorus.brush {J : Type} (o : Chorus I K J) (k : J) : Brush I K :=
  ⟨fun n i => (o.e n i k).toComb⟩

end

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

def Live (R : Rates K) (v : Place ℚ) {J : Type} (e : J → Echo K)
    (h : ∀ k, (e k).I) : Prop :=
  ∃ (E : Point) (A : Type) (_ : AddCommGroup A) (_ : Module E.R A)
    (D : Type) (_ : AddCommGroup D) (p : Film K E A D) (a b : ℝ) (d : D),
    p.Lit R ∧ 0 ≤ a ∧ 0 ≤ b ∧ (∀ k, MaxPlateau (e k).P v a b) ∧
    ¬ (p.wAway v d ≤ p.block v (coin K v a) (coin K v b) d e h)

/-- Ghost realization; no promise that labels are in an actual tooth or
its deeper seams. -/
def Choral (R : Rates K) (l : LieQuotient K) (q : Nat.Primes) {J B : Type}
    (c : J → ℝ) (α : B → TimeGroup K → ℝ) (δ : ℝ)
    (e : J → Echo K) : Prop :=
  ∀ h, Live R (pier q) e h →
    ∃ z, Chimes l q c z ∧ ∀ k j,
      |cuffed (c k) (α j) (z k) - cuffed (c k) (α j) ((e k).tag (h k))| ≤ δ


structure Chorus.Stage {I : ℕ → Type} {J : Type} (o : Chorus I K J)
    (R : Rates K) (l : LieQuotient K) (q : Bells I) (c : J → HT I) (P : J → HS I K)
    {B : Type} (α : B → TimeGroup K → ℝ) (fee : HP I K) : Prop where
  etch (k) : (o.brush k).Etches R (P k) false fee
  reads (k j) : (o.brush k).Reads (fun n i => cuffed (reps (c k) n i) (α j))
  apart {a x} : 0 ≤ a → RingsCoin q a x → fee ⊓ x = 0
  away : ∀ᶠ n in uf.f, ∀ i k, Away (pier (q n i)) (o.e n i k).bill
  pin : fee.IsPin
  chamber : ∀ᶠ n in uf.f, ∀ i k, (o.e n i k).Chamber R (pier (q n i))
  choral : ∀ᶠ n in uf.f, ∀ i, Choral R l (q n i)
    (fun k => reps (c k) n i) α (blur n) (o.e n i)

structure ChorusAPI (R : Rates K) : Prop where
  stage {l : LieQuotient K} {I : ℕ → Type} {q : Bells I}
      {B J : Type} [Finite B] [Finite J]
      {c : J → HT I} {P : J → HS I K} {α : B → TimeGroup K → ℝ} :
    Soundings l q → (∀ j, Letter l (α j)) →
    (∀ᶠ n in uf.f, ∀ i, Aligned (q n i) (fun k => reps (c k) n i)) →
    (∀ k, Tower q (c k) (P k)) →
    ∃ o fee, Chorus.Stage o R l q c P α fee


end OAI.NumberTheory.Langlands.BlochKato.TP.Pixel
