module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment.Moment


set_option autoImplicit false

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Recognition

open Abelian Moment Filter
open scoped Topology

/-! ## Accuracy criterion -/

/-- For finite sets. -/
def average {ι : Type} (c : ι → ℂ) (s : Set ι) : ℂ :=
  (∑ᶠ v ∈ s, c v) / s.ncard

def sample {ι : Type} (q : ι → ℕ) (p : Set ι) (I : Set ℝ) : Set ι :=
  {v ∈ p | (q v : ℝ) ∈ I}

/-- Interval from X to X+Y with any endpoint conventions.
Length from X^(1−η) to X. -/
def Window (η X Y : ℝ) (I : Set ℝ) : Prop :=
  X ^ (1-η) ≤ Y ∧ Y ≤ X ∧ Set.Ioo X (X+Y) ⊆ I ∧ I ⊆ Set.Icc X (X+Y)

/-- Accuracy of sampling c on p (primes of interest), with norms q.
Exponent γ: for each 0 < η < γ get power saving up to γ−η,
leading to exact integer recovery of z by rounding. -/
structure Score {ι : Type} (q : ι → ℕ) (p : Set ι) (γ : ℝ) (c : ι → ℂ) (z : ℂ) : Prop where
  positive : 0 < γ
  finite (X) : (sample q p (Set.Iic X)).Finite
  target_integer : ∃ n : ℤ, z = n
  initial : Tendsto (fun X => average c (sample q p (Set.Iic X))) atTop (𝓝 z)
  size (η : ℝ) : 0 < η → η < γ →
    ∃ a > (0:ℝ), ∃ b > (0:ℝ), ∀ᶠ X in atTop, ∀ Y I, Window η X Y I →
      a * (Y / Real.log X) ≤ (sample q p I).ncard ∧
      ((sample q p I).ncard : ℝ) ≤ b * (Y / Real.log X)
  error (η ε : ℝ) : 0 < η → η < γ → 0 < ε →
    ∃ C > (0:ℝ), ∀ᶠ X in atTop, ∀ Y I, Window η X Y I →
      ‖average c (sample q p I) - z‖ ≤ C * X ^ (η - γ + ε)
  rounds (η : ℝ) : 0 < η → η < γ →
    ∀ᶠ X in atTop, ∀ Y I, Window η X Y I →
      ∀ n : ℤ, ‖average c (sample q p I) - n‖ < 1/2 ↔ z = n

/-! ## Statistics made from point counts -/

variable {K : Type} [Field K] [NumberField K]
variable (A B : Points K)

/-- Tensor row via counts over the residue field itself. -/
def mixedCount (v : FinitePrime K) : ℝ :=
  q v * (1 - A.normalized v 1) * (1 - B.normalized v 1)

/-- Last row, via counts over the quadratic extension of the residue field. -/
def twiceCount (v : FinitePrime K) : ℝ :=
  q v * (1 - A.normalized v 2)

/-- All rows. -/
def countTerm (r : Row) (v : FinitePrime K) : ℂ :=
  combine r (mixedCount A B v) (mixedCount A A v) (twiceCount A v)

def distanceCount (v : FinitePrime K) : ℝ :=
  q v * (A.normalized v 1 - B.normalized v 1)^2

/-! ## Recovery -/

variable {A B}

def gain (K : Type) [Field K] [NumberField K] (d m : ℕ) : ℝ :=
  1 / (cost K d m + 1)

def Factors {D : Type} [Group D] (π : Galois K →* D) (χ : Galois K → ℂ) : Prop :=
  ∀ g g', π g = π g' → χ g = χ g'

/-- Class sample in a set s of primes. -/
def inClass (F : Frame K) (s : Set F.V)
    {D : Type} [Group D] (π : Galois K →* D) (x : D) : Set F.V :=
  {v ∈ s | IsConj (π (F.frob v)) x}

/-- Recovery accuracy for one row: averaging traces or averaging the
count analogue. -/
def Recovers (F : Frame K) (A B : Points K) (r : Row)
    (p : Set F.V) (γ : ℝ) (z : ℂ) : Prop :=
  Score F.q p γ (fun v => term r A B (F.index v)) z ∧
  Score F.q p γ (fun v => countTerm A B r (F.index v)) z

/-- For abelian varieties A, B of dimension ≤ d (d positive).
Take s any cofinite set of primes (e.g., good reduction, no ramification
in our finite quotient). -/
structure Accuracy (F : Frame K) (A B : Points K) (d : ℕ) (s : Set F.V) : Prop where
  whole (r) : Recovers F A B r s (gain K d 1) (target r A B)
  isogeny_test :
    Score F.q s (gain K d 1) (fun v => distanceCount A B (F.index v)) (distSq A B)
  via_class {D : Type} [Group D] [Fintype D] (π : Galois K →* D)
      (hs : Function.Surjective π) (ho : IsOpen (π.ker : Set (Galois K)))
      (δ) (hδ : A.IsDagger δ) (r) (hf : Factors π (character r A B δ))
      (g : Galois K) :
    Recovers F A B r (inClass F s π (π g)) (gain K d (Fintype.card D))
      (character r A B δ g)
  via_three {D : Type} [Group D] (π : Galois K →* D)
      (h : ∀ g, π g = 1 → Fixes3 A g ∧ Fixes3 B g)
      (δ) (hδ : A.IsDagger δ) (r) :
    Factors π (character r A B δ)

def Goal (F : Framing) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (A B : Points K), A.IsAV → B.IsAV →
    ∀ d, 0 < d → A.dim ≤ d → B.dim ≤ d →
      ∀ s ∈ cofinite, Accuracy (F K) A B d s

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Recognition
