module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Deck
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.StatementsAbelianIsogeny


set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Moving

open Set MeasureTheory Filter Choir
open scoped Topology

open scoped ComplexConjugate

variable (P : Profile) (J : ℝ) (q : Pitch)

def Spacing : Prop :=
  1 ≤ J ∧ 100 * Real.sqrt (∫ t : ℝ, (t^2 * P.p t)^2) ≤ J^2

def N := ⌊q.D / (4*J)⌋₊
def pos (j : ℤ) := 3*q.L/2 + j*J/q.w
def scale := Real.sqrt (2/3) / Real.sqrt (N J q)

def array (f : ℝ → ℂ) : Sq (N J q) :=
  Matrix.of fun i j => scale J q * f (pos J q ((i.val : ℤ) - (j.val : ℤ)))

/-- Full matrix as a reference (can also be read as a finite prime sum). -/
def model (y : ℝ) (ρ : ℂ → ℂ) :=
  array J q (fun u => Z P q ρ u y)

def W (B y : ℝ) : Set ℂ := box (B/q.L) q.w y

/-- The data acquisition kernel (zero also on the right). -/
def mic (B y : ℝ) (z : ℂ) : Sq (N J q) :=
  if z.re ≤ 0 then
    let w := z - Complex.I * y
    array J q (fun u => q.tent B w * K P q u w)
  else 0

/-- Allows computational error as well as noise on the input.
With exact computations take e = (v+Lb)/D. -/
def Receives (B y : ℝ) (ρ : ℂ → ℂ) (r e : ℝ) (A : Sq (N J q)) : Prop :=
  ∃ (v b : ℝ) (o : Report), Fits (W q B y) ρ r v b o ∧
    nuclear (A - observe o (mic P J q B y)) + (v + q.L*b) / q.D ≤ e

/-- Prediction of Hom rank before rounding. -/
def predict {n : ℕ} (A B : Sq n) : ℝ :=
  (reading 10 A ^ 2 + reading 10 B ^ 2 - reading 10 (A - B) ^ 2)/2

def corr {n : ℕ} (A B : Sq n) : ℂ :=
  (∑ i, ∑ j, A i j * conj (B i j)) / n

structure Rates where
  D₀ : ℝ
  c₀ : ℝ
  γ : ℝ
  C : ℝ
  δ : ℕ → ℝ
  depth_pos : 0 < D₀
  c_pos : 0 < c₀
  rate_pos : 0 < γ
  C_pos : 0 < C
  δ_pos (g) : 0 < δ g

def loss := q.D ^ (-1 / 4 : ℝ)

def Rates.floorError (R : Rates) (q : Pitch) (B : ℝ) : ℝ :=
  loss q + Real.exp (-R.γ * B)

/-- Target error function (α=2/3, β=1/2 for reading, and
α=1/3, β=1/4 for matrix). -/
def Rates.bound (R : Rates) (q : Pitch) (B α β H r e : ℝ) : ℝ :=
  R.C * (H * (R.floorError q B + (r/q.D)^β) + H^(1-α) * e^α + e)

variable {I : Type} [Fintype I]

/-- Outcome on a single good window. Uniform over all combinations
and observations (even adversarially chosen at each y). -/
structure Reliable (R : Rates) (X : I → Voice) (B y : ℝ) : Prop where
  reference (a b : I → ℂ) :
    ‖corr (model P J q y (mix X a)) (model P J q y (mix X b)) - pairing X a b‖ ≤
      2 * h X a * h X b * loss q
  accuracy (a : I → ℂ) (r e : ℝ) (A : Sq (N J q)) :
    Receives P J q B y (mix X a) r e A → r ≤ R.c₀ * q.D →
    |reading 10 A - h X a| ≤ R.bound q B (2/3) (1/2) (h X a) r e ∧
    ∀ M, Sonar.Trim 10 A M →
      hs (M - model P J q y (mix X a)) ≤ R.bound q B (1/3) (1/4) (h X a) r e
  distinct (a : I → ℂ) :
    0 < h X a → R.D₀ ≤ B →
    R.c₀ * q.D ≤ spots (W q B y) (mix X a)
  impossible (a : I → ℂ) :
    0 < h X a → R.D₀ ≤ B →
    ∀ r v b : ℝ, r ≤ R.c₀ * q.D → v + q.L*b ≤ R.c₀ * q.D * h X a →
      ¬ Fits (W q B y) (mix X a) r v b (fun _ => 0)
  decision (i j : I) (r e : ℝ) (A A' : Sq (N J q)) :
    (X i).e = 1 → (X j).e = 1 →
    Receives P J q B y (fun z => (X i).m z) r e A →
    Receives P J q B y (fun z => (X j).m z) r e A' →
    let w := R.floorError q B + r/q.D + e
    let G := (X i).A
    let G' := (X j).A
    (w ≤ R.δ 0 → (G.Isogenous G' ↔ reading 10 (A - A') < 1/2)) ∧
    ∀ g, w ≤ R.δ g → G.dim ≤ g → G'.dim ≤ g →
      |predict A A' - G.homDim G'| < 1/2

/-- **Recovery in one window.**

Can take m even, m > 4p to get a bound with D to the −p.
The exceptional set may depend on B,D. We allow any B ≥ 1. -/
structure Recovery : Prop where
  trimming : Trimming
  queries (P : Profile) (J : ℝ) (q : Pitch) (B y : ℝ) :
    Spacing P J → q.Valid → 1 ≤ B →
    ∀ i j, Query (W q B y) (fun z => mic P J q B y z i j)
  window (P : Profile) (J : ℝ) :
    Spacing P J → ∃ R : Rates,
    ∀ θ ∈ Ioc (0 : ℝ) 1, ∀ m : ℕ, 0 < m → Even m →
    ∀ (I : Type) [Fintype I] (X : I → Voice),
    ∃ C : ℝ, ∀ᶠ T in atTop,
    ∀ q : Pitch, q.Valid → q.L = θ * Real.log T / (20*m) → R.D₀ ≤ q.D →
    ∀ B : ℝ, 1 ≤ B →
    ∃ E : Set ℝ, MeasurableSet E ∧
      (ordinates T (T ^ θ)).real E ≤ C * (loss q ^ m + Real.exp (-R.γ * B)) ∧
      ∀ y ∈ Icc T (T+T^θ) \ E, Reliable P J q R X B y

/-! ## Pair correlation -/

/-- Cap to the closed disk (radial projection). -/
def clip (r : ℝ) (z : ℂ) : ℂ :=
  if ‖z‖ ≤ r then z else (r / ‖z‖ : ℝ) * z

def PairCorrelation : Prop :=
  ∀ (P : Profile) (I : Type) [Fintype I] (X : I → Voice) (a b : I → ℂ),
  ∀ θ ∈ Ioc (0 : ℝ) 1,
  ∃ c C : ℝ, 0 < c ∧ ∀ᶠ T in atTop,
    ∀ q : Pitch, q.Valid → q.L = θ * Real.log T / 20 →
    ∀ u ∈ q.range,
      let r := Real.exp (rate * q.D / 4)
      let μ := ordinates T (T^θ)
      ∃ (G : ℝ → ℂ) (E : ℝ → ℝ),
        Measurable G ∧ Integrable G μ ∧ Measurable E ∧ Integrable E μ ∧
        (∫ y, G y ∂μ) = pairing X a b ∧
        (∫ y, E y ∂μ) ≤ C * Real.exp (-c * q.D) ∧
        ∀ y ∈ Icc T (T+T^θ), ∀ χ χ', q.Taper q.D χ → q.Taper q.D χ' →
          let A := read P q (mix X a) χ u y
          let B := read P q (mix X b) χ' u y
          ‖(q.L/u : ℝ) * (clip r A * conj (clip r B)) - G y‖ ≤ E y ∧
          (4 * Real.log (Real.log T) ≤ rate * q.D →
            ‖(q.L/u : ℝ) * (A * conj B) - G y‖ ≤ E y)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Moving
