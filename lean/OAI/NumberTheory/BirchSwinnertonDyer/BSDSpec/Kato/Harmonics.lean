module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato.Law
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato.KummerPin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Samples.Fees


set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato
open Nat (Primes)
open scoped Matrix Real
open Samples Ports

variable {W : WeierstrassCurve ℤ} {P : Places} {p : Primes}
    {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Cyclotomic interpolation datum at p.

Use class z/(2b) in the label variable. Thus the period law is
for input (X⁺+X⁻)/2. -/
structure Pitch (W : WeierstrassCurve ℤ) (P : Places) (p : Primes)
    (ι : Type) [Fintype ι] [DecidableEq ι] where
  F : Frame W p P ι
  pin : Pin P (κ p) F.ρ F.J F.ζ F.v F.s
  calibration : KummerPin F pin
  T : Tower p
  b : ℤ_[p]
  ne : b ≠ 0
  z : Γ → ι → T.Ω
  cocycle : IsCrossed (fun g x => Twist F.ρ (fun h => (T.ψ (κ p h)).val) g *ᵥ x) z
  unramified (q : Primes) (h : q ≠ p) (good : (W.baseChange (ZMod q)).Δ ≠ 0)
      (g) (hg : Inertia q g) : z (P.loc q g) = 0
  critical : PeriodLaw F pin T (F.X 1 + F.X (-1)) b z

/-- Joint laws at one weight and prime. `σ` relabels the coordinates. -/
def Pitch.Registers (t : Pitch W P p ι) (L : ℂ → ℂ) (n : ℕ)
    {V : Profile} (σ : V.ι ≃ ι) (m : Mark V) : Prop :=
  (∀ g i j, V.act p g i j = (κ p g).val ^ n * t.F.ρ g (σ i) (σ j)) ∧
  Cocycle V p id (m.z p) ∧
  -- Deligne: i·imaginary part of the negative archimedean column
  (∀ i, (star (m.arch i) - m.arch i) / 2 =
    deriv L (1 - n) / (2 * π * Complex.I) * (t.F.X ((-1)^n) (σ i) / 2 : ℂ)) ∧
  -- power specialization (Euler factor may vanish at n=1)
  ∃ evalPow : t.T.Ω →ₐ[ℤ_[p]] ℤ_[p], Continuous evalPow ∧
    (∀ u, evalPow (t.T.ψ u) = u.val ^ n) ∧
    ∃ w, ∀ g i, (evalPow (t.z g (σ i)) : ℚ_[p]) / (2 * t.b) =
      Polynomial.aeval ((p.val : ℚ_[p]) ^ (n-1)) (euler W p) * m.z p g i + V.cob p w g i

def atlasPlaces (a : Atlas) : Places where
  ιInf := a.j.toRingHom
  c := a.c
  conjugation := a.j_c
  ι q := (a.prolong q).toRingHom
  loc := a.loc
  restriction := a.prolong_loc

/-- For each elliptic input: one coordinate system (agreement of
periods, cycles, pairing etc.) and cyclotomic data at all primes;
for each n ≥ 1 one column with joint laws at every prime and at infinity.
No auxiliary omissions needed. -/
def HarmonicsAt (a : Atlas) : Prop :=
  ∀ W : WeierstrassCurve ℤ, (W.baseChange ℚ).IsElliptic → IsMinimal W →
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
    (t : ∀ p, Pitch W (atlasPlaces a) p ι) (L : ℂ → ℂ),
    (∀ p q, (t p).F.speed = (t q).F.speed ∧ (t p).F.period = (t q).F.period ∧
      (t p).F.y = (t q).F.y ∧ (t p).F.X = (t q).F.X ∧ (t p).F.J = (t q).F.J) ∧
    Differentiable ℂ L ∧
    (∀ s : ℂ, 3/2 < s.re → L s ≠ 0 ∧
      HasProd (fun q => (Polynomial.aeval (1 / (q.val : ℂ)^s) (euler W q))⁻¹) (L s)) ∧
    ∀ n : ℕ, 1 ≤ n → L (1 - n) = 0 ∧
      ∃ (V : Profile) (σ : V.ι ≃ ι) (m : Mark V),
        V.Aligned a ∧ Admitted a m ∧ star m.arch ≠ m.arch ∧
          ∀ p, (t p).Registers L n σ m

def Harmonics : Prop :=
  ∃ a, HarmonicsAt a

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato
