module
public import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Haze
public import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Path
public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Pan

@[expose] public noncomputable section

open OAI.NumberTheory.RankCircuits NumberField MeasureTheory
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.BSD.RADCOM.CT
open Fan Dusk Rostrum

/-- Common translation in core direction. The parameter u bounds
all T's in a simultaneous comparison. -/
def harbor (u : ℝ) : Base := (32 * u) • core

/-- Distance for the forward packet turn. -/
def runup (u : ℝ) : ℝ := 64 * u

/-- The geometry and box parameters for a slide. -/
structure Slide where
  tilt : Tilt
  ap : Ap
  d : ℝ
  T : ℝ
  u : ℝ
  band : OAI.NumberTheory.BSD.RADCOM.Band
  psi : Profile band
  m : ℕ
  side : ℕ
  [nz : NeZero side]
  /-- Merge box for packet letter has this side, merge with own fits double. -/
  wide : ℕ

attribute [instance] Slide.nz

namespace Slide

variable (a : Slide)

structure Valid : Prop where
  slant : slanted a.tilt
  d : 0 < a.d
  ratio : a.ap.v * a.d = a.T
  cap : a.T ≤ a.u
  cover : a.side ≤ a.wide
  dvd : a.side ∣ a.wide

/-- Shortening factor. -/
abbrev κ : ℝ := a.ap.eps^2 / 2

def site (t : ℝ) : Base := harbor a.u - (t * a.d) • z a.tilt

def f : Base :=
  ((1 - a.ap.eps) * a.d) • z a.tilt + (a.ap.eps * a.T) • r a.tilt

abbrev cone := a.ap.wedge a.tilt

abbrev zone := slab a.band a.tilt

def depth (s t : ℝ) (q : Base) := s * t * a.T * a.psi ⟪r a.tilt, q⟫

variable (K : Type) [Field K] [NumberField K]

/-- Bias, unscaled and unshortened, by the quote formula. -/
def bias :=
  OAI.NumberTheory.HeckeWeil.absDeg K * Real.log a.side * a.d +
  a.m * ∫ q, ((-(a.d * ⟪z a.tilt, q⟫) + a.T * a.psi ⟪r a.tilt, q⟫)⁺ -
    (-(a.d * ⟪z a.tilt, q⟫))⁺) ∂Momentum.Λ Base

abbrev quota := Rostrum.quota K a.m a.band a.ap a.tilt (2 * a.wide)

/-- Profile error allowance. -/
def loss := a.m * a.T * a.ap.v * |a.psi.error|

variable {K} (D : Deck) {α : Type} {p : Nat.Primes}

/-- Endpoint ledger, net of bias. Scale s and shortening t. -/
def leg (σ : K →+* Cp p) (s t : ℝ) (x : α → 𝓞 K) : Ledger D.S p α :=
  branch D.frm σ (s • a.site t) x a.m (a.depth s t) + cash (-(s * t * a.bias K))

/-- The sum stamp. -/
abbrev mix (p : Nat.Primes) (s : ℝ) (x y : α → 𝓞 K) : Ledger D.S p α :=
  stamp D.S p (D.a.site (s • (a.site 1 + a.f))) (x+y)

/-- Show records. -/
def bundle (p : Nat.Primes) (s : ℝ) (x y : α → 𝓞 K) : Ledger D.S p α :=
  stamp D.S p (D.a.site (s • a.site 1)) x +
  stamp D.S p (D.a.site (s • a.site a.κ)) x +
  stamp D.S p (D.a.site (s • a.site 1)) y +
  a.mix D p s x y

variable (K)

/-- The ledger estimates. Rates can be chosen common across places.
Through the market horizon as in `Haze`.

`state` is arbitrary; we use only its tag availability.
-/
structure Rates (short long back fwd : ℝ) : Prop where
  sum : short + long + back + 2 * fwd ≤
    2 * runup a.u * a.quota K + 2 * a.loss
  coupled {α : Type} [Finite α] [Nonempty α] {p : Nat.Primes}
      (σ : K →+* Cp p) (_dvd : p.val ^ a.m ∣ a.side) {s} (_pos : 0 < s)
      (state : Clock → Ledger D.S p α)
      (x y : α → 𝓞 K) (_hx : Fits a.side x) (_hy : Fits a.wide y)
      (_paid : Paid D σ a.m a.cone a.zone state y) :
    blur state + haze (a.bundle D p s x y) ≤
      blur state + haze (a.leg D σ s a.κ x) + cash (s * short)
    ∧ blur state + haze (a.leg D σ s 1 x) + haze (a.mix D p s x y) ≤
      blur state + haze (a.bundle D p s x y) + cash (s * long)
  copies {α : Type} [Finite α] [Nonempty α] {p : Nat.Primes}
      (σ : K →+* Cp p) (_dvd : p.val ^ a.m ∣ a.side) {s} (_pos : 0 < s)
      (state : Clock → Ledger D.S p α)
      (y : α → 𝓞 K) (_hy : Fits a.wide y)
      (_paid : Paid D σ a.m a.cone a.zone state y) :
    blur state + haze (stamp D.S p (D.a.site (s • (a.site 1 - a.f))) y) ≤
      blur state + cash (s * back)
    ∧ blur state + haze (stamp D.S p (D.a.site ((s * runup a.u) • core)) y) ≤
      blur state + haze (stamp D.S p (D.a.site (s • a.site 1)) y) + cash (s * fwd)

end Slide

class SlideAPI : Prop where
  licit (a : Slide) : a.Valid → ∀ {s t}, 0 < s → 0 < t → Licit (a.depth s t)
  price {a : Slide} (_ha : a.Valid)
      {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
      (D : Deck) {p : Nat.Primes}
      (σ : K →+* Cp p) (_dvd : p.val ^ a.m ∣ a.side) (d : Day D.S p)
      {s t} (_pos : 0 < s) (_pos' : 0 < t) :
    cost d (a.leg D σ s t (OAI.NumberTheory.HeckeWeil.Tile.read : OAI.NumberTheory.HeckeWeil.Tile.Box K a.side → _) +
      stamp D.S p (D.a.site (s • harbor a.u)) id) = 0
  rates (a : Slide) (_ha : a.Valid)
      (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
      (D : Deck) :
    ∃ short long back fwd, a.Rates K D short long back fwd

end OAI.NumberTheory.BSD.RADCOM.CT
