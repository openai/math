module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Bronze.Spiral.Alloy
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Charter
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.PlusLaw.Opening

/-! # Reactor socket setup -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve

open LatticeModifications Emission Reservoir _root_.CategoryTheory
open scoped Water CloudYears
variable [WaterLaw] {K : Ac.{0}} [Tensor K] {ι : Type} {S : Theme ι}
  {A : ι → Cloud} [∀ i, QLinear (A i).C] {U : UFrame ι}

open UpperHalfPlane (I)
open Sweep Cache Mountain
variable [MintLaw] [DG.RoofLaw] [Probe.PricingAPI]
variable {M : Type} [GeneralizedBooleanAlgebra M]
variable {b : Bronze K S A U M}

namespace Bronze.Spiral

open Supply PIT DG Probe

variable (a : b.Spiral) (p : b.Socket)
include a p

lemma daysX : b.X.Days b.o.d :=
  ⟨_, _, (a.ready p).dx, fun w => (a.valid p w).gx⟩

lemma daysY : b.Y.Days b.o.d :=
  ⟨_, _, (a.ready p).dy, fun w => (a.valid p w).gy⟩

lemma charter (w) : b.o.Charter b.p b.s (a.grant w) a.τ :=
  let s := (a.offers p).permit w
  let l := (a.offers p).listed w
  ⟨s.ready, s.pos, s.rate, l.toReady, l.live, l.bountyX, l.bountyY⟩

lemma showing [CharterLaw] (w) : b.o.Showing (b.h w) (a.grant w) a.τ :=
  ((a.charter p w).hostel ((a.offers p).permit w).layout).showing
    ((a.offers p).released w).unlocked

lemma carries [PlusLaw] [Fanfare.EscortLaw] (w)
    {l} (h : b.o.Satellite (b.h w) a.τ l) : Fanfare.Carries (a.trolley w l) :=
  Fanfare.EscortLaw.carries (a.valid p w)
    ((PlusLaw.opens ((a.offers p).listed w) h.1 a.τ.mask).wrap.loud
      (((a.offers p).released w).unlocked.safe h))

-- Route through the width-independent shore: also much faster
-- for kernel reduction than comparing two satellite predicates directly.
omit p [RoofLaw] [PricingAPI] in
private lemma satellite_iff (w l) :
    b.o.Satellite (b.h w) a.τ l ↔
      (b.Y.shore.Ready l ∧ l.width = b.o.moon a.τ) := Iff.rfl

lemma alloy [U.CI] [CharterLaw] [PlusLaw] [Fanfare.EscortLaw]
    [Forge.DialLaw] [GammaWidthLaw] [FundingAPI] [ComparisonAPI]
    [Test.OperatorLaw] [Test.PianoLaw]
    (t : a.Temper) : Nonempty (a.Alloy p) := by
  obtain ⟨x⟩ := p.X.antenna (a.daysX p)
  obtain ⟨y⟩ := p.Y.antenna (a.daysY p)
  obtain ⟨l, h, e⟩ := b.o.exact_satellite _ (a.valid p a.w) a.τ
  exact ⟨⟨t, x, y, l, e, fun w => (a.satellite_iff w l).mpr
    ((a.satellite_iff a.w l).mp h), a.showing p, a.carries p _ h⟩⟩
