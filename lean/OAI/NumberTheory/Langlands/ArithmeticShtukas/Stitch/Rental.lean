module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch.Housing
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch.Climate
public import OAI.NumberTheory.Langlands.Jordan

/-!
# Booth rental syntax
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch

set_option autoImplicit false

open DG _root_.CategoryTheory
open LatticeModifications Cache Sweep Detect Mountain
open Filter Topology MeasureTheory UpperHalfPlane

variable {W : Type} {Y : Dial}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] {μ : Measure G}
  [NormedAddCommGroup W] [NormedSpace ℝ W]

def Booth.Avgs (p : Climate G W) (b : Booth W (Jordan μ) Y) (Ω : Jordan μ) : Prop :=
  ∀ ω, ω ≤ Ω → 0 < μ.real ω → ∃ v, p.Average ω v ∧
    ∀ w, b.terms.avg ω w (v w)

variable [Probe.PricingAPI] {d : ℕ}

structure Eligible {X : Dial}
    (parcel : Parcel (Jordan μ) X Y) (badge : Rigging)
    (home : ℚ → Set X.C.Obj)
    (σ : Sonar d Y) (t : Mountain.Task (Jordan μ)) (y : ℚ) (ξ : ℝ)
    (s : Lotron d (Jordan μ) X Y) : Prop where
  S (ω) : ω ≤ t.mask → 0 < μ.real ω →
    s.S ω ∈ (parcel {t with mask := ω}).S t.label
  T : s.T ∈ (parcel t).T y

  taut : s.line.Taut σ badge home ξ
  y : s.line.y = y
  label : s.line.t = t.label
  rate : s.line.r = (parcel t).rate
  aperture : s.line.a = t.a
  rates (ω) : ω ≤ t.mask → 0 < μ.real ω →
    (parcel {t with mask := ω}).rate * μ.real ω = s.line.r * μ.real t.mask
  target (v) : IsoArrow (s.line.α.app v) (atV (s.T.cash t.mask) v)
  rocket (v) : IsoArrow
    ((tap d Y.C s.line.t).map (s.line.β v)) (atV ((s.S t.mask).cash t.mask) v)
  engine : parcel.Powered t badge.meter

structure Booth.Opens (b : Booth W (Jordan μ) Y)
    (σ : Sonar d Y) (t : Mountain.Task (Jordan μ)) (y : ℚ) (ξ : ℝ)
    (s : Lotron d (Jordan μ) b.cache Y) : Prop extends
    Eligible b.parcel b.badge b.house.home σ t y ξ s where
  domain (ω) : ω ≤ t.mask → 0 < μ.real ω → {t with mask := ω} ∈ b.terms.domain

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch
