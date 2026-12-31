module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch.Rental

/-!
# Booking prospects
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch

set_option autoImplicit false

open DG _root_.CategoryTheory LatticeModifications Cache Sweep Mountain
open Filter Topology MeasureTheory

/-- Erosion agenda of a booking counter. -/
structure Lunch (M : Type) where
  day : Mountain.Task M → ℝ → Prop
  slope : ℚ

variable {M : Type}

def Lunch.y (l : Lunch M) (τ : Mountain.Task M) : ℚ :=
  τ.label + l.slope * τ.a

/-- A prospectus: any licensed lot may claim these payments. The
licensing rule can encode construction from a moon choice, X-arm,
Y packet and tuner arm. -/
structure Spot (d : ℕ) (M : Type) (X Y : Dial) extends Lunch M where
  badge : Rigging
  parcel : Parcel M X Y
  home : ℚ → Set X.C.Obj
  license : Mountain.Task M → Sonar d Y → Lotron d M X Y → Prop

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] {μ : Measure G}

def Lunch.Dining (l : Lunch (Jordan μ)) : Prop :=
  ∀ q ε, 0 < ε → ∃ V ∈ 𝓝 (1:G), ∀ Ω : Jordan μ, (Ω:Set G) ⊆ V →
    0 < μ.real Ω → ∀ᶠ a in 𝓝[>] (0:ℚ), ∃ ξ ≤ ε, l.day ⟨a,q,Ω⟩ ξ

namespace Spot

variable {d : ℕ} {X Y : Dial} {W : Type}
  (z : Spot d (Jordan μ) X Y)

abbrev house (vx : W → X.C.Obj → ℝ) : House W X :=
  ⟨vx, z.home⟩

abbrev booth (vx : W → X.C.Obj → ℝ) (t : Terms (Jordan μ) W) : Booth W (Jordan μ) Y where
  cache := X
  house := z.house vx
  badge := z.badge
  parcel := z.parcel
  terms := t

variable [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- External reward system paying this desk's bookings. -/
structure Earnings (s : Climate G W) (k : Set W)
    (vx : W → X.C.Obj → ℝ) (vy : W → Y.C.Obj → ℝ)
    (t : Terms (Jordan μ) W) : Prop where
  meter : z.badge.meter.g ≤ t.grid.g
  ready : t.grid.ready (heights X)
  ok : ∀ w, w ∈ t.ok
  light : k ⊆ t.light
  cargo : Cargo z.parcel t vx vy
  domain {τ ξ} : z.day τ ξ → ∀ ω, ω ≤ τ.mask → 0 < μ.real ω →
    {τ with mask := ω} ∈ t.domain
  avg {τ ξ} : z.day τ ξ → ∀ ω, ω ≤ τ.mask → 0 < μ.real ω →
    ∃ v, s.Average ω v ∧ ∀ w, t.avg ω w (v w)
  fees (w) : Fair X (vx w)

variable [Probe.PricingAPI]

def Lit (s : Climate G W) (k : Set W)
    (vx : W → X.C.Obj → ℝ) (vy : W → Y.C.Obj → ℝ) : Prop :=
  z.Dining ∧ ∃ t,
    (∀ home, (z.booth vx t).OK k ⟨vy,home⟩) ∧
    ∀ {τ ξ}, z.day τ ξ →
      (z.booth vx t).Avgs s τ.mask ∧
      ∀ {σ o}, z.license τ σ o → (z.booth vx t).Opens σ τ (z.y τ) ξ o

def Safe : Prop :=
  z.badge.OK ∧
  ∀ {τ ξ}, z.day τ ξ → ∀ {σ o}, z.license τ σ o →
    Eligible z.parcel z.badge z.home σ τ (z.y τ) ξ o

theorem lit {s : Climate G W} {k : Set W} {vx vy} {t}
    (meal : z.Dining) (f : z.Safe) (e : z.Earnings s k vx vy t) :
    z.Lit s k vx vy := by
  refine ⟨meal,t, fun _ => ⟨f.1, e.meter, e.ready, e.fees, e.ok, fun h => e.light h, e.cargo⟩, ?_⟩
  intro τ ξ h
  exact ⟨e.avg h, fun l => ⟨f.2 h l, e.domain h⟩⟩

end Spot

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch
