module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EarlySlab.GlobalROfLaunch
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLocalInduced

/-!
# The early slab, geometrically

The hypotheses here use the two cylinder coordinates. We work also
in a single chart even allowing a continuation beyond the horizon.
See `Patch`. Corresponds to the geometry in V R1–2.

Throughout this part, "through" the horizon (CH) means up to
and including it.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EarlySlab

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Topology Cyl

/-- Where we use the single coordinates. Cut strictly before .49. -/
def zone : Set (X 4) := {y | 0 ≤ y 0 ∧ t y < 0.49 ∧ rad y < 1.5}

/-- An inner core. -/
def core : Set (X 4) := {y | 0 ≤ y 0 ∧ rad y ≤ 0.45}

/-- Initial marking domain for pre / strip. -/
def disc : Set (X 3) := {x | len x < 0.46}

variable (E : EarlySlab)
abbrev aux : ST := ST.coord zone E.g orient

/-- Auxiliary geometry through CH on the whole zone. Larger than the strip. -/
def throughSet : Set (X 4) := {y ∈ zone | 0 ≤ E.gap y}

abbrev through : ST := ST.coord E.throughSet E.g orient

/-- Data induced at τ=0. -/
def data := induced (X.cons 0) (E.pair .inner)

/-- Early strip: the domain of the collapse patch, with its
null boundary included. -/
def stripSet : Set (X 4) := {y | 0 ≤ y 0 ∧ t y < 0.46 ∧ 0 ≤ E.gap y}

abbrev strip : ST := ST.coord E.stripSet E.g orient

def edge : Set (X 4) := {y | 0 ≤ y 0 ∧ t y < 0.46 ∧ E.gap y = 0}

/-- Local geometry; no infinite-time conditions. -/
structure Regular : Prop where
  good : GoodEarly 100 E.pair
  null : IsHorizon 100 .outer (E.pair .outer) (early .outer) E.horizon

/-- A point with the auxiliary metric geometry. -/
def UseAt (k : ℕ∞) (y : X 4) : Prop :=
  GoodEarly k E.pair ∧ y ∈ zone

/-- Exterior radial certificate consequence: a bounded positive gap
on the pre side which decreases exponentially along future paths. -/
def Shield : Prop :=
  ∃ c > (0 : ℝ), ∃ f : X 4 → ℝ,
    ∀ y ∈ slab (early .outer), 0 < Cyl.gap E.horizon y →
      CAt 1 f y ∧ f y ∈ Ioc 0 2 ∧
      ∀ v, Future (E.pair .outer y) dtCov v →
        fderiv ℝ f y v ≤ -c * f y * v 0

/-- Geometric input extracted from a tracking launch (including the
constant length scaling). -/
structure Sound (Λ : ℝ) (J : ℕ) : Prop extends E.Regular where
  shield : E.Shield
  vac : ∀ s, ∀ x ∈ slab (early s), Through E.horizon s x →
    ric (E.pair s) x = Λ • E.pair s x
  regular : ∀ s, ∀ x ∈ slab (early s), HAt J (E.pair s) x
  trace : ∀ (s : Side) (F : X 3 → X 4) (x : X 3),
    CAt ⊤ F x → (pullMetric F (E.pair s) x).PosDef →
    (∀ᶠ y in 𝓝 x, F y ∈ slab (early s)) →
    HAt J (E.pair s ∘ F) x ∧ ∀ i, HAt (J-1) (pd i (E.pair s) ∘ F) x

theorem domain_sub_strip : E.domain ⊆ E.stripSet :=
  fun _ h => ⟨h.1, h.2.1, h.2.2.le⟩

theorem edge_sub_strip : E.edge ⊆ E.stripSet :=
  fun _ h => ⟨h.1, h.2.1, h.2.2.ge⟩

theorem mem_domain {E : EarlySlab} {y : X 4} : y ∈ E.domain ↔ y ∈ E.stripSet ∧ y ∉ E.edge :=
  ⟨fun h => ⟨E.domain_sub_strip h, fun e => h.2.2.ne' e.2.2⟩,
   fun ⟨h, ne⟩ => ⟨h.1, h.2.1, h.2.2.lt_of_ne' (fun e => ne ⟨h.1, h.2.1, e⟩)⟩⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EarlySlab
