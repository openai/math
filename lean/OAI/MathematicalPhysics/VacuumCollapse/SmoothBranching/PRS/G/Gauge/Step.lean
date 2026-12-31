module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Gauge.Enclosed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Cabinet.Steps

/-!
# Gauge construction for the PRS family

Steps towards literal cylinder coordinates (PRS VI.A.1). After preparing
the wing completions, we construct coordinates `L` mapping each to a standard
half-diamond, compatible at the horizontal seam and exact at the static end.
On the joined interior, the physical chart is then fixed once for all as a
slicing-preserving chart of the open diamond.

1. The `Clock` step sets up cylinder time. Compatibility around the seam
   and spatial infinity is an important part. At the same time we set up
   preliminary spatial coordinates: we chiefly need to be a local
   diffeomorphism passing the radial test.
2. Keeping the time, we improve coordinates near the vertex by a fiberwise
   Morse construction, for the remaining ranges by radial compression and
   expansion (Press).
3. The resulting local diffeomorphism gives global coordinates, by properness.
4. We write the physical metric in the interior chart (Weave) and give all
   fields in the closed cylinder gauge (Binder).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Gauge

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise
local notation "π" => Real.pi

open TopologicalSpace Cabinet CapWing

/-- Wing charts for a parameter family indexed by `X`. -/
abbrev Charts (X : Type) := Bool → X → V 4 → V 4

section

variable {X : Type} (a : Car X) (L : Charts X)

/-- Agreement through the horizontal seam, via reversing physical isometries. -/
structure Sync : Prop where
  core (b) : ∀ᶠ p in 𝓝 0, ∀ x, L b x p = stamp a.m⁻¹ true p
  flip (x y) : y ≠ 0 →
    ∃ f : V 4 → V 4, ContinuousAt f (base a.R y) ∧ f (base a.R y) = base a.R y ∧
      ∀ᶠ p in 𝓝 (base a.R y), DifferentiableAt ℝ f p ∧
        (a.cap true x).c.physical p = Coord.pullback f (a.cap false x).c.physical p ∧
        L false x (f p) = orient false (L true x p)

/-- On the face, ask that the derivative radially out, at fixed cylinder
time, is transverse. Gives flexibility to finish the coordinates. -/
def Radial (Ω : V 4 → ℝ) (g : V 4 → V 4) (p : V 4) : Prop :=
  ∀ h, fderiv ℝ g p h = tx 0 (sp (g p)) → fderiv ℝ Ω p h < 0

/-- The image point fits in the half-diamond at the right stratum. -/
def Fits (Ω : V 4 → ℝ) (p q : V 4) : Prop :=
  q ∈ half ∧ (q 0 + rad (sp q) = π ↔ Ω p = 0)

variable [TopologicalSpace X]

/-- Clock step: fix the time and the seam and end conventions. We have
a local diffeomorphism, with image condition already at low times. -/
structure Sketch : Prop extends Sync a L where
  smooth (b x p) : p ∈ (a.cap b x).area a.R → Through (L b) x p
  inj (b x p) : p ∈ (a.cap b x).area a.R → Function.Injective (fderiv ℝ (L b x) p)
  temporal (b x p) : p ∈ (a.cap b x).area a.R → Sliced ((a.cap b x).c.g p) →
    ∀ v, (Cone.ofSlice ((a.cap b x).c.g p)).causal v → v ≠ 0 →
      0 < fderiv ℝ (L b x) p v 0
  speed (b x p) : p ∈ (a.cap b x).area a.R →
    0 < fderiv ℝ (L b x) p (tx 1 0) 0
  radial (b x p) : p ∈ (a.cap b x).face a.R → p ≠ (a.cap b x).v →
    Radial (a.cap b x).c.Ω (L b x) p
  time (b x p) : p ∈ (a.cap b x).area a.R →
    L b x p 0 ∈ Icc 0 π ∧
    (L b x p 0 = 0 ↔ depth a.R p = 0) ∧
    (L b x p 0 = π ↔ p = (a.cap b x).v)
  seam : ∃ f : V 3 → V 3, (∀ y, f y = 0 → y = 0) ∧
    ∀ b x y, L b x (base a.R y) = tx 0 (f y)
  low : ∃ ε > 0, ∀ b x p, p ∈ (a.cap b x).area a.R → L b x p 0 < ε →
    Fits (a.cap b x).c.Ω p (L b x p)
  small (ε : ℝ) : 0 < ε → ∃ M, ∀ b x p, p ∈ (a.cap b x).area a.R → M ≤ rad (sp p) →
    L b x p 0 < ε ∧ π - ε < rad (sp (L b x p))
  tail : ∃ M, ∀ b x p, p ∈ (a.cap b x).area a.R → M ≤ rad (sp p) →
    EndChart a.R p (L b x p) ∧ ∀ i, L b x =ᶠ[𝓝 p] L b i

/-- Initial vertex chart. -/
def linear (v p : V 4) : V 4 :=
  tx (π * (p 0 + 4) / (v 0 + 4)) (sp p - sp v)

/-- Linear near vertices. -/
def Straight : Prop :=
  ∀ b x, ∀ᶠ z in 𝓝 (x, (a.cap b x).v), L b z.1 z.2 = linear (a.cap b z.1).v z.2

/-- Model for scale zero near the vertex. -/
def square (q : V 4) := (π - q 0)^2 - (sp q ⬝ᵥ sp q)

/-- Image and scale conditions at high times. -/
structure Pointed : Prop where
  high : ∃ ε > 0, ∀ b x p, p ∈ (a.cap b x).area a.R → π - ε < L b x p 0 →
    Fits (a.cap b x).c.Ω p (L b x p)
  ratio (b x) :
    ∃ h : X → V 4 → ℝ, Through h x (a.cap b x).v ∧ 0 < h x (a.cap b x).v ∧
      ∀ᶠ z in 𝓝 (x, (a.cap b x).v),
        square (L b z.1 z.2) = h z.1 z.2 * (a.cap b z.1).c.Ω z.2

/-- Image condition on the whole wing. -/
def Full : Prop :=
  ∀ b x p, p ∈ (a.cap b x).area a.R → Fits (a.cap b x).c.Ω p (L b x p)

variable (I : Charts X) (F : V 4 → V 4)

/-- Global diffeomorphisms through, and choice of interior chart. -/
structure Roll : Prop where
  sketch : Sketch a L
  pointed : Pointed a L
  full : Full a L
  bij (b x) : BijOn (L b x) ((a.cap b x).area a.R) half
  smooth (b x q) : q ∈ half → Through (I b) x q
  left (b x p) : p ∈ (a.cap b x).area a.R →
    ∀ᶠ z in 𝓝 (x, p), I b z.1 (L b z.1 z.2) = z.2
  right (b x q) : q ∈ half →
    ∀ᶠ z in 𝓝 (x, q), L b z.1 (I b z.1 z.2) = z.2
  det (b x q) : q ∈ half → (jacmat (I b x) q).det ≠ 0
  tail : ∃ ε > 0, ∀ q ∈ half, π - ε < rad (sp q) → ∀ b x,
    I b x q ∈ wedge a.R ∧ EndChart a.R (I b x q) q ∧
      ∀ i, I b x =ᶠ[𝓝 q] I b i
  chart : OpenChart F
  seam (b x y) : L b x (base a.R y) = F (tx 0 y)

end

/-! ### Steps -/

class ClockAPI : Prop where
  build {X : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
      {a : Car X} {r : Raw X} {T} :
    r.Ready T → Prepared a r → ∃ L, Sketch a L ∧ Straight a L

class MorseAPI : Prop where
  build {X : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
      {a : Car X} {r : Raw X} {T} {L} :
    r.Ready T → Prepared a r → Sketch a L → Straight a L →
      ∃ L', Sketch a L' ∧ Pointed a L'

class PressAPI : Prop where
  build {X : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
      {a : Car X} {r : Raw X} {T} {L} :
    r.Ready T → Prepared a r → Sketch a L → Pointed a L →
      ∃ L', Sketch a L' ∧ Pointed a L' ∧ Full a L'

class GlobalAPI : Prop where
  build {X : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
      {a : Car X} {r : Raw X} {T} {L} :
    r.Ready T → Prepared a r → Sketch a L → Pointed a L → Full a L →
      ∃ I F, Roll a L I F

class WeaveAPI : Prop where
  build {X : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
      {a : Car X} {r : Raw X} {T} {L I F} :
    r.Ready T → Prepared a r → Roll a L I F →
      ∃ t : Thread X, t.Ready a r ∧ (∀ b x, t.psi b x = I b x ∘ F)

class BinderAPI : Prop where
  build {X : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
      {a : Car X} {r : Raw X} {T} {L I F} {t : Thread X} :
    r.Ready T → Prepared a r → Roll a L I F →
      t.Ready a r → (∀ b x, t.psi b x = I b x ∘ F) →
        Enclosed a.R r.regular t.g a.cap t.psi

class GaugeAPI : Prop where
  build {X : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
      {a : Car X} {r : Raw X} {T} :
    r.Ready T → Prepared a r →
      ∃ t : Thread X, t.Ready a r ∧ Enclosed a.R r.regular t.g a.cap t.psi

theorem makeGaugeAPI [ClockAPI] [MorseAPI] [PressAPI] [GlobalAPI]
    [WeaveAPI] [BinderAPI] : GaugeAPI where
  build hr ha := by
    obtain ⟨_, s, c⟩ := ClockAPI.build hr ha
    obtain ⟨_, s, c⟩ := MorseAPI.build hr ha s c
    obtain ⟨_, s, c, d⟩ := PressAPI.build hr ha s c
    obtain ⟨_, _, u⟩ := GlobalAPI.build hr ha s c d
    obtain ⟨t, ht, e⟩ := WeaveAPI.build hr ha u
    exact ⟨t, ht, BinderAPI.build hr ha u ht e⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.G.Gauge.makeGaugeAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Gauge
