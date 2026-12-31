module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Anchor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Ripple

/-!
# Two-sided plugging into quiet legs

Interface for plugging the cores (compare PRS V.E).

Attaching seams specified by a door pattern. The core metric stays
unchanged through a uniform spacetime collar over the inner aperture
r ≤ 3B; beyond r = 2.5B the physical Cauchy data for the two caps are
common (up to orientation), through annular surgery and out to the
static end (these seam data refer there to a horizontal slice, not
the bent outer bottoms). Through the static shelf we have uniform **spacetime**
agreement with an exact static model. Caps are taken here still with
bent bottoms; they include the null faces and poles. They vary
continuously through those faces. For labeled cores, on each wing the
entire cap depends only on the corresponding label. Dependence
on labeled cores respects smooth-topology convergence even of
difference quotients (`Ready.ripple`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G

set_option autoImplicit false

@[expose] public section
noncomputable section

open Attach.Door Filter Set
open scoped ContDiff Topology Matrix.Norms.Elementwise

section

variable {X : Type} [TopologicalSpace X]

/-- Seam data after repair. -/
structure FamilyADM (r : Raw X) (P : Pattern) (m R : ℝ)
    (f : Bool → X → Data) : Prop where
  upright (x) (z : V 4) : rad (sp z) ≤ 3 * P.B → z ∈ P.slab → (z ≠ 0 ∨ x ∈ r.regular) →
    P.UprightAt (r.g x z) z
  common (x y) : 2.5 * P.B ≤ rad y → f true x y = (f false x).flipK y
  exterior (b i j y) : 2.5 * P.B ≤ rad y → f b (r.label i) y = f b (r.label j) y
  static (b x) : (f b x).StaticEnd m (0.75 * R)
  pair (b i j) : i b = j b → f b (r.label i) = f b (r.label j)
  vac (b x) : (f b x).SmoothVac
  tends (b x y) : TendsCAt ∞ (𝓝 x) (f b) (f b x) y
  seam (b x y) : rad y ≤ 4 * P.B →
    f b x y = Coord.sliceData (seam P b (r.g x)) 0 y

/-- Continuous family of two quiet decks. -/
structure BoxSet (X : Type) where
  P : Pattern
  m : ℝ
  R : ℝ
  f : Bool → X → Data
  shell : Bool → X → CapWing

namespace BoxSet

/-- One wing's conditions. -/
structure Wing (r : Raw X) (P : Pattern) (m R : ℝ) (b : Bool)
    (d : X → Data) (s : X → CapWing) : Prop where
  past (x) : Quiet.Past ∞ m R (d x) (s x).c (s x).K (s x).v
  star (x) : Quiet.AxisStar R (s x).c (s x).K (s x).v
  pair (i j) : i b = j b → s (r.label i) = s (r.label j)
  compact : IsCompact {z : X × V 4 | z.2 ∈ (s z.1).K}
  vertex : Continuous fun x => (s x).v
  local_mem (x p) : p ∈ (s x).K → 0 < (s x).c.Ω p →
    ∀ᶠ z in 𝓝 x ×ˢ 𝓝 p, 0 ≤ z.2 0 → z.2 ∈ (s z.1).K
  metric (x p) : p ∈ (s x).K → ∀ᶠ z in 𝓝 (x, p),
    TendsCAt ∞ (𝓝 z.1) (fun y => (s y).c.g) (s z.1).c.g z.2
  scale (x p) : p ∈ (s x).K → ∀ᶠ z in 𝓝 (x, p),
    TendsCAt ∞ (𝓝 z.1) (fun y => (s y).c.Ω) (s z.1).c.Ω z.2
  match_in (y) : rad y ≤ 3 * P.B →
    ∀ᶠ p in 𝓝 (tx 0 y), ∀ x, (s x).c.g p = seam P b (r.g x) p ∧ (s x).c.Ω p = 1
  align (y) : R ≤ rad y → rad y ≤ 10 * R →
    ∀ᶠ p in 𝓝 (tx 0 y), ∀ x,
      (s x).c.g p = (Quiet.edge m R).g p ∧ (s x).c.Ω p = (Quiet.edge m R).Ω p
  exterior (i j : Pair) (y) : 2.5 * P.B ≤ rad y → rad y ≤ 10 * R →
    ∀ᶠ p in 𝓝 (tx 0 y),
      (s (r.label i)).c.g p = (s (r.label j)).c.g p ∧
      (s (r.label i)).c.Ω p = (s (r.label j)).c.Ω p
  divided (x p) : p ∈ (s x).K → ∀ᶠ z in 𝓝 (x, p),
    TendsCAt ∞ (𝓝 z.1) (fun y => (s y).c.d) (s z.1).c.d z.2
  vacuum (x p) : p ∈ (s x).K → ∀ᶠ z in 𝓝 (x, p), (s z.1).c.Vacuum ∞ z.2

/-- Uniformly matched chambers up to an aperture with room for lowering. -/
structure Ready (u : BoxSet X) (r : Raw X) (T : ℝ) : Prop where
  good : u.P.Good
  width : 10 * u.P.B ≤ T
  mass : 0 < u.m
  room : 4 * u.P.D < u.R
  adm : FamilyADM r u.P u.m u.R u.f
  wing (b : Bool) : Wing r u.P u.m u.R b (u.f b) (u.shell b)
  ripple (b) {ι} (a : Ripple ι) [a.l.NeBot] {h} : a.Start r T h →
    ∃ v, ∀ z ∈ (u.shell b (r.label a.root)).K,
      ∀ᶠ y in 𝓝 z, a.Shake (u.shell b ∘ r.label) v y

end BoxSet

end

open TopologicalSpace

/-- Construction of caps after a sufficiently close raw perturbation on a shell.
The order and shell margins are intentionally loose. -/
class DeckAPI : Prop where
  build {g} (anchor : Anchor g) :
    ∃ T s t ε : ℝ, 0 < s ∧ s < t ∧ t < T ∧ 0 < ε ∧
      ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] (r : Raw X),
        r.Ready T → r.Near g s t ε → ∃ u : BoxSet X, u.Ready r T

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G
