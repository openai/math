module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Mer.Map
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.CR

/-!
# Toric fields in isothermal coordinates

Conveniences for the meridian chart of `T.Atlas` near the critical
equatorial circle (ADS `ttorus`). The `pull` operations extract
profiles in two variables; the Jacobian itself is always that of
the full spacetime chart.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Mer

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Matrix
open ZoomCalc AxK T

variable [Request] [Design] [Block]

abbrev ProfileM := KV 2 → KMat 4 4
abbrev ProfileV := KV 2 → KV 4

structure Patch (w : ℝ) (f : ProfileM) : Prop where
  lifts : LiftsOn f thin
  hol : ∀ x ∈ thin, Hol f (disc w x)
  symm : ∀ x ∈ thin, (f x).IsSymm
  rev : ∀ x ∈ thin, f (swap x) = switch (f x)

structure PatchV (w : ℝ) (f : ProfileV) : Prop where
  lifts : LiftsOn f thin
  hol : ∀ x ∈ thin, Hol f (disc w x)
  rev : ∀ x ∈ thin, f (swap x) = flipMat *ᵥ f x

/-- Support condition within the chart; off-chart input has no effect. -/
def Interior {E : Type} [Zero E] (f : KV 2 → E) : Prop :=
  ∃ r : K, Shadows r 0 ∧ ∀ x ∈ thin, f x ≠ 0 → ∀ i, |x i| ≤ r

/-- Metric (covariant). -/
def pullG (g : KFieldM) : ProfileM :=
  fun x => (jac x)ᵀ * g (point x) * jac x

/-- Gauge covector. -/
def pullH (v : KFieldV) : ProfileV :=
  fun x => (jac x)ᵀ *ᵥ v (point x)

/-- Contravariant tensor density. Uses **absolute** determinant. -/
def pullS (S : KFieldM) : ProfileM :=
  fun x => |(jac x).det| • ((jac x)⁻¹ * S (point x) * ((jac x)⁻¹)ᵀ)

/-! Inverse conversions, extended by zero outside the chart. -/

def injectG (f : ProfileM) : KFieldM :=
  tube.indicator fun y => ((jacAt y)⁻¹)ᵀ * f (project y) * (jacAt y)⁻¹

def injectH (f : ProfileV) : KFieldV :=
  tube.indicator fun y => ((jacAt y)⁻¹)ᵀ *ᵥ f (project y)

def injectS (f : ProfileM) : KFieldM :=
  tube.indicator fun y =>
    |(jacAt y).det|⁻¹ • (jacAt y * f (project y) * (jacAt y)ᵀ)

open Cal (D)

section
variable {E : Type} [Sub E] [SMul K E] [Prices E] [Arcs E] {n : ℕ}

/-- Jet prices (ordered parameters used later: a ≥ b ≥ c). -/
structure One (a b : ℝ) (f : KV n → E) (x : KV n) : Prop where
  bound : Price a (f x)
  der : ∀ i, Price b (D i f x)

structure Two (a b c : ℝ) (f : KV n → E) (x : KV n) : Prop extends One a b f x where
  der₂ : ∀ i j, Price c (D i (D j f) x)
end

/-- Truncated valuation equals q. -/
def Depth (x : KV 2) (q : ℝ) : Prop :=
  Price q x ∧ q ≤ hVal ∧ (Low q x ∨ q = hVal)

def ToricM (g : KFieldM) : Prop :=
  ∀ y ∈ tube, ToricAt g y

def ToricV (h : KFieldV) : Prop :=
  ∀ y ∈ tube, StationaryAt h y ∧ ∀ z, h (rot z y) = rotM z *ᵥ h y

structure LocalM (w : ℝ) (g : KFieldM) : Prop where
  toric : ToricM g
  lifts : LiftsOn g tube
  hol : ∀ y ∈ tube, Hol g (disc w y)
  symm : ∀ y ∈ tube, (g y).IsSymm
  rev : ∀ y ∈ tube, ReversibleAt g y

/-- Change-of-chart properties for a given profile type.
Profiles encode toric fields on the tube; prices through two
derivatives can be tested either way. The last property deals
with joint liftability for families indexed by an auxiliary
parameter. -/
structure Codec
    {E R : Type} [AddCommGroup E] [SMul K E] [Prices E] [Arcs E] [Reps E R]
    (get : (KV 4 → E) → KV 2 → E)
    (put : (KV 2 → E) → KV 4 → E)
    (toric : (KV 4 → E) → Prop) : Prop where
  round (f) : Set.EqOn (get (put f)) f thin
  back {g} : toric g → Set.EqOn (put (get g)) g tube
  bound {g} (hg : toric g) {y} (hy : y ∈ tube) {a : ℝ} :
    Price a (get g (project y)) ↔ Price a (g y)
  one {g} (hg : toric g) (h : ∀ y ∈ tube, HolAt g y)
      {y} (hy : y ∈ tube) {a b : ℝ} (hab : b ≤ a) :
    One a b (get g) (project y) ↔ One a b g y
  two {g} (hg : toric g) (h : ∀ y ∈ tube, HolAt g y)
      {y} (hy : y ∈ tube) {a b c : ℝ} (hab : b ≤ a) (hbc : c ≤ b) :
    Two a b c (get g) (project y) ↔ Two a b c g y
  put_lifts {P S : Type} [Reps P S] {U : Set P} {f : P → KV 2 → E} {r : K} :
    Shadows r 0 →
    (∀ t ∈ U, ∀ x ∈ thin, f t x ≠ 0 → ∀ i, |x i| ≤ r) →
    LiftsOn (Function.uncurry f) (U ×ˢ thin) →
    LiftsOn (Function.uncurry (put ∘ f)) (U ×ˢ Set.univ)

/-- Chart coding, and correspondence of chart depth with the elliptic
norm's regularized radius. At depth q, the price of that radius is
min(q,0.9*hVal); the difference in centers (Atlas.rad versus 3) has
no effect since it's smaller than the regularization scale. -/
class PatchTheory : Prop where
  codecG : Codec pullG injectG ToricM
  codecH : Codec pullH injectH ToricV
  codecS : Codec pullS injectS ToricM
  patchG {w f} : 0 ≤ w → LocalM w f → Patch w (pullG f)
  patchH {w f} : 0 ≤ w → KSourceV w f → PatchV w (pullH f)
  patchS {w f} : 0 ≤ w → KSourceM w f → Patch w (pullS f)
  sourceG {w f} : 0 ≤ w → Patch w f → Interior f → KSourceM w (injectG f)
  sourceH {w f} : 0 ≤ w → PatchV w f → Interior f → KSourceV w (injectH f)
  sourceS {w f} : 0 ≤ w → Patch w f → Interior f → KSourceM w (injectS f)
  cone_tube : cone ⊆ tube
  tube_belt : tube ⊆ kBelt
  tube_ann : tube ⊆ kSourceAnn
  interior {E : Type} [Zero E] {f : KV 2 → E} :
    (∀ x ∈ thin, f x ≠ 0 → High 0 x) → Interior f
  depth {x} : x ∈ thin → ∃ q ≥ (0:ℝ), Depth x q
  project_depth {y q} : y ∈ tube → Depth (project y) q →
    ExactPrice (10 * min q (0.9 * hVal)) (radius10 hZ y)
  project_cone {y} : y ∈ tube → (High 0 (project y) ↔ y ∈ cone)
  away {y} : y ∈ kBelt → y ∉ cone → ExactPrice 0 (radius10 hZ y)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Mer
