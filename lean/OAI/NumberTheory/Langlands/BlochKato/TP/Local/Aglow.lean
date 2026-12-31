module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Gleam.GleamCap
public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Step
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Stage
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Tack
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Spools.SpoolsWarp
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Badge

/-!
# Near comparison theorem interface

Actions on level slots use `.cycles 0`. Actions on rational sections
are written `((f).cycles 0).L p`. Width zero means twist `d = 0`
(i.e., baseline width, not a slot on the critical wall).
All leg intervals are left-open right-closed.

The `Aglow` laws isolate the three uses of the near comparison:
* FIN: joint horizontal matching and detection of nominal sections.
* Projection: divisibility bootstrap testing high detector bands.
* D1: PP push kill in joint leg quotients.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open Local Studio

namespace Aglow
open scoped LiftChain
open ENV
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {p : ℕ} [Fact p.Prime]
variable (S : Stage K)

local notation:max "warp" => S.spools.warp p
local notation:max "B" => S.bed
local notation:max "stage" m:arg => Warp.F (S.spools.warp p) m
local notation:max "time" x:arg => timer p (tack K x)
local notation:max "bill" x:arg y:arg t:arg => (seam x y t : Paint K)
local notation:max "sec" X:arg => DC.Hom.cycles X 0
local notation:max "toQ" f:arg => Tower.Hom.L (LiftChain.Hom.cycles f 0) p
local notation:max "span" => LinearMap.range

variable (g : Gleam p (S.spools.warp p) (tack K))

/-- Thickness of a seam on a rectangle of frequencies, x-units. -/
def Thick (E : Seam K) (h a b c d : ℝ) : Prop :=
  ∀ q ∈ Set.Ioc a b, ∀ q' ∈ Set.Ioc c d, ∀ z,
    z.1.toAdd = Real.log (q' / q) → h*q ≤ E z


/-- The nominal section is determined modulo any ample band, already to first order. -/
def Detect : Prop :=
  ∀ (x : ℕ) {ρ : ℝ}, 1 < ρ → ρ ≤ p →
  ∃ L : ℝ, 0 < L ∧ ∀ {a b}, L ≤ a → ρ*a ≤ b →
  ∀ w, toQ ((warp).slotCap [time x] ∅ 0) w ∈
    span (toQ (g.capOne x ∅ 0 (leg p a b))) → w = 0

/-- Horizontal matching on the overlap implies an underlying nominal section.
No ratio constraint between the centers of the two bands.
Use `detect` separately for uniqueness. -/
def Horizontal : Prop :=
  ∀ {x y : ℕ}, x ≠ y → ∀ {ρ : ℝ}, 1 < ρ → ρ ≤ p →
  ∃ L : ℝ, 0 < L ∧
    ∀ {a b c d}, L ≤ a → ρ*a ≤ b → b ≤ p*a → L ≤ c → ρ*c ≤ d → d ≤ p*c →
    ∀ {n : ℕ}, 0 < n → ∀ {E : Seam K}, 0 ≤ E → HasCompactSupport E →
    Thick E (2*n-1) a b c d →
    ∀ (hy : ∀ m, (stage m).CapSeen (time y) [time x] {bill x y E} 0)
      (i : ∀ m, (stage m).CapTo [time y] ∅ 0 [time x] {bill x y E} 0)
      (u v),
    toQ ((warp).capRes _ (Set.empty_subset _) _) u - toQ ((warp).capMap i) v ∈
      span (toQ (g.capOne x {bill x y E} 0 (leg p a b ^ n))) ⊔
      span (toQ (g.capAct y hy (leg p c d ^ n))) →
    ∃ w, u - toQ ((warp).slotCap [time x] ∅ 0) w ∈
        span (toQ (g.capOne x ∅ 0 (leg p a b ^ n))) ∧
      v - toQ ((warp).slotCap [time y] ∅ 0) w ∈
        span (toQ (g.capOne y ∅ 0 (leg p c d ^ n)))


/-- Projection context: rectangular twist with two variable widths.
The optional seam to `w` can pay even when the w-width is negative. -/
def Ground (x w : ℕ) (d : Paint K) (J : Set (Paint K)) : Prop :=
  d.2 = 0 ∧ (∀ i, i ≠ x → i ≠ w → (B).w d i = S.b i) ∧
  ((J = ∅ ∧ 0 ≤ (B).w d w) ∨
    ∃ E : Seam K, 0 ≤ E ∧ HasCompactSupport E ∧ J = {bill x w E})

/-- Hypothesis on one test band: divisibility after restriction and y-step. -/
def Glow (x y : ℕ) (d : Paint K) (J : Set (Paint K)) (n : ℕ)
    (a b c e r t : ℝ) (m : ℕ) (v : ((stage m).cap [time x] J d).cycles 0) : Prop :=
  ∃ H : Seam K, 0 ≤ H ∧ HasCompactSupport H ∧ Thick H (2*n) a b c e ∧
    ∃ hy : (stage m).CapSeen (time y) [time x] (insert (bill x y H) J) d,
    sec ((g.lit m y).capAct hy (leg p 0 t ^ n))
        (sec ((stage m).capRes _ (Set.subset_insert ..) d) v) ∈
      span (sec ((g.lit m x).capOne _ d (leg p 0 r ^ n)))

/-- Bootstrap divisibility using high bands and changing thick seams.
Importantly, the detector frequency threshold is independent of x,w widths. -/
def Projection : Prop :=
  ∀ {x y w : ℕ}, x ≠ y → x ≠ w → y ≠ w → ∀ {ρ : ℝ}, 1 < ρ → ρ ≤ p →
  ∃ L : ℝ, 0 < L ∧
    ∀ {d J}, Ground S x w d J →
    ∀ {n N : ℕ}, 0 < n →
    ∀ {f : ℕ → ℝ}, 0 < f 0 → (∀ i < N, f i ≤ f (i+1) ∧ f (i+1) ≤ p * f i) →
    ∀ {c r t}, L ≤ c → f N ≤ r → ρ*c ≤ t →
    ∃ k : ℕ, ∀ m v,
      v ∈ span (sec ((g.lit m x).capOne J d (leg p 0 (f 0) ^ n))) →
      (∀ i < N, Glow S g x y d J n (f i) (f (i+1)) c (ρ*c) r t m v) →
      (p^k) • v ∈ span (sec ((g.lit m x).capOne J d (leg p 0 (f N) ^ n)))


/-- Killing the image from a leaf slot after augmenting by a thick plateau.
Only a-bands bounded away from zero; y-band may run down to zero.
The tighter P support is `[l₀,h₀]`, inside `[l,h]`.
Quantify both endpoint twists and incidence (the standard PP lift). -/
def Plateau : Prop :=
  ∀ {x y : ℕ}, x ≠ y →
    ∀ {a b c}, 0 < a → a ≤ b → 0 ≤ c →
    ∀ {P F E : Seam K}, 0 ≤ P → 0 ≤ F → E = P + F →
    ∀ {l h t}, E.Sash l h t →
    ∀ {l₀ h₀}, l ≤ l₀ → l₀ ≤ h₀ → h₀ ≤ h →
      (∀ z, P z ≠ 0 → z.1.toAdd ∈ Set.Icc l₀ h₀) →
    ∀ {u v}, u < l₀ → h₀ < v → (∀ z, z.1.toAdd ∈ Set.Icc u v → b ≤ F z) →
    ∀ {d d₀ d₁ : Paint K}, d.2 = 0 → (∀ i, i ≠ x → i ≠ y → 0 ≤ (B).w d i) →
      d₀ = d + bill x y P → d₁ = d + bill x y E →
    ∃ k : ℕ, ∀ m
      (hy : (stage m).CapSeen (time y) [time x] {bill x y E} d₁)
      (j : (stage m).CapTo [time x] {bill x y P} d₀ [time x] {bill x y E} d₁)
      (w),
      p^k • sec j.map w ∈
        span (sec ((g.lit m x).capOne _ d₁ (leg p a b))) ⊔
        span (sec ((g.lit m y).capAct hy (leg p 0 c)))


end Aglow

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {p : ℕ} [Fact p.Prime]

structure Aglow (S : Stage K) (g : Gleam p (S.spools.warp p) (tack K)) : Prop where
  detect : Aglow.Detect S g
  horizontal : Aglow.Horizontal S g
  projection : Aglow.Projection S g
  plateau : Aglow.Plateau S g

end OAI.NumberTheory.Langlands.BlochKato.TP.Local
