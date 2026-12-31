module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.Pigment.Hue
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Swatch
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Rectangular.Screen
public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Echo
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.CadreRect

/-!
# Piecewise gauge estimates
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.Pigment

open Light

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
variable [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {D : Cadre K} (p : D.Pigment)

/-- Mask on disjoint paired cuts at or below active widths. -/
def Rectangle : Prop :=
  ∀ (M : ℕ) [NeZero M] {x y : ℕ}, x ≠ y →
    ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → Pole K) (b : κ → Pole K),
    (∀ i, 0 ≤ a i) → Pairwise (fun i j => a i ⊓ a j = 0) →
    (∀ i, 0 ≤ b i) → Pairwise (fun i j => b i ⊓ b j = 0) →
    ∀ d, Pole.width (∑ i, a i) ≤ boxWidth D.b d x →
    Pole.width (∑ i, b i) ≤ boxWidth D.b d y →
    ∀ {H r : ℝ}, 1 < H → 1 ≤ r →
    ∀ z : ι → κ → D.M (Coef.pair M), (∀ i j, z i j ∈ p.low M d r) →
    ∃ t ∈ D.X (Coef.pair M) d,
      (∀ i j, t - z i j ∈ D.X (Coef.pair M) (d - Finsupp.single x (a i)) ⊔
        D.X (Coef.pair M) (d - Finsupp.single y (b j))) ∧
      D.E.Force (1000 * boxVol D.b d / H) (fun g => g • t ∈ p.low M d ((100 * H)^3 * r))

variable (R : Rates K)

/-- Mask on tuples of seam pieces at one place and depth pair. -/
def Phantasm : Prop :=
  ∀ (M : ℕ) [NeZero M] {x y : ℕ}, x ≠ y →
    ∀ (v : Place ℚ) {a b : ℝ}, 0 ≤ a → 0 ≤ b →
    ∀ {σ : Type} [Finite σ] (e : σ → Echo K),
    (∀ j, (e j).Chamber R v) →
    (∀ j, MaxPlateau (e j).P v (4 * a) (4 * b)) →
    ∀ d, a ≤ boxWidth D.b d x → b ≤ boxWidth D.b d y →
    ∀ {H r : ℝ}, 1 < H → 1 ≤ r →
    ∀ z : (∀ j, (e j).I) → D.M (Coef.pair M), (∀ i, z i ∈ p.low M d r) →
    ∃ t ∈ D.X (Coef.pair M) d,
      (∀ i, t - z i ∈ ((D.rect (Coef.pair M)).film x y).block v
        (coin K v a) (coin K v b) d e i) ∧
      D.E.Force (1000 * boxVol D.b d / H) (fun g => g • t ∈ p.low M d ((100 * H)^3 * r))

structure Face : Prop where
  rectangle : p.Rectangle
  ghost : p.Phantasm R

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.Pigment
