module

public import OAI.NumberTheory.Langlands.Profile.Basic
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# Variational Jordan regularization: interface

A nonnegative lower semicontinuous cost on profiles admits Jordan recovery at
every finite-cost profile (within its mass range), provided it has a local
translated-submodularity property. Used for both unstabilized and stabilized heights,
in lieu of the quantile argument in stabilization:quantiles and
stabilization:relaxation.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Set Filter Function
open scoped Topology NNReal ENNReal

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

/-- Recovery of cost `h` at `f` by uniformly bounded Jordan profiles, with optional constraints. -/
def HasJordanRecovery (h : Profile G → ℝ≥0∞) (f : Profile G)
    (P : Profile G → Prop := fun _ ↦ True) : Prop :=
  ∃ (B : Profile G) (p : ℕ → Profile G), f ≤ B ∧ (∀ n, p n ≤ B) ∧ (∀ n, (p n).Jordan) ∧
    Tendsto p atTop (𝓝 f) ∧ Tendsto (fun n ↦ h (p n)) atTop (𝓝 (h f)) ∧ ∀ n, P (p n)

def JordanRecoverable (w : ℝ) (h : Profile G → ℝ≥0∞) : Prop :=
  ∀ f : Profile G, f.mass < w → h f ≠ ∞ → HasJordanRecovery h f

/-- Respecting a relation between labels in each time slice. -/
def LabelRespect (R : G → G → Prop) (f : Profile G) : Prop :=
  ∀ i j, R i j → ∀ t, f (t, i) = f (t, j)

/-- Sufficient (left-)translation and cost hypotheses for recovery.
`c` and `p` are scale factors for profiles and prices respectively. -/
structure RecoveryInput (w : ℝ) (h : Profile G → ℝ≥0∞)
    (c p : TimeGroup G → ℝ≥0) : Prop where
  lsc : LowerSemicontinuous h
  scale : Tendsto c (𝓝 1) (𝓝 1)
  price : Tendsto p (𝓝 1) (𝓝 1)
  submod : ∀ᶠ z : TimeGroup G in 𝓝 1, z.1.toAdd ≤ 0 →
    ∀ f g : Profile G, f.mass < w → (c z • f.left z ⊔ g).mass < w →
      h (c z • f.left z ⊔ g) + p z * h (f ⊓ (c z)⁻¹ • g.left z⁻¹) ≤
      p z * h f + h g

class RecoveryTheory : Prop where
  left {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [MeasurableSpace G] [BorelSpace G] [CompactSpace G] [SecondCountableTopology G]
      [T2Space G] {w : ℝ} {h : Profile G → ℝ≥0∞} {c p : TimeGroup G → ℝ≥0}
      (hi : RecoveryInput w h c p) : JordanRecoverable w h
  left_support {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [MeasurableSpace G] [BorelSpace G] [CompactSpace G] [SecondCountableTopology G]
      [T2Space G] {w : ℝ} {h : Profile G → ℝ≥0∞} {c p : TimeGroup G → ℝ≥0}
      (hi : RecoveryInput w h c p) {f : Profile G} (hw : f.mass < w)
      (hf : h f ≠ ∞) {U} (hU : IsOpen U) (hfU : tsupport f ⊆ U) :
      HasJordanRecovery h f (fun g ↦ tsupport g ⊆ U)
  left_labels {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [MeasurableSpace G] [BorelSpace G] [CompactSpace G] [SecondCountableTopology G]
      [T2Space G] {w : ℝ} {h : Profile G → ℝ≥0∞} {c p : TimeGroup G → ℝ≥0}
      (hi : RecoveryInput w h c p) {f : Profile G} (hw : f.mass < w)
      (hf : h f ≠ ∞) {R : G → G → Prop}
      (hR : ∀ᶠ k in 𝓝 (1 : G), ∀ i j, R i j → R (k * i) (k * j))
      (hRf : LabelRespect R f) :
      HasJordanRecovery h f (LabelRespect R)
  of_right_covariant {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [MeasurableSpace G] [BorelSpace G] [CompactSpace G] [SecondCountableTopology G]
      [T2Space G] {w : ℝ} {h : Profile G → ℝ≥0∞} {p : TimeGroup G → ℝ≥0}
      (hp : Tendsto p (𝓝 1) (𝓝 1))
      (hl : LowerSemicontinuous h)
      (hs : ∀ f g : Profile G, (f ⊔ g).mass < w → h (f ⊔ g) + h (f ⊓ g) ≤ h f + h g)
      (hc : ∀ f : Profile G, f.mass < w → ∀ z, h (f.right z) = p z * h f) :
      JordanRecoverable w h

end OAI.NumberTheory.Langlands.ArithmeticIntersections
