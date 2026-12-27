module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Appendix.Costs


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Appendix

open CategoryTheory BSDSpec Laurent Filter MeasureTheory
open scoped ENNReal Topology

open Disk Exact

/-! ## Constants -/

namespace Wedge

/-- Allowed exponent and disk shape. -/
structure Shape (α ρ : ℝ) : Prop where
  half : 1/2 ≤ α
  pos : 0 < ρ
  lt : ρ < 1
  angle : α * Real.arcsin ρ < Real.pi/2

structure Constants where
  c : ℝ
  C : ℝ
  c_pos : 0 < c
  C_pos : 0 < C
  powerC : ℝ → ℝ

end Wedge

open Wedge

/-- Universal constants. -/
structure SectorConstants where
  wedge : ∀ {α ρ : ℝ}, Shape α ρ → Constants
  propagation : ℝ
  pos : 0 < propagation

/-! ## Decay from a sector -/

variable {P : Plaza} {L : Alphabet P} {B : Board L ℂ}

namespace Wedge

/-- Weighted tail integral. -/
def tail (α : ℝ) (g : ℝ → ℝ≥0∞) (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Set.Ici r, ENNReal.ofReal (t ^ (α-1)) * g t

variable {I : Type} {X : I → B.C}
    (a : ∀ i, Entry (X i) (X i))

/-- Sum of ω. -/
def weight (z : ℂ) : ℝ≥0∞ := ∑' i, sizeAt ((a i).val z) 0

/-- Sum of absolute log determinants. -/
def V (z : ℂ) : ℝ≥0∞ := ∑' i, (determinant (a i) z).abs

/-- Area average of V. -/
def avg (ρ H : ℝ) : ℝ≥0∞ :=
  let ball := Metric.closedBall (H : ℂ) (ρ * H)
  ∫⁻ z, V a z ∂((volume ball)⁻¹ • volume.restrict ball)

structure Sector (α : ℝ) (g : ℝ → ℝ≥0∞) : Prop where
  expanded (i : I) : Expanded (a i) Set.univ
  growth : ∃ n : ℕ, ∀ z : ℂ, weight a z ≤ ENNReal.ofReal ((2 + ‖z‖)^n)
  half : 1/2 ≤ α
  measurable : Measurable g
  decreasing : AntitoneOn g (Set.Ioi 0)
  integrable : tail α g 1 < ∞
  bound (z : ℂ) : 0 < ‖z‖ → |z.arg| < Real.pi / (2*α) → weight a z ≤ g ‖z‖

variable (K : SectorConstants)

structure Estimates (α : ℝ) (g : ℝ → ℝ≥0∞) (μ : I → Measure ℂ)
    (ρ : ℝ) (h : Shape α ρ) : Prop where
  estimate (H : ℝ) : 0 < H →
    avg a ρ H ≤ ENNReal.ofReal ((K.wedge h).C * H ^ (-α)) * tail α g ((K.wedge h).c * H)
  decay : Tendsto (fun H => ENNReal.ofReal (H ^ α) * avg a ρ H) atTop (𝓝 0)
  power (H q M : ℝ) : 0 < H → α < q → 0 ≤ M →
    (∀ r : ℝ, (K.wedge h).c * H ≤ r → g r ≤ ENNReal.ofReal (M * r ^ (-q))) →
    avg a ρ H ≤ ENNReal.ofReal ((K.wedge h).powerC q * M * H ^ (-q))
  propagate (H : ℝ) : 0 < H →
    (∫⁻ z in Metric.closedBall 0 H, V a z) / ENNReal.ofReal (H^2) +
      ∑' i, μ i (Metric.closedBall 0 H) ≤
    ENNReal.ofReal K.propagation * (avg a ρ H + ⨆ z : ℂ, ⨆ (_ : ‖z‖ < 6*H), weight a z)

structure Output (α : ℝ) (g : ℝ → ℝ≥0∞) (μ : I → Measure ℂ) : Prop where
  perturbs (i : I) (z : ℂ) : Perturbs ((a i).plusId.val z)
  riesz (i : I) : Riesz (determinant (a i)) Set.univ (μ i)
  polar : CopolarOn (fun z => V a z < ∞) Set.univ
  subseries (p : Set I) :
    ∃ u : ℂ → EReal, Subharmonic u ∧
      ∀ z, HasSum (fun i : p => determinant (a i) z) (u z)
  measurable : Measurable (V a)
  local_area (s : Set ℂ) : IsCompact s → (∫⁻ z in s, V a z) < ∞
  integral_growth : ∃ n : ℕ, ∀ r : ℝ, 0 ≤ r →
    (∫⁻ z in Metric.closedBall 0 r, V a z) ≤ ENNReal.ofReal ((2+r)^n)
  mass_growth : ∃ n : ℕ, ∀ r : ℝ, 0 ≤ r →
    ∑' i, μ i (Metric.closedBall 0 r) ≤ ENNReal.ofReal ((2+r)^n)
  shape (ρ : ℝ) (h : Shape α ρ) : Estimates a K α g μ ρ h
  product (p : Set I) (z : ℂ) : V a z < ∞ →
    ∃ F, IsDiag (fun i : p => (a i).plusId.val z) F ∧ IsIso F

end Wedge

/-! ## Entire change of coordinates -/

namespace Entire

variable {X : B.C} (a : Entry X X)

/-- Eventual linear bound on ω. -/
def Slope (C : ℝ) : Prop :=
  ∀ᶠ z in comap norm atTop, sizeAt (a.val z) 0 ≤ ENNReal.ofReal (C * ‖z‖)

def Sublinear : Prop :=
  ∀ ε : ℝ, 0 < ε → Slope a ε

/-- Affine or constant under growth. In particular, in the constant case,
if unitriangular at zero and supported at one:
combine with unitriangular and comparison rules for vanishing. -/
structure Rule : Prop where
  perturbs (z : ℂ) : Perturbs (a.plusId.val z)
  affine (C : ℝ) : 0 ≤ C → Slope a C →
    ∃ l : ℂ →ₗ[ℝ] ℝ, ∀ z, (determinant a z).toReal = (determinant a 0).toReal + l z
  const : Sublinear a → ∀ z, determinant a z = determinant a 0
  sufficient (n : ℕ) :
    (∀ z : ℂ, ∀ t : ℝ, 0 ≤ t →
      B.cost (a.val z) (-t) ≤ ENNReal.ofReal ((2 + (Real.log (1+‖z‖) + t))^n)) →
    Sublinear a

end Entire

/-! ## Sector results -/

variable (S : Spray B)

structure SectorRules (K : SectorConstants) : Prop where
  output {I : Type} [Countable I] {X : I → B.C} (a : ∀ i, Entry (X i) (X i))
      (α : ℝ) (g : ℝ → ℝ≥0∞) :
    Wedge.Sector a α g → ∃ μ, Output a K α g μ
  entire {X : B.C} (a b : Entry X X) [∀ z, IsIso (a.plusId.val z)] :
    Expanded a Set.univ → Expanded b Set.univ →
    (∀ z, b.plusId.val z = inv (a.plusId.val z)) → Entire.Rule a
  disk (F : Family S.C) :
    (∀ d : Closed, 0 < d.r → Formal F d) → Good F.a → Good F.b → Good F.c → Good F.k →
    (∀ j, Expanded (F.k j) Set.univ) ∧
    ((∀ s : Set ℂ, IsCompact s → (∫⁻ z in s, V F.k z) < ∞) →
      ∃ μ : Mass, Curvature F.rows.Φ μ ∧
        (∀ i d, Plain F (S.germ i) d (μ.val d.set)) ∧
        (∀ d U g, Substitution d U g →
          Counts d U g μ ∧ ∀ i, Pulled F (S.germ i) d U g (μ.integral (countZeros g d))) ∧
        Values F μ)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Appendix
