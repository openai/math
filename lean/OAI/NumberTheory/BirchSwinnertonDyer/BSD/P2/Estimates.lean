module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RamificationBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardImpl.ArchImpl


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory Set Real
open scoped ENNReal

namespace BSD.P2

open Guard Rx

variable {F : Level} {p q : Profile} {A : Pole}
variable {a b L S U Y δ C : ℝ}

/-- No pair with a positive pin. -/
lemma cost_zero_pin : ∀ {w : Place F},
    (∀ x : F.Time, 0 < p.down F x → ¬ 0 < A.down F (x.g • w)) →
    cost F w (ofSeam p) (ofX A) = 0 := by
  exact GuardImpl.cost_zero_pin

/-! ## Finite places -/

section Finite

variable {w : FPlace F} {m : ℕ}

/-- No opposite pair in one orbit. -/
lemma cost_fin_zero :
    (∀ x y, 0 < p.down F x → 0 < q.down F y → ¬ SameOrbit w x y) →
    cost F (.finite w) (ofSeam p) (ofSeam q) = 0 := by
  exact GuardImpl.cost_fin_zero

lemma cost_fin_zero_iff : 0 ≤ p → 0 ≤ q →
    (cost F (.finite w) (ofSeam p) (ofSeam q) = 0 ↔
      ∀ x y, 0 < p.down F x → 0 < q.down F y → ¬ SameOrbit w x y) := by
  exact GuardImpl.cost_fin_zero_iff

/-- With at most `m` contributing times per orbit (here via span),
wild interaction only up to `U`. Does not require that `U` dominate
the last break for the field. -/
lemma cost_fin_upper :
    p ⊓ q = 0 → 0 ≤ U → 0 ≤ Y →
    (∀ x : TimeAxis, x.R * (p+q) x ≤ Y) →
    (∀ x y, 0 < (p+q) x → 0 < (p+q) y → y.t - x.t < m * period w) →
    (∀ x y, 0 < p.down F x → 0 < q.down F y → x.t = y.t →
      ∀ u : ℝ, x.g⁻¹ * y.g ∈ w.upper ℚ u → u ≤ U) →
    cost F (.finite w) (ofSeam p) (ofSeam q) ≤
      ENNReal.ofReal (Y * (m + U) * period w) := by
  exact GuardImpl.cost_fin_upper

/-- A variant not needing a discrete count as input. -/
lemma cost_fin :
    p ⊓ q = 0 → 0 ≤ S → 0 ≤ Y →
    (∀ x : TimeAxis, x.R * (p+q) x ≤ Y) →
    (∀ x y, 0 < (p+q) x → 0 < (p+q) y → y.t - x.t ≤ S) →
    cost F (.finite w) (ofSeam p) (ofSeam q) ≤
      ENNReal.ofReal (Y * (S + (1 + w.breakBound ℚ) * period w)) := by
  exact GuardImpl.cost_fin

lemma cost_fin_zero_unram :
    p ⊓ q = 0 → w.inertiaOver ℚ = ⊥ →
    (∀ x y, 0 < (p+q) x → 0 < (p+q) y → y.t - x.t < period w) →
    cost F (.finite w) (ofSeam p) (ofSeam q) = 0 := by
  exact GuardImpl.cost_fin_zero_unram

lemma cost_fin_uniform : ∀ (F : Level), ∃ D : ℝ, 0 ≤ D ∧
    ∀ (w : FPlace F) (p q : Profile) (S Y : ℝ),
      p ⊓ q = 0 → 0 ≤ S → 0 ≤ Y →
      (∀ x : TimeAxis, x.R * (p+q) x ≤ Y) →
      (∀ x y, 0 < (p+q) x → 0 < (p+q) y → y.t - x.t ≤ S) →
      cost F (.finite w) (ofSeam p) (ofSeam q) ≤ ENNReal.ofReal (Y * (2*S + D)) ∧
      (max S D < period w → cost F (.finite w) (ofSeam p) (ofSeam q) = 0) := by
  exact GuardImpl.cost_fin_uniform

/-- Strictly earlier vs later input: with fixed place, spans and
raw-thickness bound, the endpoint dependence is only via an exponential
at the right endpoint of the earlier one. -/
lemma cost_fin_early : ∀ {d : ℝ},
    0 ≤ p → 0 ≤ q → 0 ≤ S → b < d → 0 ≤ C →
    (∀ x, p x ≤ C) → (∀ x, q x ≤ C) →
    (∀ x, 0 < p x → x.t ∈ Icc (b-S) b) →
    (∀ x, 0 < q x → x.t ∈ Icc d (d+S)) →
    cost F (.finite w) (ofSeam p) (ofSeam q) ≤
      ENNReal.ofReal (exp b * C * (2 * (S + period w))) := by
  exact GuardImpl.cost_fin_early

/-- Pin upper bound: label-pin radial term plus weighted orbit sum.
Formulated with arbitrary finite subsets so there is no compactness
or summability precondition. -/
lemma cost_fin_test_pin :
    0 ≤ p →
    (∀ x : F.Time, 0 < p.down F x → 0 < A.down F (x.g • Place.finite w) →
      ∀ s : Finset F.Time, (∀ y ∈ s, SameOrbit w x y) →
        x.R * A.down F (x.g • Place.finite w) +
          period w / index w * (∑ y ∈ s, y.R * p.down F y) ≤ C) →
    cost F (.finite w) (ofSeam p) (ofX A) ≤ ENNReal.ofReal C := by
  exact GuardImpl.cost_fin_test_pin

lemma cost_fin_orbit_pin :
    0 ≤ p → p.Compact →
    (∀ x : F.Time, 0 < p.down F x → 0 < A.down F (x.g • Place.finite w) →
      x.R * A.down F (x.g • Place.finite w) +
        period w / index w * (∑' y : orbit w x, (y : F.Time).R * p.down F y) ≤ C) →
    cost F (.finite w) (ofSeam p) (ofX A) ≤ ENNReal.ofReal C := by
  exact GuardImpl.cost_fin_orbit_pin

lemma cost_fin_unique_pin :
    (∀ x : F.Time, 0 < p.down F x → 0 < A.down F (x.g • Place.finite w) →
      ∀ y, SameOrbit w x y → 0 < p.down F y → x = y) →
    (∀ x : F.Time, 0 < p.down F x → 0 < A.down F (x.g • Place.finite w) →
      x.R * A.down F (x.g • Place.finite w) +
        period w / index w * (x.R * p.down F x) ≤ C) →
    cost F (.finite w) (ofSeam p) (ofX A) ≤ ENNReal.ofReal C := by
  exact GuardImpl.cost_fin_unique_pin

/-- Orbit bound in transposed coordinates. The label x naturally
links pin place v to target place w by `x.g • v = w`. The summation
is now over the right orbit at v. -/
lemma cost_fin_transpose_pin :
    0 ≤ p → p.Compact → p.AtLevel F →
    (∀ (v : FPlace F), 0 < A.down F (.finite v) →
      ∀ x : F.Time, x.g • v = w → 0 < p.down F x →
        x.R⁻¹ * A.down F (.finite v) +
          period v / index v * (∑' y : orbit v x, p.down F y) ≤ C) →
    cost F (.finite w) (ofSeam p.transpose) (ofX A) ≤ ENNReal.ofReal C := by
  exact GuardImpl.cost_fin_transpose_pin

/-- At most `m` times per orbit, upper bound `L` on R, pin depths ≤`S`. -/
lemma cost_fin_count_pin :
    0 ≤ L → 0 ≤ S → 0 ≤ Y →
    (∀ g : F.G, A.down F (g • Place.finite w) ≤ S) →
    (∀ x, 0 < p x → x.R ≤ L) →
    (∀ x : TimeAxis, x.R * p x ≤ Y) →
    (∀ x y, 0 < p x → 0 < p y → y.t - x.t < m * period w) →
    cost F (.finite w) (ofSeam p) (ofX A) ≤
      ENNReal.ofReal (L * S + Y * m * period w) := by
  exact GuardImpl.cost_fin_count_pin

/-- Raw thickness bounded along a half line. -/
lemma cost_fin_pin :
    0 ≤ L → 0 ≤ S → 0 ≤ C →
    (∀ g : F.G, A.down F (g • Place.finite w) ≤ S) →
    (∀ x, 0 < p x → x.R ≤ L) →
    (∀ x, p x ≤ C) →
    cost F (.finite w) (ofSeam p) (ofX A) ≤ ENNReal.ofReal (L * (S + 2*C*period w)) := by
  exact GuardImpl.cost_fin_pin

end Finite

/-! ## Archimedean places -/

section Arch

variable {w : IPlace F}

/-- No shared chart. -/
lemma cost_arch_zero :
    (∀ x y, 0 < p.down F x → 0 < q.down F y → x.g • w ≠ y.g • w) →
    cost F (.infinite w) (ofSeam p) (ofSeam q) = 0 := by
  exact GuardImpl.cost_arch_zero

/-- Opposites never in the same exact colour (testing at the given level). -/
lemma cost_arch_color :
    a ≤ b → 0 ≤ p → 0 ≤ q → 0 ≤ Y →
    (∀ x, 0 < (p+q) x → x.t ∈ Icc a b) →
    (∀ x : TimeAxis, x.R * (p+q) x ≤ Y) →
    (∀ x y, 0 < p.down F x → 0 < q.down F y → x.g ≠ y.g) →
    cost F (.infinite w) (ofSeam p) (ofSeam q) ≤ ENNReal.ofReal (Y * (b-a)) := by
  exact GuardImpl.cost_arch_color

/-- Time gap `δ` in each colour: logarithmic bound as gap shrinks (fixed span and Y). -/
lemma cost_arch_gap :
    a ≤ b → 0 < δ → 0 ≤ p → 0 ≤ q → 0 ≤ Y →
    (∀ x, 0 < (p+q) x → x.t ∈ Icc a b) →
    (∀ x : TimeAxis, x.R * (p+q) x ≤ Y) →
    (∀ x y, 0 < p x → 0 < q y → x.g = y.g → δ ≤ |x.t - y.t|) →
    cost F (.infinite w) (ofSeam p) (ofSeam q) ≤
      ENNReal.ofReal (Y * (b-a + log (1 + 2*(b-a)/δ))) := by
  exact GuardImpl.cost_arch_gap

lemma cost_arch_lip :
    p ⊓ q = 0 → 0 ≤ L → 0 ≤ C →
    (∀ x, 0 < (p+q) x → x.R ≤ L) →
    (∀ g s t, |p ⟨s,g⟩ - p ⟨t,g⟩| ≤ C * |s-t|) →
    (∀ g s t, |q ⟨s,g⟩ - q ⟨t,g⟩| ≤ C * |s-t|) →
    cost F (.infinite w) (ofSeam p) (ofSeam q) ≤ ENNReal.ofReal (L * (2*C)) := by
  exact GuardImpl.cost_arch_lip

lemma cost_arch_early : ∀ {d : ℝ},
    0 ≤ p → 0 ≤ q → 0 ≤ S → b+2 ≤ d → 0 ≤ C →
    (∀ x, p x ≤ C) → (∀ x, q x ≤ C) →
    (∀ x, 0 < p x → x.t ∈ Icc (b-S) b) →
    (∀ x, 0 < q x → x.t ∈ Icc d (d+S)) →
    cost F (.infinite w) (ofSeam p) (ofSeam q) ≤
      ENNReal.ofReal (exp b * C * (8*S)) := by
  exact GuardImpl.cost_arch_early

lemma cost_arch_pin :
    0 ≤ p → 0 ≤ L → 0 ≤ S → 0 ≤ C →
    (∀ g : F.G, A.down F (g • Place.infinite w) ≤ S) →
    (∀ x, 0 < p x → x.R ≤ L) →
    (∀ g s t, |p ⟨s,g⟩ - p ⟨t,g⟩| ≤ C * |s-t|) →
    cost F (.infinite w) (ofSeam p) (ofX A) ≤ ENNReal.ofReal (L * (S + 2*C)) := by
  exact GuardImpl.cost_arch_pin

/-- Integral test with a separator beyond the time support; no lower time
bound. Hypothesis only tested on actual interactions x. -/
lemma cost_arch_test_pin :
    0 ≤ p → (∀ x, 0 < p x → x.t ≤ b) →
    (∀ x : F.Time, 0 < p.down F x → 0 < A.down F (x.g • Place.infinite w) →
      ∃ T : ℝ, b < T ∧ exp T * A.down F (x.g • Place.infinite w) +
        ((∫ t, exp t * p.down F ⟨t,x.g⟩) + (∫ t, exp t * p.down F ⟨t,x.g * w.conjOver ℚ⟩))
          / 2 / (1 - exp (b-T)) ≤ C) →
    cost F (.infinite w) (ofSeam p) (ofX A) ≤ ENNReal.ofReal C := by
  exact GuardImpl.cost_arch_test_pin

lemma cost_arch_mass_pin : ∀ {T : ℝ},
    b < T → 0 ≤ p → p.AtLevel F →
    (∀ x, 0 < p x → x.t ≤ b) →
    (∀ g : F.G, A.down F (g • Place.infinite w) ≤ S) →
    cost F (.infinite w) (ofSeam p) (ofX A) ≤
      ENNReal.ofReal (exp T * S + F.degree * p.nu / 2 / (1 - exp (b-T))) := by
  exact GuardImpl.cost_arch_mass_pin

lemma cost_arch_span_pin : ∀ {T : ℝ},
    a ≤ b → b < T → 0 ≤ p → 0 ≤ Y →
    (∀ x, 0 < p x → x.t ∈ Icc a b) →
    (∀ x : TimeAxis, x.R * p x ≤ Y) →
    (∀ g : F.G, A.down F (g • Place.infinite w) ≤ S) →
    cost F (.infinite w) (ofSeam p) (ofX A) ≤
      ENNReal.ofReal (exp T * S + Y * (b-a) / (1 - exp (b-T))) := by
  exact GuardImpl.cost_arch_span_pin

end Arch

/-! ## Finiteness -/

/-- Arch gap case for compact seams. -/
lemma finiteCosts_gap :
    0 < δ → 0 ≤ p → 0 ≤ q → p.Compact → q.Compact →
    (∀ x y, 0 < p x → 0 < q y → x.g = y.g → δ ≤ |x.t - y.t|) →
    FiniteCosts F (ofSeam p) (ofSeam q) := by
  exact GuardImpl.finiteCosts_gap

/-- Compact seams, Lipschitz; allows pins. -/
lemma finiteCosts_lip : ∀ {P Q : Rx},
    P ⊓ Q = 0 → P.seam.Compact → Q.seam.Compact → 0 ≤ C →
    (∀ g s t, |P.seam ⟨s,g⟩ - P.seam ⟨t,g⟩| ≤ C * |s-t|) →
    (∀ g s t, |Q.seam ⟨s,g⟩ - Q.seam ⟨t,g⟩| ≤ C * |s-t|) →
    FiniteCosts F P Q := by
  exact GuardImpl.finiteCosts_lip

lemma finiteCosts_pin :
    0 ≤ p → (∀ x, 0 < p x → x.t ≤ b) →
    FiniteCosts F (ofSeam p) (ofX A) := by
  exact GuardImpl.finiteCosts_pin

end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
