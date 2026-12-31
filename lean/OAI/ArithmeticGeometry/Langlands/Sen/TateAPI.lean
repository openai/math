module

public import OAI.NumberTheory.Langlands.Cp.SenBasic
public import OAI.ArithmeticGeometry.Langlands.Sen.UnitLogDefs
public import OAI.ArithmeticGeometry.Langlands.Cyclo

/-!
# Tate's Cp cohomology

Statements about invariants (degree 0) and continuous cocycles (degree 1),
with all twists. We work over any open subgroup `H` of the absolute Galois
group; the fixed field inside the algebraic closure is
`IntermediateField.fixedField H`.
-/

@[expose] public noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Sen

open NumberTheory.Langlands

variable {p : ℕ} [Fact p.Prime]

/-- Cyclotomic logarithm cocycle. -/
def logCyclo (g : Gp p) : ℚ_[p] :=
  unitLog (cyclo ℚ_[p] p g)

/-- Tate's theorem, degree zero. -/
class TateH0 : Prop where
  invariant {p : ℕ} [Fact p.Prime] {H : Subgroup (Gp p)} (ho : IsOpen (H : Set (Gp p)))
    {x : Cp p} (hx : ∀ g : H, g • x = x) :
    ∃ y : IntermediateField.fixedField H, algebraMap _ (Cp p) y = x
  twist {p : ℕ} [Fact p.Prime] {H : Subgroup (Gp p)} (ho : IsOpen (H : Set (Gp p)))
    {n : ℤ} (hn : n ≠ 0) {x : Cp p}
    (hx : ∀ g : H, (cycloQ ℚ_[p] p g ^ n) • (g • x) = x) :
    x = 0

/-- Tate's theorem, degree one. -/
class TateH1 : Prop where
  untwisted {p : ℕ} [Fact p.Prime] {H : Subgroup (Gp p)} (ho : IsOpen (H : Set (Gp p)))
    {f : H → Cp p} (hc : Continuous f) (hf : ∀ g h, f (g * h) = f g + g • f h) :
    ∃ c x : Cp p, (∀ g : H, g • c = c) ∧ ∀ g, f g = logCyclo (g : Gp p) • c + (g • x - x)
  nontrivial {p : ℕ} [Fact p.Prime] {H : Subgroup (Gp p)} (ho : IsOpen (H : Set (Gp p))) :
    ¬ ∃ x : Cp p, ∀ g : H, g • x - x = algebraMap ℚ_[p] (Cp p) (logCyclo (g : Gp p))
  twist {p : ℕ} [Fact p.Prime] {H : Subgroup (Gp p)} (ho : IsOpen (H : Set (Gp p)))
    {n : ℤ} (hn : n ≠ 0) {f : H → Cp p} (hc : Continuous f)
    (hf : ∀ g h, f (g * h) = f g + (cycloQ ℚ_[p] p g ^ n) • (g • f h)) :
    ∃ x : Cp p, ∀ g, f g = (cycloQ ℚ_[p] p g ^ n) • (g • x) - x

end OAI.ArithmeticGeometry.Langlands.Sen
