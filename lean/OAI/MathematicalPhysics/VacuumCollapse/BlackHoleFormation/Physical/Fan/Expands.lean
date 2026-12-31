module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Area.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Fan.Support
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceBasic

/-!
# Physical fan area-growth certificate

We isolate the final step of the fan argument. With a large family of rays enjoying
a *strict infinitesimal* area estimate on tangents compatible with the supports
(`Expands`), we obtain area growth on late Cauchy slices.

This certificate locally near infinity transfers isometrically (for VI §21),
and also absorbs algebraic metric scalings.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Fan

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching

open Set Filter MeasureTheory
open scoped Topology Matrix Matrix.Norms.Elementwise

abbrev Event := ℝ × Ang
abbrev Strip := ℝ × Label

/-- Tangencies at labels constrained by semiconcave supports of cost C. -/
def Tangent (C : ℝ) (l d : Label) : Prop :=
  d.1.1 = l.2 ⬝ᵥ d.1.2 ∧ d.2 ⬝ᵥ d.1.2 ≤ 2 * rem C d.1.2

/-- Pairwise support inequality on a label set. -/
def Compatible (C : ℝ) (K : Set Label) : Prop :=
  ∀ l ∈ K, ∀ m ∈ K, (m - l).1.1 ≤ cost C l.2 (m - l).1.2

variable {N : Mfd 4}

/-- Infinitesimal certificate for slice estimates. -/
def Steep (g : Lor N) (R : Strip → N) (C : ℝ) (A : Strip →L[ℝ] Ang)
    (p : Strip) : Prop :=
  ContinuousAt R p ∧
  ∃ D : Strip →L[ℝ] V 4,
    HasStrictFDerivAt (N.chart (R p) ∘ R) D p ∧
    g.causal (R p) (-D (1, 0)) ∧ D (1, 0) ≠ 0 ∧
    ∀ d : Strip, Tangent C p.2 d.2 → d.2 ≠ 0 →
      A d ⬝ᵥ A d < bil (g.mat (R p)) (D d) (D d)

/-- Large fan certificates. Labels in a compact set index half-open rays,
parametrized here toward depth zero, escaping to the future. Their realization
is steep enough to control a large readout in label space. -/
def Expands (g : Lor N) (U EH : Set N) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ n : ℝ,
    ∃ b > 0, ∃ K : Set Label, IsCompact K ∧
    ∃ C, Compatible C K ∧
    ∃ (A : Strip →L[ℝ] Ang) (out : Label → Ang), (∀ p, A p = out p.2) ∧
      ENNReal.ofReal n ≤ volume (out '' K) ∧
    ∃ R : Strip → N,
      (∀ p ∈ Ioc 0 b ×ˢ K, Steep (g.scale (r^2)) R C A p) ∧
      InjOn R (Ioc 0 b ×ˢ K) ∧
      MapsTo R (Ioc 0 b ×ˢ K) (U ∩ EH) ∧
      ∀ W ⊆ U, IsCompact W → ∀ᶠ y in 𝓝[>] (0 : ℝ), ∀ l ∈ K, R (y, l) ∉ W

class ExpandsAPI : Prop where
  large {N : Mfd 4} {g : Lor N} {U EH} :
    Expands g U EH → g.GoodOn U → IsOpen U → Area.MiddleLower g U EH
  scale {N : Mfd 4} {g : Lor N} {U EH} {r : ℝ} :
    Expands g U EH → 0 < r → Expands (g.scale (r^2)) U EH
  transfer {N N' : Mfd 4} {g : Lor N} {g' : Lor N'}
      {U EH S T U' EH' e k} :
    Expands g U EH → g.GoodOn U → IsOpen U → g.Cauchy U S →
    g.LocalIso g' k T U' e →
    let D := g.chronFuture U S ∩ EH
    D ⊆ T → InjOn e D → MapsTo e D EH' →
    (∀ K ⊆ U', IsCompact K → ∃ L ⊆ U, IsCompact L ∧ D ∩ e ⁻¹' K ⊆ L) →
    Expands g' U' EH'

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Fan
