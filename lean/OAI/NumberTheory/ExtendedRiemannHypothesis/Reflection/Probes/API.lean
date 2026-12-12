module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Probes.Tariff
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Read.Cost

/-!
# Probe rules: specification

Version of Theorem `t:prules` for this proof. For any centered label tensor
(here passed as a View, center implicit) we get a tariff (probe costs and
depth; see `Tariff`) that can be compared to finite read costs and copy
prices.

We need this comparison only in two cases:

1. `t:prules` (3) for probing a vector (at common profiles).
2. `t:prules` (4) for a vector, shared depth bound, single shell and
   single target copy site.

The resulting contract is `Probes.Rulebook`.
-/

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes

open OAI.NumberTheory.Transcendence.Tensor MeasureTheory
open scoped RealInnerProductSpace

variable {q : ℕ} [Fact q.Prime] {E : Type} [Finite E]

/-- Probe calculus over the centered `T`, with reference price `J`. -/
structure Rules (J : ColdPrice (ZMod q)) (T : View Plane E)
    extends Tariff q T where
  /-- A vector read pays for any subordinate band of probes at a common
  profile, one per vector entry. -/
  compare {i : Type} [Finite i] (x : E → i → ZMod q) {f : PL}
    (hf : IsProbe f) (F : Profile) (h : ∀ P, f P ≤ F P) :
    cost (singleBand x f) ≤ J.readCost T x F
  /-- If probes `X` give depth `g` for all components of `x`, an exact copy
  costs at most the probe cost plus deficits of depth on one shell. -/
  complete {X} (hX : Good X)
    {i : Type} [Finite i] (x : E → i → ZMod q)
    {g : Plane → ℝ} (hg : Measurable g) (hg0 : ∀ P, 0 ≤ g P)
    (hd : ∀ a, (depth X).Has ((depth X).ι (fun e ↦ x e a)) g)
    (V : Plane) (ρ : PL) (hh : ρ.Homog) (hp : ∀ P, P ≠ 0 → 0 < ρ P) :
    J.center (T ⊔ View.copy V x) - J.center T ≤
      cost X + Nat.card i * ∫ P in ρ ⁻¹' Set.Icc 1 (q : ℝ), max (⟪V, P⟫ - g P) 0 ∂radial

/-- Probe rules required for resonance. -/
def Rulebook : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (J : ColdPrice (ZMod q)),
    ∀ (E : Type) [Finite E] [Nonempty E] (T : View Plane E), Nonempty (Rules J T)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
