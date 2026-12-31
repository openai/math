module

public import OAI.NumberTheory.Langlands.FiniteRS.Gamma
public import OAI.NumberTheory.Langlands.FiniteRS.Usc
public import OAI.NumberTheory.Langlands.FiniteRS.Rational
public import OAI.NumberTheory.Langlands.Conjugate
public import OAI.NumberTheory.Langlands.MerUnits.Exponent
public import OAI.NumberTheory.Langlands.RS.IntegralFE
public import OAI.NumberTheory.Langlands.LocalChar.Gamma

/-!
# Nonarchimedean Rankin–Selberg API

Assume `[FiniteRS.Theory]`. Main fields:
* `Theory.balanced`: FE and convergence, equal or adjacent ranks
* `Theory.pivot`: also unequal ranks
* `Factors` (via instance): gamma properties
* `Roots` (via instance): USC inverse roots
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FiniteRS

open Langlands

open Langlands.BZ _root_.MeasureTheory Filter

section
variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

/-- Gamma including central sign, for use in integral FE. -/
abbrev signedGamma (ψ : AddCharacter K) (π τ : Irr K) : MerUnits :=
  MerUnits.const (τ.central (-1) ^ (π.rank - 1)) * pairGamma ψ π τ

section
variable [MeasurableSpace K] [BorelSpace K]

/-- Results for a fixed pair and additive character in the balanced ranks. -/
structure BalancedFE (b : RS.Balanced) (ψ : AddCharacter K) (π τ : Irr K)
    {m : ℕ} (hπ : π.rank = b.rank m) (hτ : τ.rank = m) (μ : Measure (MGL m K)) : Prop where
  fe {W W' Φ} :
    W ∈ Whittaker ψ (π.repAt hπ) → W' ∈ Whittaker ψ⁻¹ (τ.repAt hτ) → IsLocalSB Φ →
    RS.HasFE b μ W W' Φ (ψ.fourierVec Φ) (signedGamma ψ π τ).val

  test : ∃ W ∈ Whittaker ψ (π.repAt hπ),
    ∃ W' ∈ Whittaker ψ⁻¹ (τ.repAt hτ),
    ∃ Φ, IsLocalSB Φ ∧ RS.IsIntegral b μ W W' Φ 1
  value {W W' Φ I} (hW : W ∈ Whittaker ψ (π.repAt hπ))
    (hW' : W' ∈ Whittaker ψ⁻¹ (τ.repAt hτ)) (hΦ : IsLocalSB Φ)
    (hI : RS.IsIntegral b μ W W' Φ I) {B C : ℝ} (hB : ∀ x ∈ π.blocks, -B ≤ x.exp)
    (hC : ∀ x ∈ τ.blocks, -C ≤ x.exp) {s : ℂ} (hs : B + C < s.re) :
    Integrable (RS.bFn b W W' Φ s) μ ∧ I ∈ Mer.Reg s ∧ I s = RS.bIntegral b μ W W' Φ s
  value_cusp (hb : b = .adj) (hc : Cuspidal π.rep) {W W' Φ I}
    (hW : W ∈ Whittaker ψ (π.repAt hπ)) (hW' : W' ∈ Whittaker ψ⁻¹ (τ.repAt hτ))
    (hI : RS.IsIntegral b μ W W' Φ I) (s : ℂ) :
    Integrable (RS.bFn b W W' Φ s) μ ∧ I ∈ Mer.Reg s ∧ I s = RS.bIntegral b μ W W' Φ s
  value_cusp_zero (hc : Cuspidal π.rep) {W W' Φ I}
    (hW : W ∈ Whittaker ψ (π.repAt hπ)) (hW' : W' ∈ Whittaker ψ⁻¹ (τ.repAt hτ))
    (hΦ : IsLocalSB Φ) (hz : Φ 0 = 0) (hI : RS.IsIntegral b μ W W' Φ I) (s : ℂ) :
    Integrable (RS.bFn b W W' Φ s) μ ∧ I ∈ Mer.Reg s ∧ I s = RS.bIntegral b μ W W' Φ s

/-- Results for fixed pivot tests. -/
structure PivotResults (ψ : AddCharacter K) (π τ : Irr K)
    {m d : ℕ} (μ : Measure (MGL m K))
    (W : MGL (m+d) K → ℂ) (W' : MGL m K → ℂ) (Φ : (Fin m → K) → ℂ) : Prop where
  primal_right : ∀ᶠ s in rightHalf, Value μ (primal W W' Φ) (primalZ μ W W' Φ) s
  dual_left : ∀ᶠ s in leftHalf,
    Value (dualMeasure ψ μ d) (dual W W' Φ) (dualZ ψ μ W W' Φ) s
  primal_rational : primalZ μ W W' Φ ∈ rational (resCard K)
  dual_rational : dualZ ψ μ W W' Φ ∈ rational (resCard K)
  primal_cusp (hd : 0 < d) (hc : Cuspidal π.rep) (s : ℂ) :
    Value μ (primal W W' Φ) (primalZ μ W W' Φ) s
  dual_cusp (hd : 0 < d) (hc : Cuspidal π.rep) (s : ℂ) :
    Value (dualMeasure ψ μ d) (dual W W' Φ) (dualZ ψ μ W W' Φ) s
  fe : dualZ ψ μ W W' (ψ.fourierVec Φ) = (signedGamma ψ π τ).val * primalZ μ W W' Φ

/-- Results in pivot form. -/
structure PivotFE (ψ : AddCharacter K) (π τ : Irr K)
    {m d : ℕ} (hπ : π.rank = m+d) (hτ : τ.rank = m) (μ : Measure (MGL m K)) : Prop where
  results {W W' Φ} :
    W ∈ Whittaker ψ (π.repAt hπ) → W' ∈ Whittaker ψ⁻¹ (τ.repAt hτ) → IsLocalSB Φ →
    PivotResults ψ π τ μ W W' Φ
  test : ∃ W ∈ Whittaker ψ (π.repAt hπ),
    ∃ W' ∈ Whittaker ψ⁻¹ (τ.repAt hτ),
    ∃ Φ, IsLocalSB Φ ∧ primalZ μ W W' Φ = 1

end

variable (K)

/-- Cuspidal inverse root properties. -/
class Roots : Prop where
  card_le (π τ : UPCusp K) : (uscRoots π τ).card ≤ π.toIrr.rank
  mem (π τ : UPCusp K) (a : ℂ) : a ∈ uscRoots π τ ↔ IsUSCRoot π τ a
  mem_cpow (π τ : UPCusp K) (s : ℂ) :
    (resCard K : ℂ) ^ s ∈ uscRoots π τ ↔ π.toIrr.nu s = τ.toIrr.dual
  norm_eq {π τ : UPCusp K} {a : ℂ} (ha : a ∈ uscRoots π τ) : ‖a‖ = 1
  symm (π τ : UPCusp K) : uscRoots π τ = uscRoots τ π
  dual (π τ : UPCusp K) : (uscRoots π.dual τ.dual).val = (uscRoots π τ).val.map (·⁻¹)
  twist {χ : LocalChar K} (h : χ.IsUnitary) (π τ : UPCusp K) :
    uscRoots (π.twist χ) τ = uscRoots π (τ.twist χ)

open scoped Classical in
/-- Gamma properties, every rank (empty support gives one). -/
class Factors : Prop where
  symm {ψ : AddCharacter K} (h : ψ ≠ 1) (π τ : Irr K) :
    pairGamma ψ π τ = pairGamma ψ τ π
  reflect {ψ : AddCharacter K} (h : ψ ≠ 1) (π τ : Irr K) :
    (pairGamma ψ⁻¹ π.dual τ.dual).reflect 1 = (pairGamma ψ π τ)⁻¹
  conjugate {ψ : AddCharacter K} (h : ψ ≠ 1) (π τ : Irr K) :
    (pairGamma ψ π τ).conjugate = pairGamma ψ⁻¹ π.conjugate τ.conjugate
  nu {ψ : AddCharacter K} (h : ψ ≠ 1) (π τ : Irr K) (s : ℂ) :
    pairGamma ψ (π.nu s) τ = (pairGamma ψ π τ).translate s
  twist {ψ : AddCharacter K} (h : ψ ≠ 1) (π τ : Irr K) (χ : LocalChar K) :
    pairGamma ψ (π.twist χ) τ = pairGamma ψ π (τ.twist χ)
  scale {ψ : AddCharacter K} (h : ψ ≠ 1) (π τ : Irr K) (a : Kˣ) :
    pairGamma (ψ.scale a) π τ =
      MerUnits.const (π.central a ^ τ.rank * τ.central a ^ π.rank) *
        ((MerUnits.expLinear (Real.log (modulus K a))).translate (-(1/2))) ^
          (π.rank * τ.rank) * pairGamma ψ π τ
  support {ψ : AddCharacter K} (h : ψ ≠ 1) (π τ : Irr K) :
    pairGamma ψ π τ = (π.support.map fun l => pairGamma ψ l.toIrr τ).prod
  rational_mem {ψ : AddCharacter K} (h : ψ ≠ 1) (π τ : Irr K) :
    (pairGamma ψ π τ).val ∈ rational (resCard K)
  ord_usc {ψ : AddCharacter K} (h : ψ ≠ 1) (π τ : UPCusp K) (s : ℂ) :
    (pairGamma ψ π.toIrr τ.toIrr).ord s =
      (if π.toIrr.nu s = τ.toIrr.dual then 1 else 0) -
      (if π.toIrr.nu (s - 1) = τ.toIrr.dual then 1 else 0)
  ord_count {ψ : AddCharacter K} (h : ψ ≠ 1) (π : Irr K) (τ : UPCusp K) (s : ℝ) :
    (pairGamma ψ π τ.toIrr.dual).ord (s : ℂ) =
      (π.support.count ⟨τ, -s⟩ : ℤ) - π.support.count ⟨τ, 1 - s⟩
  degree {ψ : AddCharacter K} (h : ψ ≠ 1) (π τ : UPCusp K) :
    ∃ d, (pairGamma ψ π.toIrr τ.toIrr * MerUnits.ofRoots (resCard K) (uscRoots π τ).val /
      (MerUnits.ofRoots (resCard K) (uscRoots π.dual τ.dual).val).reflect 1).HasDegree
        (resCard K) d

end

/-- Rankin–Selberg theory over nonarchimedean local fields. -/
class Theory : Prop where
  roots (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K] : Roots K
  factors (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K] : Factors K
  balanced {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    [MeasurableSpace K] [BorelSpace K] (b : RS.Balanced)
    {ψ : AddCharacter K} (h : ψ ≠ 1) {π τ : Irr K} (gp : π.Generic) (gt : τ.Generic)
    {m : ℕ} (hm : 0 < m) (hπ : π.rank = b.rank m) (hτ : τ.rank = m)
    {μ : Measure (MGL m K)} (hμ : IsMeasure μ) : BalancedFE b ψ π τ hπ hτ μ
  pivot {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    [MeasurableSpace K] [BorelSpace K]
    {ψ : AddCharacter K} (h : ψ ≠ 1) {π τ : Irr K} (gp : π.Generic) (gt : τ.Generic)
    {m d : ℕ} (hm : 0 < m) (hπ : π.rank = m+d) (hτ : τ.rank = m)
    {μ : Measure (MGL m K)} (hμ : IsMeasure μ) : PivotFE ψ π τ hπ hτ μ
  ofChar {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    {ψ : AddCharacter K} (h : ψ ≠ 1) (χ χ' : LocalChar K) :
    pairGamma ψ (.ofChar χ) (.ofChar χ') = LocalChar.gamma (χ * χ') ψ

attribute [instance] Theory.roots Theory.factors

end OAI.NumberTheory.Langlands.FiniteRS
