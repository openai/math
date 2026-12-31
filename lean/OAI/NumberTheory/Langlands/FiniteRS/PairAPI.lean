module

public import OAI.NumberTheory.Langlands.FiniteRS.PairDefs
public import OAI.NumberTheory.Langlands.LocalChar.Epsilon
public import OAI.NumberTheory.Langlands.LocalChar.Conductor
public import OAI.NumberTheory.Langlands.SphericalClassification
public import OAI.NumberTheory.Langlands.Extensions.Multiset.RootsDefs

/-!
# Properties of nonarchimedean pair factors

`[PairTheory]` provides `[PairRoots K]` (over classification data alone,
i.e. not requiring local integral study), `[PairFactors K]` and
`[PairSpherical K]` (the latter has Satake information).
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FiniteRS

open Extensions

open BZ
open scoped ComplexConjugate

variable (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

class PairRoots : Prop where
  symm (π τ : Irr K) : pairRoots π τ = pairRoots τ π
  card_le (π τ : Irr K) : (pairRoots π τ).card ≤ π.rank * τ.rank
  zero_notMem (π τ : Irr K) : 0 ∉ pairRoots π τ
  norm_le {π τ : Irr K} (hπ : π.Tempered) (hτ : τ.Tempered) {a : ℂ} (ha : a ∈ pairRoots π τ) :
    ‖a‖ ≤ 1
  blocks {π : Irr K} {b : Multiset (Irr K)} (h : π.blocks = b.bind Irr.blocks)
    (τ : Irr K) :
    pairRoots π τ = b.bind fun ρ => pairRoots ρ τ
  usc (π τ : UPCusp K) : pairRoots π.toIrr τ.toIrr = (uscRoots π τ).val
  ofChar (χ η : LocalChar K) :
    pairRoots (.ofChar χ) (.ofChar η) = (χ*η).roots
  conjugate (π τ : Irr K) :
    pairRoots π.conjugate τ.conjugate = (pairRoots π τ).map conj
  twist (π τ : Irr K) (χ : LocalChar K) :
    pairRoots (π.twist χ) τ = pairRoots π (τ.twist χ)
  nu (π τ : Irr K) (z : ℂ) :
    pairRoots (π.nu z) τ = (pairRoots π τ).map ((resCard K : ℂ) ^ (-z) * ·)

class PairFactors : Prop where
  symm {ψ : AddCharacter K} (hψ : ψ ≠ 1) (π τ : Irr K) :
    pairEpsilon ψ π τ = pairEpsilon ψ τ π
  blocks {ψ : AddCharacter K} (hψ : ψ ≠ 1)
    {π : Irr K} {b : Multiset (Irr K)} (h : π.blocks = b.bind Irr.blocks) (τ : Irr K) :
    pairEpsilon ψ π τ = (b.map fun ρ => pairEpsilon ψ ρ τ).prod
  ofChar {ψ : AddCharacter K} (hψ : ψ ≠ 1) (χ η : LocalChar K) :
    pairEpsilon ψ (.ofChar χ) (.ofChar η) = (χ*η).epsilon ψ
  twist {ψ : AddCharacter K} (hψ : ψ ≠ 1) (π τ : Irr K) (χ : LocalChar K) :
    pairEpsilon ψ (π.twist χ) τ = pairEpsilon ψ π (τ.twist χ)
  nu {ψ : AddCharacter K} (hψ : ψ ≠ 1) (π τ : Irr K) (z : ℂ) :
    pairEpsilon ψ (π.nu z) τ = (pairEpsilon ψ π τ).translate z
  scale {ψ : AddCharacter K} (hψ : ψ ≠ 1) (a : Kˣ) (π τ : Irr K) :
    pairEpsilon (ψ.scale a) π τ =
      MerUnits.const (π.central a ^ τ.rank * τ.central a ^ π.rank) *
        (MerUnits.expLinear (Real.log (modulus K a))).translate (-(1/2)) ^ (π.rank * τ.rank) *
        pairEpsilon ψ π τ
  degree {ψ : AddCharacter K} (hψ : ψ ≠ 1) (π τ : Irr K) :
    (pairEpsilon ψ π τ).HasDegree (resCard K)
      (pairConductor π τ + ψ.conductor * π.rank * τ.rank)
  norm_half {ψ : AddCharacter K} (hψ : ψ ≠ 1)
    {π τ : Irr K} (hπ : π.rep.Unitarizable) (hτ : τ.rep.Unitarizable) :
    ‖pairEpsilon ψ π τ (1/2)‖ = 1

  conductor_symm (π τ : Irr K) : pairConductor π τ = pairConductor τ π
  conductor_blocks {π : Irr K} {b : Multiset (Irr K)} (h : π.blocks = b.bind Irr.blocks)
    (τ : Irr K) :
    pairConductor π τ = (b.map fun ρ => pairConductor ρ τ).sum
  conductor_ofChar (χ η : LocalChar K) :
    pairConductor (.ofChar χ) (.ofChar η) = (χ*η).conductor
  conductor_nu (π τ : Irr K) (z : ℂ) : pairConductor (π.nu z) τ = pairConductor π τ
  conductor_dual (π τ : Irr K) : pairConductor π.dual τ.dual = pairConductor π τ

class PairSpherical : Prop where
  roots {π : Irr K} (hπ : π.Spherical) (τ : Irr K) :
    pairRoots π τ = π.satake.tensor (pairRoots (.ofChar 1) τ)
  roots_std {π : Irr K} (hπ : π.Spherical) :
    pairRoots π (.ofChar 1) = π.satake
  roots₂ {π τ : Irr K} (hπ : π.Spherical) (hτ : τ.Spherical) :
    pairRoots π τ = π.satake.tensor τ.satake
  conductor {π : Irr K} (hπ : π.Spherical) (τ : Irr K) :
    pairConductor π τ = π.rank * pairConductor (.ofChar 1) τ
  conductor_std {π : Irr K} (hπ : π.Spherical) :
    pairConductor π (.ofChar 1) = 0
  conductor₂ {π τ : Irr K} (hπ : π.Spherical) (hτ : τ.Spherical) :
    pairConductor π τ = 0
  epsilon {ψ : AddCharacter K} (hψ : ψ ≠ 1) (h : ψ.conductor = 0)
    {π τ : Irr K} (hπ : π.Spherical) (hτ : τ.Spherical) :
    pairEpsilon ψ π τ = 1
  ord_ram {ψ : AddCharacter K} (hψ : ψ ≠ 1)
    {π τ : Irr K} (hπ : π.Spherical) (hτ : τ.Spherical)
    {χ : LocalChar K} (hχ : ¬ χ.Unramified) (s : ℂ) :
    (pairGamma ψ (π.twist χ) τ).ord s = 0

class PairTheory : Prop where
  roots (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K] :
    PairRoots K
  factors (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K] :
    PairFactors K
  spherical (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K] :
    PairSpherical K

attribute [instance] PairTheory.roots PairTheory.factors PairTheory.spherical

end OAI.NumberTheory.Langlands.FiniteRS
