module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Credit.Lattice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BRawRules
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Core

/-!
# Splitting a tensor density on an overlap

This is for the compact WKB construction in the reflecting argument (`breact`
in ADS, "Divergence on an overlap"). We partition a symmetric contravariant
density among the through tubes of a cover. Off waste, we want the divergence
to split just as if it were a pointwise quantity. The sufficient condition we
use here is paths to waste through the tube overlaps, suitably controlled.
The output can be both regular and periodic in the sense required of the
inputs; for the paths, there is no requirement of regular or even liftable
dependence across initial points.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pass

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section

open ZoomCalc
open scoped Matrix

variable [Zoom] {I : Type}

namespace Cover

/-- Joint variables: spectator and spacetime. -/
abbrev Z := K × K4

structure Problem (I : Type) where
  /-- Base width (larger than the main low geometric rates). -/
  b : ℝ
  lattice : Credit.Lattice
  nom : Z → Rotate.RM
  demand : Set Z
  waste : Set Z
  thru : I → Set Z

/-- Divergence of a contravariant density, using the indicated metric. -/
def div (g S : Z → Rotate.RM) (z : Z) : K4 :=
  EE.Spot.divDen (freeze g z.1) (freeze S z.1) z.2

/-- Measure of metric size and variation. -/
def burden (g : Z → Rotate.RM) (z : Z) : K :=
  1 + Cart.size (g z) + Cart.size ((g z)⁻¹) +
    Cart.size (EE.Spot.dm (freeze g z.1) z.2) +
    Cart.size (EE.Spot.ddm (freeze g z.1) z.2)

namespace Problem

variable (P : Problem I)

def Per (f : Z → K) : Prop :=
  ∀ ⦃v v' t z⦄, P.lattice.Jump v v' t z → ∀ x, f (v', (Rotate.Iso.az t z).pos x) = f (v, x)

def PerM (f : Z → Rotate.RM) : Prop :=
  ∀ ⦃v v' t z⦄, P.lattice.Jump v v' t z → ∀ x,
    f (v', (Rotate.Iso.az t z).pos x) =
      (Rotate.Iso.az t z).m * f (v,x) * (Rotate.Iso.az t z).mᵀ

structure Fit (S : Z → Rotate.RM) (r p : ℝ) (U : Set Z) : Prop where
  symm (z : Z) : (S z).IsSymm
  uniform : UniformZ r S
  price : Price p S
  per : P.PerM S
  support (z : Z) : S z ≠ 0 → z ∈ U

structure Partition [Fintype I] (σ : I → Z → K) : Prop where
  uniform (i : I) : UniformZ (1e9 * P.b) (σ i)
  per (i : I) : P.Per (σ i)
  range (i : I) (z : Z) : σ i z ∈ Set.Icc 0 1
  sum (z : Z) : z ∈ P.demand → ∑ i, σ i z = 1
  support (i : I) (z : Z) : σ i z ≠ 0 → z ∈ P.thru i

/-- Coverage law: a partition on the demand region, and splitting
physical requests with divergence control off waste. -/
structure Coverage [Fintype I] : Prop where
  cover : ∃ σ, P.Partition σ
  split {S : Z → Rotate.RM} {r r' p : ℝ} :
    1e10 * P.b ≤ r → r < r' → P.Fit S r p P.demand →
    ∃ T : I → Z → Rotate.RM, (∀ i, P.Fit (T i) r' (p - 1e9 * r) (P.thru i)) ∧
      ∑ i, T i = S ∧
      ∀ i z, z ∉ P.waste → ∀ q : ℝ, Price q (div P.nom S z) →
        Price (q - 1e9 * r) (div P.nom (T i) z)

structure Healthy : Prop where
  pos : 0 < P.b
  f : P.lattice.f ≠ 0
  mz : P.lattice.mz ≠ 0
  symm (z : Z) : (P.nom z).IsSymm
  det (z : Z) : (P.nom z).det ≠ 0
  uniform : UniformZ (1e3 * P.b) P.nom
  price : Price (-(1e3 * P.b)) P.nom
  inv : Price (-(1e3 * P.b)) (fun z => (P.nom z)⁻¹)
  per : P.PerM P.nom

/-- Condition on overlaps. A badge identifies an inner region available
for a partition of unity; an apron is to contain transports. A lamp
identifies an intermediate waste inside the final one. -/
structure Transit (badge apron : I → Z → K) (lamp : Z → K) : Prop where
  liftsBadge (i : I) : Lifts (badge i)
  liftsApron (i : I) : Lifts (apron i)
  liftsLamp : Lifts lamp
  perBadge (i : I) : P.Per (badge i)
  perApron (i : I) : P.Per (apron i)
  perLamp : P.Per lamp
  waste (z : Z) : lamp z ≠ 0 → z ∈ P.waste
  thru (i : I) (z : Z) : 0.5 ≤ apron i z → z ∈ P.thru i
  pair (i : I) (z : Z) : 0.5 ≤ badge i z → 0.8 ≤ apron i z
  cover (z : Z) : z ∈ P.demand → ∃ i, ∀ y ∈ disc (1e3 * P.b) z, 0.8 ≤ badge i y
  paths : ∃ C : ℝ, ∀ z ∈ P.demand, ∀ i j : I, i ≠ j →
    (∀ y ∈ disc (1e4 * P.b) z, 0.5 ≤ badge i y ∧ 0.5 ≤ badge j y) →
    ∃ γ γ' : K → K4, γ 0 = z.2 ∧
      LiftsOn γ (Set.Icc 0 1) ∧ LiftsOn γ' (Set.Icc 0 1) ∧
      (∀ t ∈ Set.Ioo 0 1, HasDifZ γ t 1 (γ' t)) ∧
      (∀ t ∈ Set.Icc 0 1, ∀ y ∈ disc (1e5 * P.b) (z.1, γ t),
        0.8 ≤ apron i y ∧ 0.8 ≤ apron j y ∧
        Cart.size (γ' t) * burden P.nom y ^ 10 ≤ K.real C) ∧
      (∀ y ∈ disc (1e5 * P.b) (z.1, γ 1), 0.8 ≤ lamp y)

end Problem

end Cover

end

open ZoomCalc Cover

/-- Transit implies the coverage law, by pairwise divergence
corrections supported on the overlaps. -/
class CoverTheory : Prop where
  coverage [Zoom] {I : Type} [Fintype I] {P : Problem I}
      {b a : I → Z → K} {m : Z → K} :
    P.Healthy → P.Transit b a m → P.Coverage

  /-- Bridge to the complex vacuum equation interface. -/
  div_complex [Zoom] {g S : Z → Rotate.RM} {r r' : ℝ} (hg : UniformZ r g) (hS : UniformZ r' S)
      (z : Z) (i : Fin 4) :
    Raw.div (fun x => (g (z.1, x)).map KC.ofK) (fun x => (S (z.1, x)).map KC.ofK) z.2 i =
      (div g S z i : KC)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pass
