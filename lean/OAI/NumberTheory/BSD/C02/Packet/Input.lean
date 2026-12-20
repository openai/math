module

public import OAI.NumberTheory.BSD.C02.Base
public import OAI.NumberTheory.BSD.C02.Slot
public import OAI.NumberTheory.BSD.C02.Courier.Cart
public import OAI.NumberTheory.RankCircuits.DeskTheory.Band
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Requests for sector packets

Basic types. We use sector-aggregate estimates with an explicit logarithmic
entropy loss in the number of sectors.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Packet

open RankCircuits MeasureTheory
open scoped NumberField RealInnerProductSpace

/-- A (forward) open polyhedral sector, given by wall normals. -/
structure Sector where
  normals : Finset Plane
  nz : 0 ∉ normals

def Sector.region (s : Sector) : Set Plane :=
  {q | 0 < q.fst ∧ ∀ n ∈ s.normals, ⟪n,q⟫ < 0}

def Sector.mass (s : Sector) :=
  Real.sqrt (2 * Real.pi) *
    ∫ q in s.region, q.fst ∂(ProbabilityTheory.stdGaussian Plane)

/-- A disjoint collection carrying the whole forward mass. -/
structure Partition {I : Type} [Fintype I] (s : I → Sector) : Prop where
  disjoint : Pairwise fun i j => Disjoint (s i).region (s j).region
  mass : ∑ i, (s i).mass = 1

structure Basis (F : NF) where
  I : Slot
  basis : Module.Basis I ℤ (𝓞 F)

/-- Packet data, apart from sector. -/
structure Request (K : NF) where
  F : NF
  emb : F →+* K
  basis : Basis F
  side : ℕ+
  order : ℕ+
  band : Band
  ratio : band.b ≤ 2 * band.a

/-- Absolute constants, and field/basis-dependent overheads. -/
structure Constants where
  C : ℝ
  large : 1 ≤ C
  overhead {F : NF} (b : Basis F) : ℝ
  nonneg {F : NF} (b : Basis F) : 0 ≤ overhead b

namespace Request

variable {K : NF} (r : Request K)

/-- Packet entries live in this box. -/
def box : Set (𝓞 r.F) :=
  {x | ∀ i, r.basis.basis.repr x i ∈ Set.Ico 0 (r.side : ℤ)}

/-- Embedding for the branch condition at this finite place. -/
abbrev color (v : K.Pl) : FinEmb r.F v.1 := v.2.comp r.emb

/-- Target entropy lower bound (sum over sectors of entropy per entry),
as a function of number `k` of sectors and precision parameter `g`. -/
def yield (k : ℕ) (g : ℝ) : ℝ :=
  r.F.deg * Real.log r.side - r.order * r.band.ell -
    r.F.deg * r.order * Real.exp (-g) - r.F.deg * Real.log (k+1)

/-- Target height upper bound (sum over sectors of height per entry). -/
def fee (c : Constants) (g : ℝ) : ℝ :=
  r.order * r.band.mu *
   (Real.log r.side + c.overhead r.basis +
     r.order * (2 * r.F.R + c.C * Real.log (2 / r.band.ell)) +
     c.C * g^6 / r.band.ell)

end Request

end OAI.NumberTheory.BSD.C02.Packet
