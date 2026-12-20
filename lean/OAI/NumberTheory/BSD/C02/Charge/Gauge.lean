module

public import OAI.NumberTheory.BSD.C02.Charge.Label
public import OAI.NumberTheory.RankCircuits.Spectrum.Cell

/-!
# Gauge quadratures

We will integrate Bell-valued finitely multiplicative cell functions against
profiles. Use a single sampling filter on finite disjoint collections of
noncentral cells and *tags* (not necessarily inside the cell). We require
eventual subordination to any gauge: any local criterion on tag/cell pairs
which is satisfied at almost every tag by all cells contained in a
sufficiently small neighborhood of that tag. We also require eventually
covering all but a prescribed small tail (with respect to any fixed
integrable score).

These strong conditions simplify the arguments, in particular making exact
comparisons under transport without requiring continuity or boundedness
of the profiles themselves. They will imply L¹ accuracy of the sampling
for every integrable function, via a Vitali–Carathéodory argument on the
punctured plane.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C02.Sampler

open Filter MeasureTheory
open scoped Topology
open RankCircuits Momentum Spectrum

local notation "μ" => Λ Plane

structure Pane where
  U : Set Plane
  cell : IsCell U
  away : 0 ∉ U

/-- Event `P(U,q)` holds locally a.e. -/
def Fine (P : Pane → Plane → Prop) : Prop :=
  ∀ᵐ q ∂μ, ∃ V ∈ 𝓝 q, ∀ U : Pane, U.U ⊆ V → P U q

structure Sample where
  ι : Type
  [fin : Fintype ι]
  tile : ι → Pane
  tag : ι → Plane
  disj : Pairwise fun i j => Disjoint (tile i).U (tile j).U

attribute [instance] Sample.fin

namespace Sample

variable (s : Sample)

def union : Set Plane := ⋃ i, (s.tile i).U

def Good (P : Pane → Plane → Prop) : Prop :=
  ∀ i, P (s.tile i) (s.tag i)

def step (f : Plane → ℝ) : Plane → ℝ :=
  ∑ i, (s.tile i).U.indicator (fun _ => f (s.tag i))

def tail (f : Plane → ℝ) : ℝ :=
  ∫ q in s.unionᶜ, f q ∂μ

def toll {A : Type*} [CommMonoid A] (X : Pane → Plane → A) : A :=
  ∏ i, X (s.tile i) (s.tag i)

end Sample

structure Audit where
  P : Pane → Plane → Prop
  fine : Fine P
  w : Plane → ℝ
  integrable : Integrable w μ
  nonneg : ∀ q, 0 ≤ w q
  ε : ℝ
  pos : 0 < ε

def Audit.Accept (a : Audit) (s : Sample) : Prop :=
  Nonempty s.ι ∧ s.Good a.P ∧ s.tail a.w < a.ε

/-- The integration gauge filter. -/
def gauge : Filter Sample :=
  ⨅ a : Audit, 𝓟 {s | a.Accept s}

end OAI.NumberTheory.BSD.C02.Sampler
