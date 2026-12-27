module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Machine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Potential
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Crystal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Region

/-!
# Through the chart (P6 = V)

`Harmonicity`: curvature supported in a sparse set, chart with just
finitely many exceptions, harmonic representatives, joint conclusions.
Finite lists of entries for a machine, with arbitrary puncture sets per
entry (satisfying Guard); including all projected potentials at once.

In this formulation we cover any potential formed from any paired
system (`Pair`) modeling any projector on the star system, with delay and
other hypotheses exactly as in `Models`. This in particular covers all the
specific masked pairs and the ambient pair from `Plant.Exact`.

For more on the exception locus and the vanishing of disks see
`DiskVanishing` in Vanishing.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports

open CategoryTheory Limits Filter BSDSpec Laurent Topology
open scoped ENNReal


namespace Disk

open MeasureTheory InnerProductSpace Metric

abbrev region := rightChart

/-- Points removed: irregular points E in the chart, with their
conjugates, and zero. -/
def delta (E : Set ℂ) : Set ℂ :=
  let T := region ∩ E
  insert 0 (T ∪ starRingEnd ℂ '' T)

/-- Chart minus exceptions. -/
def domain (E : Set ℂ) : Set ℂ :=
  region \ delta E

/-- Sparseness and domain geometry. -/
structure Clear (E : Set ℂ) : Prop where
  sparse : Flecks E
  closed : IsClosed E
  finite : (delta E).Finite
  subset : delta E ⊆ region
  conjugate : Set.MapsTo (starRingEnd ℂ) (delta E) (delta E)
  conjugate_domain : Set.MapsTo (starRingEnd ℂ) (domain E) (domain E)
  isOpen : IsOpen (domain E)
  zero : domain E ∈ 𝓝[≠] (0 : ℂ)
  right : ∃ σ ≥ (1/2 : ℝ), chartPhi '' {z | σ < z.re} ⊆ domain E
  path : IsPathConnected (domain E)
  path_inter (c : ℝ) : IsPathConnected (domain E ∩ {z | c < z.re})
  neighborhood (x : ℝ) : 0 ≤ x → ball (x : ℂ) (1/2) ⊆ region

/-- Harmonic representative everywhere off E (so in particular
on the domain); including description near E by logarithmic
singularities. -/
def Bright (E : Set ℂ) (f : ℂ → ℝ) : Prop :=
  (∃ g : ℂ → ℝ, HarmonicOnNhd g Eᶜ ∧ f =ᵐ[volume.restrict Eᶜ] g) ∧
    ∃ r, Sparks f r ∧ Function.support r ⊆ E

/-- One entry (primary at guarded puncture set). -/
structure Item (X : Machine) where
  S : Finset Nat.Primes
  guard : Guard S
  entry : X.M.Entries S

/-- Its star system. -/
abbrev Item.system {X : Machine} (a : Item X) :=
  (X.plant a.S a.guard).system.obj a.entry

/-- Conclusions for a family. -/
def Daylight {X : Machine} {I : Type} (A : I → Item X) (E : Set ℂ) : Prop :=
  Clear E ∧
    ∀ j e Q, Models (A j).system e Q → Bright E Q.potential

end Disk

/-- Harmonicity of section potentials (also with projectors).
For each finite list. The Menu supplies that each primary participates
for all sufficiently large puncture sets (likewise Guard holds
eventually since log tends to infinity). -/
def Harmonicity (X : Machine) : Prop :=
  ∀ (I : Type) [Finite I] (A : I → Disk.Item X), ∃ E, Disk.Daylight A E

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports
