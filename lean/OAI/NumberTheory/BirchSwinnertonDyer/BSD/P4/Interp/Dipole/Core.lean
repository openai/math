module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Config
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.HarmonicCore


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Dipole
open Ad.RS Metric Set

variable {X : Type} [TopologicalSpace X] [Surface X] {ι : Type}

/-- Closed exterior at radius r. -/
def exterior (H : Config X ι) (r : ℝ) : Set X :=
  {x | ∀ i : ι, x ∉ (H.hole i).map '' ball 0 r}

/-- Complement of the centers. -/
def punctured (H : Config X ι) : Set X :=
  {x | ∀ i : ι, x ≠ (H.hole i).center}

/-- Edge: K bounds the Harnack cost for the two unit circles, in the
exterior of half disks. -/
def Edge (H : Config X ι) (K : ℝ) (i j : ι) : Prop :=
  ∀ h : X → ℝ, HarmOn h (exterior H (1/2)) →
    (∀ x ∈ exterior H (1/2), 0 ≤ h x) →
    ∀ x ∈ (H.hole i).edge ∪ (H.hole j).edge,
    ∀ y ∈ (H.hole i).edge ∪ (H.hole j).edge, h x ≤ K * h y

def ConnectedHarnack (H : Config X ι) (K : ℝ) : Prop :=
  ∀ i j, Relation.ReflTransGen (Edge H K) i j

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Dipole
