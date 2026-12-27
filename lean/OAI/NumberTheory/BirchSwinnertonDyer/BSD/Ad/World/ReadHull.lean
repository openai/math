module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.W.Hull
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.IIDW
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.CapsDefs

/-!
Stable hull of readings (all statistics, unit temperatures).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World

variable (S : World) (X : Type) [Finite X] [Nonempty X]

/-- Closed convex W-hull of unit readings. -/
def readHull : Set (S.Sky X) :=
  W.hull {x | ∃ (A : Type) (f : X → A), S.read f 0 1 = x}

instance stable_readHull : W.Stable (S.readHull X) :=
  W.stable_hull _

variable {X}

theorem read_mem_hull {A : Type} (f : X → A) :
    S.read f 0 1 ∈ S.readHull X :=
  W.subset_hull _ ⟨_, f, rfl⟩

variable {S}

theorem readHull_min {t : Set (S.Sky X)} (h : W.Stable t)
    (r : ∀ (A : Type) (f : X → A), S.read f 0 1 ∈ t) :
    S.readHull X ⊆ t :=
  W.hull_min h (by rintro _ ⟨A,f,rfl⟩; exact r A f)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World
