module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Space
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Strip
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.DisplacementDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldAction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ProfileBasic


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild
open CostSpace

/-- Compact, avoiding identity. -/
def Good {F : Level} (J : Set F.Time) : Prop :=
  IsCompact J ∧ 1 ∉ J

namespace Good
variable {F L : Level} {I J : Set F.Time}

lemma empty : Good (∅ : Set F.Time) := ⟨isCompact_empty, Set.notMem_empty _⟩

lemma mono (h : Good J) (hI : IsCompact I) (hs : I ⊆ J) : Good I :=
  ⟨hI, fun hx => h.2 (hs hx)⟩

lemma union (h : Good I) (k : Good J) : Good (I ∪ J) :=
  ⟨h.1.union k.1, fun hx => hx.elim h.2 k.2⟩

lemma inter (h : Good I) (k : Good J) : Good (I ∩ J) :=
  h.mono (h.1.inter k.1) Set.inter_subset_left

lemma singleton {x : F.Time} (hx : x ≠ 1) : Good {x} :=
  ⟨isCompact_singleton, hx.symm⟩

lemma strip {I : Strip F} (h : 1 ∉ I.set) : Good I.set := ⟨I.compact, h⟩

lemma preimage (h : Good J) (le : F ≤ L) : Good (Level.restrTime le ⁻¹' J) := by
  constructor
  · exact (TimeType.isCompact_preimage_t (h.1.image TimeType.continuous_t)).of_isClosed_subset
      (h.1.isClosed.preimage (Level.continuous_restrTime le))
      (fun x hx => ⟨_, hx, rfl⟩)
  · simpa using h.2

end Good


end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild
