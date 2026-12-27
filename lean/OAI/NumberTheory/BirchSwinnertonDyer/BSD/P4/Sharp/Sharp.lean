module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sharp.Conclusion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wake.Landing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Marking.Entry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rose.Mark
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Blossom
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rose.Canticle
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.HighOn.Activation

/-!
# The sharp range
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

section

/-!
## Criterion for all admissible sites

The list of coefficients at the Site of a swatch may include
arbitrary others; thus this gives sharpness for any one of a
finite bunch simultaneously.

`beacon` is the statement of the sharp range at every such site;
`beacon_of_local` derives it from the same local fullness used
in global ascent.

-/

open _root_.CategoryTheory CategoryTheory Limits
namespace BSD.P4.Sharp
open SharedCat Canvas Rect Graph

variable (B : Basin) (Y : Primary) {M : Type} [Fintype M] (ms : M → Marking Y)

/-- The sharp range, for the given markings at every admissible Site. -/
def beacon : Prop :=
  ∀ (p : Site) a b c, Conclusion B (⟨Y, ms, a, b, c⟩ : Swatch p M)

variable {B Y ms}

/-- canonical swatch at the minimal Site. -/
def canonical (Y : Primary) (ms : M → Marking Y) {S : Finset Nat.Primes}
    (g : Guarded S) (y : Entry S Y) :
    Swatch (Swatch.site Y ms S g) M :=
  Swatch.create Y ms S g y (fun i => (ms i).entry y)

/-- In particular at the canonical Site. -/
lemma beacon.here (t : beacon B Y ms) {S : Finset Nat.Primes} (g : Guarded S)
    (y : Entry S Y) :
    Conclusion B (canonical Y ms g y) :=
  t _ _ _ _

theorem beacon_of_local (Q : Quorum B Y M)
    (t : ∀ S : Finset Nat.Primes, Guarded S → Entry S Y → (∀ i, Entry S (Q.ms i).E) →
      ∃ (s : Soundings) (h : Q.Call s S) (k : h.Load) (ℓ : Nat.Primes), (k.whistle ℓ).Heard) :
    beacon B Y Q.ms := by
  intro p a b c
  obtain ⟨_,_,k,ℓ,f⟩ := t p.S p.guard a.good (fun i => (c i).good)
  exact conclude B _ (Wake.local_global k a b c ℓ f).2 Q

end BSD.P4.Sharp

end

section


open _root_.CategoryTheory CategoryTheory Limits
namespace BSD.P4.Sharp
open SharedCat Canvas Graph Common

variable (B : Basin) {S : Finset Nat.Primes}

/-- Sharp, Bloch case. -/
theorem beacon_G (A : AV ℚ) [A.BlochSetup] :
    beacon B A.G.primary A.marking := by
  obtain ⟨s, f, c⟩ := ((blooms B A).and (bloch B A).eventually_call_all).exists
  exact beacon_of_local (bloch B A) fun T g y m =>
    have h := c T g y m
    ⟨s,h,h.defaultLoad,default,(f T h _ _).1⟩

theorem sharp_G (A : AV ℚ) [A.BlochSetup]
    (g : Guarded S) (y : Entry S A.G.primary) :
    Conclusion B (canonical _ A.marking g y) :=
  (beacon_G B A).here g y

open Rose

/-- Sharp, circle. -/
theorem beacon_C :
    beacon B Y ms := by
  have := HighOn.enabled
  apply beacon_of_local (quorum B)
  intro T g _ _
  obtain ⟨s,c⟩ := (carol B).exists
  obtain ⟨h,f⟩ := c T g
  exact ⟨s,h,h.defaultLoad,two,(f _ _).1⟩

theorem sharp_C (g : Guarded S) :
    Conclusion B (canonical _ ms g (entry (Rect.guard_two g))) :=
  (beacon_C B).here g _

end BSD.P4.Sharp

end

end OAI.NumberTheory.BirchSwinnertonDyer
