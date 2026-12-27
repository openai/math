module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Seed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Post

/-!
# Inscription

The comparison criterion at an arithmetic Batch. This is our
internal interface between

* derivation of Middle Criteria from Post; and
* construction of Post via Pad geometry and arithmetic comparison.

No hypothesis about flag incidence is needed to run comparisons;
rather they return scores with bounds should metric and flag tests pass.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Middle
open Matrix Filter Topology
open BSD.Ad.Door BSD.Common.TruncPath

variable {L : Latch} {t : Tip L.U} {a : Arc t.base L.one}
  (d : Batch L t a) (b : Rotor d.I) (s : Split d.I)

/-- Integral monodromy. -/
def loopZ : Matrix d.I d.I ℤ :=
  b.spin ℤ d.mon

/-- Integral Galois action. -/
def rep : L.G →* Matrix d.I d.I ℤ_[2] :=
  (b.spin ℤ_[2]).toMonoidHom.comp d.gal


def Rigid (U : OpenSubgroup L.G) : Prop :=
  ∀ g : U, s.Stable (rep d b g)

/-- Middle action on an open subgroup preserving the chain. -/
def middleRep (U : OpenSubgroup L.G) (h : Rigid d b s U) :
    U →* Matrix s.V s.V ℤ_[2] :=
  s.middle ((rep d b).domRestrict U) h

/-- Post criterion on sufficiently small open subgroups. -/
def Posted (q : d.J → Quill) : Prop :=
  ∃ U₀ : OpenSubgroup L.G, ∀ U : OpenSubgroup L.G, U ≤ U₀ →
    ∀ h : Rigid d b s U,
    ∃ P : Post, P.For s d.w (fun z => b.read ℂ * d.frame q z) (middleRep d b s U h)

/-- Post criterion universally. -/
def Inscription : Prop :=
  ∀ {L : Latch} {t : Tip L.U} {a : Arc t.base L.one}
    (d : Batch L t a) (b : Rotor d.I) (s : Split d.I)
    (q : d.J → Quill),
    s.Still (loopZ d b) → Posted d b s q

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Middle
