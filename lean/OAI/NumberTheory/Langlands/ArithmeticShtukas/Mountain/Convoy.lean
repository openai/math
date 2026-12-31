module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Thermo.Traverse

/-!
# Travelling convoy through a route
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

set_option autoImplicit false
open LatticeModifications Supply PIT Emission Cache Stereo Sweep Filter
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {A : Theme I} {B : Theme J}
  {c : Crew K A} {m : A.Records} {d : Crew K B} {n : B.Records}
variable {L : Type} {W : UFrame L} {H : L → Type} {R : ∀ i, UFrame (H i)}
  {π : (W.bind R).Reindex V}
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {t : Twin} {o : Thermo t}

variable {f : Face} {z : Ridge B V} {r : Route f z} {b : U.Branch V}

abbrev CampManifest (Z : Type) (d : Crew K B) (r : Route f z) :=
  ∀ i, Bids Z d V (r.m i)

namespace Thermo

variable [MintLaw] [DG.RoofLaw] [Probe.PricingAPI]

/-- All leg authorities through a route. -/
structure Convoy (o : Thermo t) (S : FieldSetup F)
    (σ : Shift c.years b d.years) (π : (W.bind R).Reindex V) (r : Route f z)
    (g : Bids (Worth.Mask S) c U m) (u : CampManifest (Worth.Mask S) d r)
    (q : RowBids (Worth.Mask S) d π z.data) : Prop where
  emit : o.Highway S (.emit σ m (r.m .w)) g (u .w)
  up {i j} : Camp.Up i j →
    o.Highway S (.incl d V (r.m i) (r.m j)) (u i) (u j)
  down {i j} : Camp.Down i j →
    o.Highway S (.back d V (r.m i) (r.m j)) (u j) (u i)
  scan : o.Passage S (.scan d π z.data) (u .e) q

variable {σ : Shift c.years b d.years}
    {g : Bids (Worth.Mask S) c U m} {u : CampManifest (Worth.Mask S) d r}
    {q : RowBids (Worth.Mask S) d π z.data}

lemma passage_mail (last : o.Passage S (.scan d π z.data) (u .e) q)
    (up : ∀ {i j}, Camp.Up i j → o.Highway S (.incl d V (r.m i) (r.m j)) (u i) (u j))
    (down : ∀ {i j}, Camp.Down i j → o.Highway S (.back d V (r.m i) (r.m j)) (u j) (u i)) :
    ∀ i, o.Passage S (.mail d π r i) (u i) q := by
  apply Camp.backward
  · exact last
  · intro i j l h
    rw [Voyage.mail_up l]
    exact passage_via (up l) h
  · intro i j l h
    rw [Voyage.mail_down l]
    exact passage_via (down l) h

namespace Convoy

variable (a : o.Convoy S σ π r g u q)
include a

lemma mail : ∀ i, o.Passage S (.mail d π r i) (u i) q :=
  passage_mail a.scan a.up a.down

lemma parcel : o.Passage S (.parcel σ π r m) g q :=
  passage_via a.emit (a.mail .w)

end Convoy
end Thermo

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
