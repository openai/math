module

public import OAI.NumberTheory.Langlands.MotionContact
public import OAI.NumberTheory.Langlands.TimeGroup.ConjAvg

/-! Conjugacy averages of contacts. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

/-- Conjugacy average, depending only on the underlying rational place. -/
def PlacePt.contactAvg (x : PlacePt K) : Measure (TimeGroup K) :=
  TimeGroup.conjAvg x.contact

lemma PlacePt.contactAvg_smul (x : PlacePt K) (z : TimeGroup K) :
    (z • x).contactAvg = x.contactAvg := by
  rw [contactAvg, contact_smul, TimeGroup.conjAvg_map_conj]; rfl

lemma PlacePt.finite_contactAvg (x : PlacePt K) : FiniteOffOne x.contactAvg :=
  TimeGroup.finite_conjAvg _ x.good_contact.finite

instance (x : PlacePt K) : SigmaFinite x.contactAvg := x.finite_contactAvg.sigmaFinite

variable (K) in
/-- Average contact at a rational place. -/
def contactAt (v : Place ℚ) : Measure (TimeGroup K) :=
  (PlacePt.place_surjective K (.id ℚ) v).choose.contactAvg

lemma PlacePt.contactAvg_eq (x : PlacePt K) :
    x.contactAvg = contactAt K x.rational := by
  let h := PlacePt.place_surjective K (.id ℚ) x.rational
  obtain ⟨z,hz⟩ := (x.rational_eq h.choose).mp h.choose_spec.symm
  change _ = h.choose.contactAvg
  rw [← hz, contactAvg_smul]

variable (K)

lemma finite_contactAt (v : Place ℚ) : FiniteOffOne (contactAt K v) :=
  PlacePt.finite_contactAvg _

instance (v : Place ℚ) : SigmaFinite (contactAt K v) := (finite_contactAt K v).sigmaFinite

end OAI.NumberTheory.Langlands
