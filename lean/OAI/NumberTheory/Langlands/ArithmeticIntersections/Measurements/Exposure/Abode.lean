module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure.Request
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.ResidentAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Ops

/-!
# Kit implementation of observations
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure

open Vertical Page Oscillator

variable {p : ℕ} [Fact p.Prime] {N X : Type} [Finite X]
variable [Process] [Literal.Helpers]

lemma resident_finset {c : LocalScene p N} {ι : Type} (T : Finset ι) {z : ι → State c.D.data X}
    (h : ∀ i, Resident c (z i)) : Resident c (T.sup z) := by
  classical
  induction T using Finset.induction_on with
  | empty => rw [Finset.sup_empty]; exact resident_bot
  | @insert i s _ ih =>
    rw [Finset.sup_insert]
    exact (h i).sup ih

lemma resident_iSup {c : LocalScene p N} {ι : Type} [Finite ι] {z : ι → State c.D.data X}
    (h : ∀ i, Resident c (z i)) : Resident c (⨆ i, z i) := by
  let := Fintype.ofFinite ι
  simpa [Finset.sup_eq_iSup] using resident_finset Finset.univ h

variable [Nontrivial N] [VerticalSystem] [VerticalSystem.Law] [ResidentAPI]
  [DigitLaws] [ProfileAPI] (c : LocalScene p N)

lemma resident_test (a : Apt N) (t : ℝ) {r : Reading p X} (hr : r.Valid) (d : Patch) :
    Resident c (c.test a t r d.depth) := by
  obtain ⟨_,_,k,y,he⟩ := hr.model' d.b
  rw [test_model _ _ _ _ hr k y (he _ le_rfl)]
  refine (resident_record c _ _).sup (resident_iSup fun i => ?_)
  obtain ⟨h,hk⟩ := (ready p (k i) d.b).exists
  obtain ⟨z,hz⟩ := exists_close h (k i) (y i)
  rw [test_eq_stage _ _ _ _ hk hz]
  exact (resident_record c _ _).sup (resident_iSup fun i => resident_upgrade c _ _ _ _ _)


omit [ProfileAPI] in
theorem Request.resident {I J : Type} [Finite J] {R : Request p N X I J} [TestAPI]
    (h : R.Managed) : Resident c (R.exactObs c) := by
  refine resident_of_approx fun ε he => ?_
  obtain ⟨T,hT⟩ := h.approx _ (ENNReal.ofReal_pos.mpr he).ne'
  refine ⟨_,?_,(State.gap_eq_zero.mpr (R.rough_le c h.toValid T)).trans_le zero_le,hT c⟩
  exact (resident_iSup (fun _ => resident_record c _ _)).sup (resident_finset T
    (fun z => resident_test c _ _ (h.read _) z.val.2))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure
