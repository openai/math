module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Sampling.Stamp
import Mathlib.MeasureTheory.Function.FactorsThrough
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Events.Instances

/-!
Decoding the joint events gives zone projections.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
open Function
open scoped Classical

open OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat FM
universe v u
open BSD.P3.Radial Filter MeasureTheory

namespace Sampling
open scoped RankMetric ENNReal
attribute [-simp] CategoryTheory.End.one_def CategoryTheory.End.mul_def

variable {I J K : Type} {C : Type u} [Category.{v} C] [Abelian C] [Length C] {X : C}

variable [Fintype I]

private lemma decoder :
    ∃ read : Tape I → (I → ℝ), Measurable read ∧ id = read ∘ stamp := by
  apply Measurable.exists_eq_measurable_comp
  let := MeasurableSpace.comap (stamp (I := I)) inferInstance
  apply measurable_pi_iff.mpr
  intro i
  apply measurable_of_Ici
  intro a
  exact ⟨bit i a, measurable_bit _ _, by ext; simp⟩

lemma Ticket.glass (T : Ticket I X) :
    ∃ P : Glass I (End X), P T.box = 1 ∧
      (∀ i a, P (high (ax i) a) = (T.r i).high (T.m i) a) ∧
      ∀ s, rk (P s).coeHom = T.density * vol (s ⊓ T.box) := by
  obtain ⟨read, mr, e⟩ := decoder (I := I)
  let P : Glass I (End X) := {
    cut s := T.E (read ⁻¹' s.carrier)
    top := T.E.univ
    compl s := T.E.compl (mr (measurable_zone s))
    inf s t := T.E.inter (mr (measurable_zone s)) (mr (measurable_zone t)) }
  have mass (s : Zone I) : rk (P s).coeHom = T.density * vol (s ⊓ T.box) := by
    rw [show P s = T.E (read ⁻¹' s.carrier) from rfl, ← T.mass (mr (measurable_zone s)), T.measure_stamp,
      measureReal_def, Measure.map_apply measurable_stamp (mr (measurable_zone s)),
      ← Set.preimage_comp, ← e, Set.preimage_id, T.law_apply (measurable_zone s),
      ENNReal.toReal_ofReal (mul_nonneg T.density_nonneg measureReal_nonneg)]
    rfl
  refine ⟨P, ?_, ?_, mass⟩
  · have h : P T.boxᶜ = 0 := by
      apply (rk_eq_zero (P T.boxᶜ).coeHom).mp
      rw [mass, compl_inf_self]
      change T.density * volume.real (∅ : Set (I → ℝ)) = 0
      simp
    rw [P.compl, sub_eq_zero] at h
    exact h.symm
  · intro i a
    rw [← T.axis]
    apply (T.E.eventuallyEq_iff (mr (measurable_zone _)) (measurable_bit ..)).mp
    rw [← T.ica.ae_measure, T.measure_stamp, _root_.Filter.eventuallyEqSet_iff]
    rw [ae_map_iff measurable_stamp.aemeasurable]
    · apply Eventually.of_forall
      intro x
      have ex : read (stamp x) = x := congrFun e.symm x
      rw [Set.mem_preimage, ex, bit_stamp]
      rfl
    · exact (mr (measurable_zone (high (ax i) a))).iff (measurable_bit i a)

lemma exists_glass [Length.Complete C]
    (c : I → ℝ) (m : Cell I) (r : I → Rail (End X))
    (sc : ∀ i, (r i).scale = c i)
    (comm : ∀ i j a b, Commute ((r i).high (m i) a) ((r j).high (m j) b))
    (bin : ∀ i, ∃ R : Subring (End X), (r i).Binary R ∧
      ∀ j, i ≠ j → ∀ x ∈ R, ∀ a, Commute x ((r j).high (m j) a)) :
    ∃ P : Glass I (End X), P (cell c m) = 1 ∧
      (∀ i a, P (high (ax i) a) = (r i).high (m i) a) ∧
      ∀ s, rk (P s).coeHom = len X / (∏ i, c i) * vol (s ⊓ cell c m) := by
  have : c = (fun i => (r i).scale) := funext (fun i => (sc i).symm)
  subst c
  obtain ⟨E, ica, bits⟩ := Events.measurable_cube
    (fun p : I × ℝ => (r p.1).high (m p.1) p.2)
    (by intro p; unfold IsIdempotentElem; rw [Rail.high_mul, max_self])
    (fun p q => comm ..)
  exact (Ticket.glass ⟨m, r, bin, E, ica, fun i a => bits (i,a)⟩)

end Sampling
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
