module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Air.AirQuiet
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.VerticalSystem.ObserveAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template.Regular
public import OAI.NumberTheory.Langlands.Study.StudyWittModule
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Lambda
public import OAI.NumberTheory.Langlands.Digit.DABasic

/-!
# Template-informed packet tests
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

namespace Air

open Real Set
open scoped NNReal
open Measurements Digit BLine Filter
open scoped Topology

variable {p : ℕ} [Fact p.Prime] {D : Type} [AddCommGroup D] {r : Range}
local notation "Gr" => Tilt p (Cp p)
variable {S : Study (Tilt p (Cp p))} {V : Set (BLine (Tilt p (Cp p)))}

open MeasureTheory Template VerticalSystem

lemma integrable (w : Wave r) : Integrable (fun q : Plane => w.cut q.re) (Λ Plane) := by
  let A := {q : Plane | r.lo/2 ≤ q.re}
  have ca : IsClosed A := isClosed_le continuous_const Complex.continuous_re
  have m := Λ_lt_top (show 0 ∉ closure A by rw [ca.closure_eq]; exact (half_pos r.pos).not_ge)
  obtain ⟨B,hB⟩ := w.cut_upper
  have k : Integrable (A.indicator (fun _ => B)) (Λ Plane) :=
    (integrable_indicator_iff ca.measurableSet).mpr (integrableOn_const m.ne)
  refine k.mono' (w.cut_lip.choose_spec.continuous.comp Complex.continuous_re).aestronglyMeasurable
    (.of_forall fun q => ?_)
  rw [Real.norm_of_nonneg (w.cut_nonneg _)]
  by_cases h : q ∈ A
  · rw [indicator_of_mem h]; exact hB _
  · rw [indicator_of_notMem h,w.cut_low (le_of_not_ge h)]

variable {N : Type} [Nontrivial N] [VerticalSystem] [Finite D]
  {c : LocalScene p N} {R : Reserve c.frame c.reader}
variable (a : Apt N) (h : V ⊆ S.region) (hc : Compatible c R)

def Note.split (x : Note p D Gr r) (z : Gr) :=
  c.D.record (0,0) id ⊔ c.test a 0 (x.wire z) (fun q => x.w.cut q.re)

lemma split (xs : List (Note p D Gr r)) (x) (z) :
    cutRows c a 0 (x :: xs) z = cutRows c a 0 xs z ⊔ x.split a z := by
  simp only [cutRows,putHeat,Note.split,List.mem_cons,iSup_or,iSup_sup_eq,iSup_iSup_eq_left]
  ac_rfl

variable [ObserveAPI]
include h hc

lemma note_info (x : Note p D Gr r) (hx : Analytic S V x) :
    R.Informed S V (fun z => (x.split (c := c) a z).val) := by
  have hl := fun i : D =>
    (hx (DA.ι p i)).lift (DA.ofCoeff_surjective p x.k)
  choose y reg k using hl
  have e (z : Gr) : x.wire z = Measurements.Reading.digit x.k (fun i => y i z) :=
    Digit.Row.reading_digit _ (fun i => k i z)
  let f (i : D × Fin x.k) (z : Gr) : Gr := ((y i.1 z).coeff i.2)
  apply Reserve.Testable.informed _ (finite_range f)
  · rintro _ ⟨i,rfl⟩; exact (reg i.1).wRegOn h _
  have hb := hc.testable_digit a 0 x.k (fun z i => y i z) x.w.cut_depth
    (by simpa using! (integrable x.w).pos_part)
    (allow := observations (range f) id)
    (fun i j hj n => ⟨_, ⟨⟨i,⟨j,hj⟩⟩,rfl⟩, n,rfl⟩)
  simp only [Note.split,e]
  simpa only [Apt.site_zero] using! hb

lemma info [TestAPI] [Literal.Helpers] (xs : List (Note p D Gr r)) (hx : ∀ x ∈ xs, Analytic S V x) :
    R.Informed S V (fun z => (c.packet a 0 (packet xs z)).val) := by
  simp only [← air]
  induction xs with
  | nil =>
    have e (z : Gr) : cutRows (r := r) (D := D) c a 0 [] z = putHeat c a D 0 r.base := by
      simp [cutRows]
    simp only [e]
    exact Reserve.Informed.const hc.law _
  | cons x xs ih =>
    simp only [split]
    exact (ih fun _ h => hx _ (List.mem_cons_of_mem _ h)).mul
      (note_info a h hc x (hx _ List.mem_cons_self)) hc.law

end Air
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
