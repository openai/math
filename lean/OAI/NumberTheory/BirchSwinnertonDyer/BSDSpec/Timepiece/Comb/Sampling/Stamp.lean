module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Sampling.Ticket
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Volume
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Events.Complete

/-!
The scalar measure of the joint coordinate events equals that of bits read off a Lebesgue-distributed point in the cell.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
open Function
open scoped Classical

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat FM
universe v u
open BSD.P3.Radial Filter MeasureTheory

namespace Sampling
open scoped RankMetric ENNReal
attribute [-simp] CategoryTheory.End.one_def CategoryTheory.End.mul_def

variable {I J K : Type} {C : Type u} [Category.{v} C] [Abelian C] [Length C] {X : C}

/-- High-bit tape of a point. -/
def stamp (x : I → ℝ) : Tape I := fun (i,a) => decide (a ≤ x i)

@[simp] lemma bit_stamp (x : I → ℝ) (i a) : stamp x ∈ bit i a ↔ a ≤ x i := by simp [bit,stamp]

lemma measurable_stamp : Measurable (stamp (I := I)) := by
  apply measurable_pi_iff.mpr
  rintro ⟨i,a⟩
  apply measurable_to_bool
  simpa [stamp, Set.preimage] using measurableSet_le (measurable_const (a := a))
    (measurable_pi_apply (X := fun _ => ℝ) i)

namespace Ticket
variable [Fintype I] (T : Ticket I X)

def box : Zone I := cell T.c T.m
def density : ℝ := len X / ∏ i, T.c i

private def good : Set (Set (Tape I)) :=
  {s | MeasurableSet s ∧ ∃ a, s =ᶠ[ae T.E.measure] test Finset.univ a ∧
    ∀ x ∈ T.box, stamp x ∈ s ↔ ∀ i, a i ≤ x i}

private lemma lows : ∀ᵐ w ∂T.E.measure, ∀ i, w ∈ bit i (T.lo i) := by
  apply eventually_all.mpr
  intro i
  rw [T.ica.ae_measure]
  apply (T.E.mem_ae_iff (measurable_bit ..)).mpr
  rw [T.axis]
  exact (T.r i).high_start _

private lemma good_univ : Set.univ ∈ T.good := by
  refine ⟨.univ, T.lo, ?_, ?_⟩
  · apply _root_.Filter.eventuallyEqSet_iff.mpr
    filter_upwards [T.lows] with w hw
    exact iff_of_true (Set.mem_univ _) (fun i _ => hw i)
  · exact fun x hx => iff_of_true (Set.mem_univ _) (fun i => (mem_rect.mp hx i).1)

private lemma good_bit (i a) : bit i a ∈ T.good := by
  refine ⟨measurable_bit .., fun j => if j = i then a else T.lo j, ?_, ?_⟩
  · apply _root_.Filter.eventuallyEqSet_iff.mpr
    filter_upwards [T.lows] with w hw
    constructor
    · intro h j _
      dsimp only
      split
      · subst j; exact h
      · exact hw j
    · intro h
      simpa using h i (Finset.mem_univ _)
  · intro x hx
    rw [bit_stamp]
    constructor
    · intro h j
      dsimp only
      split
      · subst j; exact h
      · exact (mem_rect.mp hx j).1
    · intro h
      simpa using h i

private lemma good_pi : IsPiSystem T.good := by
  rintro s ⟨hs, a, sa, pa⟩ t ⟨ht, b, tb, pb⟩ _
  refine ⟨hs.inter ht, fun i => max (a i) (b i), (sa.inter tb).trans ?_, ?_⟩
  · have e (i) : (bit i (a i) ∩ bit i (b i) : Set _) =ᵐ[T.E.measure] bit i (max (a i) (b i)) := by
      rw [T.ica.ae_measure]
      rw [T.E.eventuallyEq_iff ((measurable_bit ..).inter (measurable_bit ..)) (measurable_bit ..),
        T.E.inter (measurable_bit ..) (measurable_bit ..), T.axis, T.axis, T.axis, Rail.high_mul]
    apply _root_.Filter.eventuallyEqSet_iff.mpr
    filter_upwards [eventually_all.mpr e] with w hw
    have k (i) : w ∈ bit i (max (a i) (b i)) ↔ w ∈ bit i (a i) ∧ w ∈ bit i (b i) :=
      eq_iff_iff.mp (hw i).symm
    simp [test,k,forall_and]
  · intro x hx
    simp [pa x hx, pb x hx, forall_and]

private lemma generate : (inferInstance : MeasurableSpace (Tape I)) =
    MeasurableSpace.generateFrom T.good := by
  apply le_antisymm
  · refine Events.cube_generate.le.trans (MeasurableSpace.generateFrom_mono ?_)
    rintro _ ⟨⟨i, a⟩, rfl⟩
    exact T.good_bit i a
  · exact MeasurableSpace.generateFrom_le (fun _ h => h.1)

lemma density_nonneg : 0 ≤ T.density :=
  div_nonneg (len_nonneg _) (Finset.prod_nonneg (fun _ _ => (T.pos _).le))

def law : Measure (I → ℝ) :=
  ENNReal.ofReal T.density • volume.restrict T.box.carrier

lemma law_apply {s} (hs : MeasurableSet s) :
    T.law s = ENNReal.ofReal (T.density * volume.real (s ∩ T.box.carrier)) := by
  rw [law, Measure.smul_apply, Measure.restrict_apply hs, ENNReal.ofReal_mul T.density_nonneg,
    box, ofReal_measureReal ((measure_mono Set.inter_subset_right).trans_lt
      (volume_zone_lt (bdd_cell T.c T.m))).ne, smul_eq_mul]

private lemma mass_good (s) (hs : s ∈ T.good) :
    T.E.measure s = (T.law.map stamp) s := by
  obtain ⟨hs, a, hae, hx⟩ := hs
  have box : (stamp ⁻¹' s ∩ T.box.carrier) =
      (rect (fun i => max (a i) (T.lo i)) T.hi).carrier := by
    ext x
    constructor
    · rintro ⟨ha, hb⟩
      apply mem_rect.mpr
      intro i
      have k := mem_rect.mp hb i
      exact ⟨max_le ((hx x hb).mp ha i) k.1, k.2⟩
    · intro h
      have hb : x ∈ T.box := mem_rect.mpr (fun i => by
        have k := mem_rect.mp h i
        exact ⟨(max_le_iff.mp k.1).2, k.2⟩)
      exact ⟨(hx x hb).mpr (fun i => (max_le_iff.mp (mem_rect.mp h i).1).1), hb⟩
  rw [Measure.map_apply measurable_stamp hs, T.law_apply (measurable_stamp hs), box,
    ← vol, vol_rect, density,
    measure_congr hae, ← ofReal_measureReal (measure_ne_top T.E.measure _), T.measure_test,
    Finset.prod_div_distrib]
  congr 1
  ring

/-- Joint event law is the cell distribution stamped on the bits. -/
lemma measure_stamp : T.E.measure = T.law.map stamp :=
  ext_of_generate_finite _ T.generate T.good_pi T.mass_good (T.mass_good _ T.good_univ)

end Ticket
end Sampling
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
