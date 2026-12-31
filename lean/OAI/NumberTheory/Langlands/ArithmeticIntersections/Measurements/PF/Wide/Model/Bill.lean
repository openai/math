module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide.Model.Tariffs

/-!
# Manuscript leakage charge
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide.Model

open MeasureTheory Classical

variable {I J W : Type} (m : Model I J W) (i : I) (s : Finset J) (t : Bool → J → ℝ)

/-- Max tariff, or 0 when no active clauses (using nonnegative tariffs). -/
def high (sg : Bool) : ℝ :=
  if h : s.Nonempty then s.sup' h (t sg) else 0

/-- Least tariff on clauses strictly below records, or max tariff.

Equivalent min with `high` as fallback in every entry; nonempty clause
type (even if no active clause).
-/
def bill (q : Plane) : ℝ :=
  ⨅ j, if j ∈ s ∧ m.clause i j q < m.g q then rates t j q else high s t (sign q)

def billFee : ℝ := ∫ q in {q | m.g q ≤ m.head i q}, m.bill i s t q ∂Λ Plane

lemma le_high (sg) {j} (hj : j ∈ s) : t sg j ≤ high s t sg := by
  rw [high,dite_eq_left (show s.Nonempty from ⟨_,hj⟩)]
  exact Finset.le_sup' _ hj

lemma high_nonneg (ht : ∀ x j, 0 ≤ t x j) (sg) : 0 ≤ high s t sg := by
  by_cases h : s.Nonempty
  · obtain ⟨j,hj⟩ := h; exact (ht _ _).trans (le_high s t sg hj)
  simp [high,h]

variable [Nonempty J] (ht : ∀ x j, 0 ≤ t x j)
include ht

lemma bill_nonneg (q) : 0 ≤ m.bill i s t q :=
  le_ciInf fun j => by split; exact ht _ _; exact high_nonneg s t ht _

lemma ink_le_bill
    (hs : ∀ q, m.g q ≤ m.head i q → ∀ j, m.clause i j q ≤ m.head i q → j ∈ s) (q) :
    m.ink i t q ≤ ({q | m.g q ≤ m.head i q} : Set Plane).indicator (m.bill i s t) q := by
  apply m.ink_le i t (Set.indicator_nonneg (fun q _ => m.bill_nonneg i s t ht q) q)
  rintro j ⟨hq,hj,h⟩
  rw [Set.indicator_of_mem (show q ∈ {q | m.g q ≤ m.head i q} from hq)]
  refine le_ciInf fun k => ?_
  split
  · rename_i hk; exact h k hk.2
  exact le_high s t _ (hs q hq _ hj)

variable [Finite W] [Nonempty W] [Fintype J]

omit ht [Nonempty J] in
lemma measurable_bill : Measurable (m.bill i s t) := by
  refine Measurable.iInf fun j => Measurable.ite ?_ (measurable_rates t j) ?_
  · exact (show MeasurableSet {_q : Plane | j ∈ s} by by_cases h : j ∈ s <;> simp [h]).inter
      (measurableSet_lt (m.continuous_clause i j).measurable m.continuous_g.measurable)
  · unfold sign
    simp only [apply_ite (high _ _)]
    exact Measurable.ite (measurableSet_lt Complex.measurable_im measurable_const)
      measurable_const measurable_const

variable (hi : m.h i < 0)
include hi

lemma integrableOn_bill :
    IntegrableOn (m.bill i s t) {q | m.g q ≤ m.head i q} (Λ Plane) := by
  have fin : Λ Plane {q | m.g q ≤ m.head i q} ≠ ⊤ := by
    simpa [aperture] using (m.aperture_lt (i := i) (d := 0) (by simpa using hi)).ne
  obtain ⟨b,h⟩ := Finite.bddAbove_range (high s t)
  refine (integrableOn_const (C := b) fin).integrable.mono'
    (m.measurable_bill ..).aestronglyMeasurable (Filter.Eventually.of_forall fun q => ?_)
  rw [Real.norm_of_nonneg (m.bill_nonneg i s t ht q)]
  refine le_trans ?_ (h (Set.mem_range_self (sign q)))
  let j : J := ofNonempty
  refine ciInf_le_of_le (Finite.bddBelow_range _) j ?_
  split
  · rename_i hj; exact le_high s t _ hj.1
  exact le_rfl

lemma permits_bill_signed
    (hs : ∀ q, m.g q ≤ m.head i q → ∀ j, m.clause i j q ≤ m.head i q → j ∈ s)
    (active : Bool → Finset J)
    (ha : ∀ q, m.g q ≤ m.head i q → ∀ j, m.clause i j q ≤ m.head i q →
      j ∈ active (sign q))
    {L} (hL : 1 ≤ L)
    (he : (∑ x, ∑ j ∈ active x, Real.exp (-t x j)) ≤ L) :
    m.Permits i L (m.billFee i s t) := by
  have h : m.leakage i t ≤ m.billFee i s t := by
    have ms := measurableSet_le m.continuous_g.measurable (m.continuous_head i).measurable
    rw [billFee,← integral_indicator ms]
    exact integral_mono (m.integrable_ink i t ht hi)
      ((integrable_indicator_iff ms).mpr (m.integrableOn_bill i s t ht hi))
      (m.ink_le_bill i s t ht hs)
  refine ⟨hL,fun ε hε => ?_⟩
  obtain ⟨v,hv,hl,g⟩ := (permits_of_signed hi hL active ha ht he).2 ε hε
  exact ⟨v,hv,hl,g.trans (add_le_add h le_rfl)⟩

lemma permits_bill {active} (ha : m.Live active) :
    m.Permits i (factor (active i) t) (m.billFee i (active i) t) := by
  have hs q (_ : m.g q ≤ m.head i q) j (hj : m.clause i j q ≤ m.head i q) : j ∈ active i := by
    by_contra hn; exact hj.not_gt (ha i j hn q)
  exact m.permits_bill_signed i _ t ht hi hs (fun _ => active i) hs
    (le_max_left ..) (le_max_right ..)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide.Model
