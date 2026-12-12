module

public import OAI.NumberTheory.EffectiveVojta.Transfer.DominatingDensity
public import Mathlib.MeasureTheory.OuterMeasure.OfAddContent

/-!
# Loeb measure

Carathéodory extension (via Mathlib `AddContent.measure`) of the standard
part of the mean, localized to a density. Spots are the places where
the density is strictly positive. A generating Boolean algebra comes
from cost indicators.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Loeb

namespace Density

open Set MeasureTheory
open scoped ENNReal Classical

variable {R A P : Type*}
  [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup A] [Lattice A] [IsOrderedAddMonoid A] [Module R A]
variable {L : Costs R A P} (D : Density L) {x y : A}

structure Spot where
  place : P
  pos : 0 < L.eval place D.d

lemma ctrl : Controlled D.d D.d := .self D.nonneg

lemma limited (hx : Controlled D.d x) : Limited (L.mean x) :=
  modest_one_iff.mp ((hx.modest _ L.mean_mono).trans D.finite.modest_one)

lemma eq_zero (hx : Controlled D.d x) {v : P} (hv : L.eval v D.d ≤ 0) : L.eval v x = 0 := by
  obtain ⟨n, hn⟩ := hx.modest _ (L.eval_mono v)
  rw [le_antisymm hv (L.eval_nonneg D.nonneg v), mul_zero, abs_nonpos_iff] at hn
  exact hn

lemma le (hx : Controlled D.d x) (hy : Controlled D.d y)
    (h : ∀ v : D.Spot, L.eval v.place x ≤ L.eval v.place y) : x ≤ y := by
  refine L.le.mpr fun v => ?_
  rcases lt_or_ge 0 (L.eval v D.d) with hv | hv
  · exact h ⟨v, hv⟩
  · rw [D.eq_zero hx hv, D.eq_zero hy hv]

structure Indicator (s : Set D.Spot) (x : A) : Prop where
  ctrl : Controlled D.d x
  eval : ∀ v : D.Spot, L.eval v.place x = if v ∈ s then L.eval v.place D.d else 0

lemma zero : D.Indicator ∅ 0 := ⟨.zero, by simp⟩

lemma one : D.Indicator univ D.d := ⟨D.ctrl, by simp⟩

def events : Set (Set D.Spot) := {s | ∃ x, D.Indicator s x}

variable {D} {s t : Set D.Spot}

lemma Indicator.mem (hx : D.Indicator s x) : s ∈ D.events := ⟨x, hx⟩

lemma Indicator.unique (hx : D.Indicator s x) (hy : D.Indicator s y) : x = y :=
  le_antisymm (D.le hx.ctrl hy.ctrl fun v => by rw [hx.eval, hy.eval])
    (D.le hy.ctrl hx.ctrl fun v => by rw [hx.eval, hy.eval])

lemma Indicator.nonneg (hx : D.Indicator s x) : 0 ≤ x := by
  refine D.le .zero hx.ctrl fun v => ?_
  rw [map_zero, hx.eval]
  split
  · exact v.pos.le
  · exact le_rfl

lemma Indicator.mem_iff (hx : D.Indicator s x) (v : D.Spot) :
    v ∈ s ↔ 0 < L.eval v.place x := by
  by_cases h : v ∈ s <;> simp [hx.eval v, h, v.pos]

lemma Indicator.add (hx : D.Indicator s x) (hy : D.Indicator t y) (h : Disjoint s t) :
    D.Indicator (s ∪ t) (x + y) := by
  refine ⟨hx.ctrl.add hy.ctrl, fun v => ?_⟩
  by_cases hs : v ∈ s
  · have ht : v ∉ t := disjoint_left.mp h hs
    simp [hx.eval, hy.eval, hs, ht]
  · simp [hx.eval, hy.eval, hs]

variable (D)

lemma pos_event (b : A) : {v : D.Spot | 0 < L.eval v.place b} ∈ D.events := by
  obtain ⟨x, hx⟩ := L.clip D.d b
  refine ⟨x, ?_, fun v => by simp [hx]⟩
  refine ⟨1, ?_⟩
  rw [one_smul, L.abs_le_iff]
  intro v
  have hd := L.eval_nonneg D.nonneg v
  rw [hx]
  split
  · exact (abs_of_nonneg hd).le
  · rwa [abs_zero]

lemma isSetRing : IsSetRing D.events where
  empty_mem := D.zero.mem
  union_mem := by
    rintro s t ⟨x, hx⟩ ⟨y, hy⟩
    have e : s ∪ t = {v : D.Spot | 0 < L.eval v.place (x + y)} := by
      ext v
      rw [mem_union, mem_ofPred_eq, map_add, hx.eval, hy.eval]
      by_cases hs : v ∈ s <;> by_cases ht : v ∈ t <;> simp [hs, ht, v.pos]
    rw [e]
    exact D.pos_event _
  sdiff_mem := by
    rintro s t ⟨x, hx⟩ ⟨y, hy⟩
    have e : s \ t = {v : D.Spot | 0 < L.eval v.place (x - y)} := by
      ext v
      rw [mem_sdiff, mem_ofPred_eq, map_sub, hx.eval, hy.eval, sub_pos]
      by_cases hs : v ∈ s <;> by_cases ht : v ∈ t <;> simp [hs, ht, v.pos, v.pos.le]
    rw [e]
    exact D.pos_event _

lemma compact {s : ℕ → Set D.Spot} (hs : ∀ n, s n ∈ D.events) (h : Antitone s)
    (hn : ∀ n, (s n).Nonempty) : (⋂ n, s n).Nonempty := by
  choose b hb using hs
  obtain ⟨v, hv⟩ := L.satPlace b fun n => by
    obtain ⟨w, hw⟩ := hn n
    exact ⟨w.place, fun i hi => ((hb i).mem_iff w).mp (h hi.le hw)⟩
  have hd : 0 < L.eval v D.d := lt_of_not_ge fun he => (hv 0).ne' (D.eq_zero (hb 0).ctrl he)
  exact ⟨⟨v, hd⟩, mem_iInter.mpr fun i => ((hb i).mem_iff _).mpr (hv i)⟩

def mass (s : Set D.Spot) : ℝ≥0∞ :=
  if h : ∃ x, D.Indicator s x then ENNReal.ofReal (st (L.mean h.choose)) else 0

lemma mass_eq (hx : D.Indicator s x) : D.mass s = ENNReal.ofReal (st (L.mean x)) := by
  have h : ∃ y, D.Indicator s y := ⟨x, hx⟩
  rw [mass, dite_eq_left h, h.choose_spec.unique hx]

def content : AddContent ℝ≥0∞ D.events :=
  D.isSetRing.addContent_of_union D.mass (by simp [D.mass_eq D.zero]) (by
    rintro s t ⟨x, hx⟩ ⟨y, hy⟩ h
    rw [D.mass_eq (hx.add hy h), D.mass_eq hx, D.mass_eq hy, map_add,
      (D.limited hx.ctrl).st_add (D.limited hy.ctrl),
      ENNReal.ofReal_add (st_nonneg (L.mean_nonneg hx.nonneg)) (st_nonneg (L.mean_nonneg hy.nonneg))])

open Filter in
lemma sigma : D.content.IsSigmaSubadditive := by
  refine isSigmaSubadditive_of_addContent_iUnion_eq_tsum D.isSetRing fun _ hf =>
    addContent_iUnion_eq_sum_of_tendsto_zero D.isSetRing D.content ?_ ?_ hf
  · rintro s ⟨x, hx⟩
    change D.mass s ≠ ∞
    rw [D.mass_eq hx]
    exact ENNReal.ofReal_ne_top
  · intro s hs h he
    obtain ⟨n, hn⟩ : ∃ n, s n = ∅ := by
      by_contra! hn
      exact (D.compact hs h hn).ne_empty he
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop n).mono fun i hi => ?_)
    have hi' : s i = ∅ := subset_empty_iff.mp (hn ▸ h hi)
    simp [hi']

instance : MeasurableSpace D.Spot := MeasurableSpace.generateFrom D.events

lemma measurableSet (hs : s ∈ D.events) : MeasurableSet s :=
  MeasurableSpace.measurableSet_generateFrom hs

/-- The (uncompleted) Loeb measure. -/
def μ : Measure D.Spot :=
  D.content.measure D.isSetRing.isSetSemiring le_rfl D.sigma

lemma measure_eq (hx : D.Indicator s x) : D.μ s = ENNReal.ofReal (st (L.mean x)) :=
  (D.content.measure_eq D.isSetRing.isSetSemiring rfl D.sigma hx.mem).trans (D.mass_eq hx)

lemma real_eq (hx : D.Indicator s x) : D.μ.real s = st (L.mean x) := by
  rw [Measure.real, D.measure_eq hx, ENNReal.toReal_ofReal (st_nonneg (L.mean_nonneg hx.nonneg))]

instance : IsFiniteMeasure D.μ where
  measure_univ_lt_top := by rw [D.measure_eq D.one]; exact ENNReal.ofReal_lt_top

end Density

end OAI.NumberTheory.EffectiveVojta.Transfer.Loeb
