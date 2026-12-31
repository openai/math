module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tiny.Aisle

/-! # Pasting modulo measurable sets -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tiny
open MeasureTheory Filter LMS
open scoped Topology
variable {C : Ac.{0}} [Tensor C] [Rows C]
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {L : Ω → LMS C} {S : LMS C} (d : Disintegration S μ L)

namespace Aisle
open scoped Classical
open Set

def Pastes (s : Set Ω) : Prop :=
  ∀ ⦃A⦄ ⦃f g : ∀ i, L i A⦄, Aisle d f → Aisle d g → Aisle d (fun i => if i ∈ s then f i else g i)

variable {d} {s t : Set Ω}

/-- Pasting scalar sections suffices. -/
theorem scalar
    (h : ∀ (A : Row C) (u v : ℝ),
      Aisle d (fun i => shift (0 : L i A) (if i ∈ s then u else v))) :
    Pastes d s := by
  intro A f g hf hg n
  let t : ℝ := n
  have k (u v : ℝ) (hu : |u| ≤ t) (hv : |v| ≤ t) :
      d.Represents (fun i => shift (0 : L i A) (if i ∈ s then u else v)) := by
    obtain ⟨_,hk⟩ := h A u v n
    refine ⟨_,hk.congr (.of_forall fun i => ?_)⟩
    have a : |(if i ∈ s then u else v)| ≤ t := by split <;> assumption
    exact chop_eq_self (shift_mono le_rfl (abs_le.mp a).1) (shift_mono le_rfl (abs_le.mp a).2)

  have hn : |t| ≤ t := (abs_of_nonneg (by unfold t; positivity)).le
  have hn' : |-t| ≤ t := (abs_neg _).le.trans hn
  have r := ((hf n).rel_lift.inf (k _ _ hn hn').rel_lift).sup
    ((hg n).rel_lift.inf (k _ _ hn' hn).rel_lift)
  refine ⟨_, r.congr (.of_forall fun i => ?_)⟩
  by_cases hi : i ∈ s
  · simp only [ite_eq_left hi]
    have : chop 0 (f i) n ≤ shift 0 t := chop_le _ _ (by positivity)
    rw [inf_eq_left.mpr this]
    exact sup_eq_left.mpr (inf_le_right.trans (le_chop ..))
  · simp only [ite_eq_right hi]
    have : chop 0 (g i) n ≤ shift 0 t := chop_le _ _ (by positivity)
    rw [inf_eq_left.mpr this]
    exact sup_eq_right.mpr (inf_le_right.trans (le_chop ..))

theorem pastes_empty : Pastes d ∅ := fun _ _ _ _ h => by simpa

theorem pastes_compl (hs : Pastes d s) : Pastes d sᶜ := by
  intro _ _ _ hf hg
  simpa using hs hg hf

theorem pastes_union (hs : Pastes d s) (ht : Pastes d t) : Pastes d (s ∪ t) := by
  intro _ _ _ hf hg
  simpa only [mem_union, ite_or] using hs hf (ht hf hg)

theorem pastes_iUnion {s : ℕ → Set Ω} (hs : ∀ n, Pastes d (s n)) :
    Pastes d (⋃ n, s n) := by
  have h (n) : Pastes d (⋃ k < n, s k) := by
    induction n with
    | zero => simpa using (pastes_empty (d := d))
    | succ n ih =>
      rw [biUnion_lt_succ]
      exact pastes_union ih (hs n)
  intro _ _ _ hf hg
  apply limits (fun n => h n hf hg)
  refine .of_forall fun i => tendsto_const_nhds.congr' ?_
  by_cases hi : i ∈ ⋃ n, s n
  · obtain ⟨k,hk⟩ := mem_iUnion.mp hi
    filter_upwards [eventually_gt_atTop k] with n hn
    have : i ∈ ⋃ k < n, s k := mem_iUnion₂.mpr ⟨k, hn,hk⟩
    simp only [ite_eq_left hi, ite_eq_left this]
  · refine .of_forall fun n => ?_
    have : i ∉ ⋃ k < n, s k := fun e => by
      obtain ⟨k,_,hk⟩ := mem_iUnion₂.mp e
      exact hi (mem_iUnion.mpr ⟨k,hk⟩)
    simp only [ite_eq_right hi, ite_eq_right this]

@[implicit_reducible]
def events (d : Disintegration S μ L) : MeasurableSpace Ω :=
  ⟨Pastes d,pastes_empty,fun _ => pastes_compl,fun _ => pastes_iUnion⟩

theorem pastes_null (h : (inferInstance : MeasurableSpace Ω) ≤ events d)
    (hs : NullMeasurableSet s μ) : Pastes d s := by
  obtain ⟨t,ht,hst⟩ := hs
  have pt : Pastes d t := h _ ht
  intro A f g hf hg
  apply (pt hf hg).congr
  filter_upwards [hst] with i hi
  change (i ∈ s) = (i ∈ t) at hi
  simp only [hi]

end Aisle
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tiny
