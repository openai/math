module
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Length
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.TenSheet

public import OAI.NumberTheory.BSD.RADCOM.C11.Score.ColumnLemmas
public import OAI.NumberTheory.BSD.RADCOM.C11.Score.PowerLemmas
public import OAI.NumberTheory.BSD.RADCOM.Selector.Stack
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Tensors
public import OAI.NumberTheory.BSD.RADCOM.C06.Label.Restrict
public import OAI.NumberTheory.BSD.RADCOM.C11.GradeStep.Weighted

/-!
# Assigning point values to stack components

The event projectors are selectors on preimages. Law restricted to a box
is the weighted law with weights the component lengths. Compatible with
tensor powers.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Stack
open MeasureTheory
open scoped Classical

variable {C : Sheet}
variable {γ : Type} {α : Type*} [MeasurableSpace α] [Nonempty α]
section
variable [C.Length] [C.Ranked]
section
variable [Finite γ]
variable (s : C.Stack γ) (x : γ → α)

def points : Label s.total.End α := s.label (fun i => Label.const _ (x i))

lemma proj_points {E : Set α} (h : MeasurableSet E) :
    (s.points x).proj E = (s.selector (x ⁻¹' E)).arr := by
  rw [points, proj_label, arr_selector]
  simp [Label.proj_const _ h]

lemma stable_points_box (U : γ → C.Cut) : (s.points x).Stable (s.box U) where
  le_full := s.box_le_full _
  map_le E := by
    by_cases h : MeasurableSet E
    · rw [proj_points s x h]
      exact (s.stable_selector_box U).map_le _
    · simp [Label.proj_nonmeas _ h]

lemma proj_points_inc (i : γ) {E : Set α} (h : MeasurableSet E) :
    (s.points x).proj E ⊚ s.inc i =
      if x i ∈ E then s.inc i else (s.part i).zero s.total := by
  rw [proj_points s x h, selector_inc]
  simp
end

section
open OAI.NumberTheory.HeckeWeil.AR
variable [Fintype γ] (s : C.Stack γ) (x : γ → α)

lemma atoms_points : Atoms (s.points x).law (fun i => (s.part i).rk) x where
  nonneg _ := Ob.rk_nonneg _
  eqn := by simp [points, law_label, Label.law_const, Ob.Hom.rr_eq]

lemma atoms_sub_box [C.Reg] {U : γ → C.Cut} (hu : ∀ i, U i ≤ (s.part i).full) :
    Atoms ((s.points x).sub (s.box U)).law (fun i => len (U i)) x where
  nonneg _ := Cut.len_nonneg _
  eqn := by
    ext E h
    rw [Measure.finsetSum_apply, ← ofReal_measureReal (measure_ne_top _ _),
      Label.law_sub_real (s.stable_points_box x U) h, Label.cut, s.proj_points x h,
      ← Selector.cut, cut_selector, ← box_inf,
      s.len_box (fun i => inf_le_left.trans (hu i)),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => Cut.len_nonneg _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hx : x i ∈ E <;> simp [Measure.dirac_apply' _ h, hx, inf_eq_left.mpr (hu i)]

end

end

variable [C.Tensor]
open Arr

private lemma ten_zero_aux {I : Type} [Fintype I] (f : I → C.Arr) {X Y : I → C.Ob}
    (hf : ∀ i, f i :ₒ X i ⟶ Y i) {i} (h : f i = (X i).zero (Y i)) :
    Finset.univ.ten f = (Finset.univ.ten X).zero (Finset.univ.ten Y) := by
  suffices ∀ l : List I, i ∈ l → l.ten f = (l.ten X).zero (l.ten Y) from
    this Finset.univ.toList (by simp)
  intro l
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.mem_cons, List.ten_cons, List.ten_cons, List.ten_cons]
    rintro (rfl | hl)
    · have hon := list_ten_on (l := l) (fun i _ => hf i)
      rw [h, zero_mul_arr, hon.src, hon.tgt]
    · rw [ih hl, mul_zero_arr, (hf j).src, (hf j).tgt]

variable [Finite γ] (s : C.Stack γ) (x : γ → α)
variable [C.Length] [C.Complete] [C.Rectangle] [C.ProductLength] [StandardBorelSpace α]

lemma power_points (I : Type) [Fintype I] :
    ((s.points x).power I).Same ((s.word I).points (fun a => x ∘ a)) := by
  refine Label.Same.of_proj_pi (fun E h => ?_)
  refine (s.word I).inc_ext (Label.on_proj ..) (Label.on_proj ..) (fun a => ?_)
  rw [proj_points_inc _ _ _ (.univ_pi h), Label.proj_power _ h]
  unfold word
  rw [tensors_inc, ten_comp_ten (by simp)]
  split
  · rename_i hx
    exact Finset.ten_congr rfl (fun i _ =>
      (s.proj_points_inc x (a i) (h i)).trans (ite_eq_left (hx i (Set.mem_univ i))))
  · rename_i hx
    simp only [Set.mem_pi, Set.mem_univ, forall_const, Function.comp_apply, not_forall] at hx
    obtain ⟨i,hi⟩ := hx
    rw [tensors_part, tensors_total]
    exact ten_zero_aux _ (fun i => (Label.on_proj ..).comp (s.inc_on _))
      ((s.proj_points_inc x (a i) (h i)).trans (ite_eq_right hi))

end OAI.NumberTheory.BSD.RADCOM.Sheet.Stack
