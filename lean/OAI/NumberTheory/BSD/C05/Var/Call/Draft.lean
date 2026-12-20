module

public import OAI.NumberTheory.BSD.C05.Var.Call.Interval
public import OAI.NumberTheory.BSD.C05.Energy.Limit.Draft
public import OAI.NumberTheory.BSD.C05.Var.Call.Lanewise
import OAI.NumberTheory.BSD.C05.Energy.PaintNorm

@[expose] public noncomputable section

open OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.C05.Variation.Canvas

open Paints

variable {P : Paint} (C : Canvas P)

/-- A common bound on both signs of the lane slopes. -/
def envelope : P.Swatch := (∑ i, ‖C.g i‖) • 1

lemma envelope_nonneg : 0 ≤ C.envelope :=
  P.smul_one_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)

lemma g_le (i) : C.g i ≤ C.envelope :=
  P.le_smul_one (Finset.single_le_sum (f := fun j => ‖C.g j‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ i))

lemma neg_g_le (i) : -C.g i ≤ C.envelope :=
  P.le_smul_one (by
    rw [norm_neg]
    exact Finset.single_le_sum (f := fun j => ‖C.g j‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ i))

lemma d_le_len (U) : C.d U ≤ len (C.cut U) • C.envelope := by
  obtain ⟨b,hb,_,hs,hle⟩ := C.d_le U
  rw [← hs, Finset.sum_smul]
  exact hle.trans (Finset.sum_le_sum fun i _ => P.smul_mono_right (hb i) (C.g_le i))

lemma d_sub_le (U) :
    C.d U - C.d ⊤ ≤ (total C.L - len (C.cut U)) • C.envelope := by
  obtain ⟨b,_,hb,hs,hle⟩ := C.d_le U
  apply (sub_le_sub_right hle _).trans
  rw [d_top, mass_eq, ← hs, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    Finset.sum_smul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← sub_smul, ← neg_sub (C.w i) (b i), neg_smul, ← smul_neg]
  exact P.smul_mono_right (sub_nonneg.mpr (hb i)) (C.neg_g_le i)

lemma d_dot_nonpos {X} (hX : 0 ≤ X) (h : ∀ i, X ⬝ₘ C.g i ≤ 0) (U) :
    X ⬝ₘ C.d U ≤ 0 := by
  obtain ⟨b,hb,_,_,hle⟩ := C.d_le U
  refine (P.dot_mono_right hX hle).trans ?_
  rw [Paint.dot_sum_right]
  simp only [Paint.dot_smul_right]
  exact Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hb i) (h i)

lemma d_total_bound (U) : C.d U ≤ total C.L • C.envelope :=
  (C.d_le_len U).trans (P.smul_mono_left (len_le_total _) C.envelope_nonneg)

/-- Presentation matrix degree data. -/
def draft : MDraft P C.L C.Cut where
  cut := C.cut
  d := C.d
  d_bot := C.d_bot
  d_le_bot {U} h := by simpa [h] using C.d_le_len U
  d_le_top {U} h := sub_nonpos.mp (by simpa [h] using C.d_sub_le U)
  supermod U V := (C.d_split U V).ge
  bdd := ⟨_, C.d_total_bound⟩

lemma draft_cut : C.draft.cut = C.cut := rfl

lemma draft_d : C.draft.d = C.d := rfl

/-! ### Calls on literal intervals -/

lemma draft_callBetween (X A B) : C.draft.callBetween X A B = C.call A B X := by
  funext s
  simp only [MDraft.callBetween, call, draft_d, draft_cut, len_cut, Paint.dot_sub_right]

variable {X : P.Swatch} {A B U : C.Cut}

lemma le_call (hX : 0 ≤ X) (ha : A ≤ U) (hb : U ≤ B) (s : ℝ) :
    X ⬝ₘ (C.d U - C.d A) - s * (C.r 0 U - C.r 0 A) ≤ C.call A B X s := by
  simpa only [draft_d, draft_cut, len_cut, draft_callBetween, Paint.dot_sub_right] using
    C.draft.le_callBetween hX ha hb s

lemma call_le {s b : ℝ} (hab : A ≤ B)
    (h : ∀ U, A ≤ U → U ≤ B → X ⬝ₘ (C.d U - C.d A) - s * (C.r 0 U - C.r 0 A) ≤ b) :
    C.call A B X s ≤ b := by
  rw [← draft_callBetween]
  refine C.draft.callBetween_le hab ?_
  simpa only [draft_d, draft_cut, len_cut, Paint.dot_sub_right] using h

lemma call_nonneg (hX : 0 ≤ X) (hab : A ≤ B) (s : ℝ) : 0 ≤ C.call A B X s := by
  simpa using C.le_call hX le_rfl hab s

end OAI.NumberTheory.BSD.C05.Variation.Canvas
