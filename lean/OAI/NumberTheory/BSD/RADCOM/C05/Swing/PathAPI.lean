module

public import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Basic
public import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Path

/-!
# Ranks and degrees along a path

Ranks and degrees are consistent with those at any stage already admitting the given term,
not just arbitrarily late stages. This makes it easy to combine information about
several terms in a sufficiently late stage.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Orchard.Basic

open Energy Filter

variable {B : Blocks} {v : Dims B} {O : Orchard v} {P : O.Path}
variable (h : O.Basic) {U V : O.Term}
include h

lemma path_r (hU : P.Named U) {n : ℕ} (hu : O.Fresh (P.stage n) U) :
    O.r (P.stage n) U = P.r U := by
  obtain ⟨m, hm, _, he, _⟩ := ((eventually_ge_atTop n).and (P.realize hU)).exists
  exact (h.r_stable (P.mono hm) hu).symm.trans he

lemma path_d (hU : P.Named U) {n : ℕ} (hu : O.Fresh (P.stage n) U) :
    O.d (P.stage n) U = P.d U := by
  obtain ⟨m, hm, _, _, he⟩ := ((eventually_ge_atTop n).and (P.realize hU)).exists
  exact (h.d_stable (P.mono hm) hu).symm.trans he

lemma path_r_ext (hU : P.Named U) {n : ℕ} (hu : O.Fresh (P.stage n) U)
    {i : O.Stage} (hi : P.stage n ≤ i) : O.r i U = P.r U :=
  (h.r_stable hi hu).trans (h.path_r hU hu)

lemma path_d_ext (hU : P.Named U) {n : ℕ} (hu : O.Fresh (P.stage n) U)
    {i : O.Stage} (hi : P.stage n ≤ i) : O.d i U = P.d U :=
  (h.d_stable hi hu).trans (h.path_d hU hu)

variable (P)

lemma path_r_bot : P.r ⊥ = 0 := by
  rw [← h.path_r P.named_bot (h.fresh_bot (P.stage 0)), h.r_bot]

lemma path_r_top : P.r ⊤ = 1 := by
  rw [← h.path_r P.named_top (h.fresh_top (P.stage 0)), h.r_top]

lemma path_r_piece (a : O.Lane) : P.r (O.piece {a}) = O.w a := by
  rw [← h.path_r (P.named_piece _) (h.fresh_piece (P.stage 0) _), h.r_piece]

lemma path_r_piece_sum (s : Finset O.Lane) :
    P.r (O.piece s) = ∑ a ∈ s, O.w a := by
  rw [← h.path_r (P.named_piece _) (h.fresh_piece (P.stage 0) _), h.r_piece_sum h.toSetup]

lemma path_d_bot : P.d ⊥ = 0 := by
  rw [← h.path_d P.named_bot (h.fresh_bot (P.stage 0)), h.d_bot]

lemma path_d_top : P.d ⊤ = ∑ a, O.w a • O.g a := by
  rw [← h.path_d P.named_top (h.fresh_top (P.stage 0)), h.d_top]

lemma path_d_piece (a : O.Lane) : P.d (O.piece {a}) = O.w a • O.g a := by
  rw [← h.path_d (P.named_piece _) (h.fresh_piece (P.stage 0) _), h.d_piece]

lemma path_d_piece_sum (s : Finset O.Lane) :
    P.d (O.piece s) = ∑ a ∈ s, O.w a • O.g a := by
  rw [← h.path_d (P.named_piece _) (h.fresh_piece (P.stage 0) _), h.d_piece_sum]

variable {P}

lemma path_r_mono (hU : P.Named U) (hV : P.Named V) (hUV : U ≤ V) : P.r U ≤ P.r V := by
  obtain ⟨n, hu, hv⟩ := ((P.fresh hU).and (P.fresh hV)).exists
  rw [← h.path_r hU hu, ← h.path_r hV hv]
  exact h.r_mono _ hUV

lemma path_r_nonneg (hU : P.Named U) : 0 ≤ P.r U :=
  (h.path_r_bot P).symm.trans_le (h.path_r_mono P.named_bot hU bot_le)

lemma path_r_le (hU : P.Named U) : P.r U ≤ 1 :=
  (h.path_r_mono hU P.named_top le_top).trans_eq (h.path_r_top P)

lemma path_r_val (hU : P.Named U) (hV : P.Named V) :
    P.r (U ⊓ V) + P.r (U ⊔ V) = P.r U + P.r V := by
  obtain ⟨n, hu, hv⟩ := ((P.fresh hU).and (P.fresh hV)).exists
  rw [← h.path_r hU hu, ← h.path_r hV hv,
    ← h.path_r (P.named_inf hU hV) (h.fresh_inf hu hv),
    ← h.path_r (P.named_sup hU hV) (h.fresh_sup hu hv)]
  exact h.r_val _ _ _

lemma path_d_val (hU : P.Named U) (hV : P.Named V) :
    P.d (U ⊓ V) + P.d (U ⊔ V) = P.d U + P.d V := by
  obtain ⟨n, hu, hv⟩ := ((P.fresh hU).and (P.fresh hV)).exists
  rw [← h.path_d hU hu, ← h.path_d hV hv,
    ← h.path_d (P.named_inf hU hV) (h.fresh_inf hu hv),
    ← h.path_d (P.named_sup hU hV) (h.fresh_sup hu hv)]
  exact h.d_val hu hv

variable [LinearOrder O.Lane]

lemma path_grade (hU : P.Named U) {n : ℕ} (hu : O.Fresh (P.stage n) U) :
    O.grade (O.r (P.stage n)) U = O.grade P.r U := by
  have hm (s : Set O.Lane) :=
    h.path_r (P.named_inf hU (P.named_piece s)) (h.fresh_inf hu (h.fresh_piece _ s))
  funext a
  simp only [grade, hm]

lemma path_d_le (hU : P.Named U) :
    P.d U ≤ ∑ a, O.grade P.r U a • O.g a := by
  obtain ⟨n, hu⟩ := (P.fresh hU).exists
  rw [← h.path_d hU hu, ← h.path_grade hU hu]
  exact h.d_le hu

lemma path_grade_sum (hU : P.Named U) :
    ∑ a, O.grade P.r U a = P.r U := by
  obtain ⟨n, hu⟩ := (P.fresh hU).exists
  rw [← h.path_r hU hu, ← h.path_grade hU hu]
  exact h.grade_sum h.toSetup _ _

lemma path_grade_nonneg (hU : P.Named U) (a : O.Lane) : 0 ≤ O.grade P.r U a := by
  obtain ⟨n, hu⟩ := (P.fresh hU).exists
  rw [← h.path_grade hU hu]
  exact h.grade_nonneg h.toSetup _ _ _

lemma path_grade_le (hU : P.Named U) (a : O.Lane) : O.grade P.r U a ≤ O.w a := by
  obtain ⟨n, hu⟩ := (P.fresh hU).exists
  rw [← h.path_grade hU hu]
  exact h.grade_le h.toSetup _ _ _

end OAI.NumberTheory.BSD.RADCOM.Orchard.Basic
