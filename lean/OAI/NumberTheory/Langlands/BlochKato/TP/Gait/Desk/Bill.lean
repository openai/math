module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Drive

/-!
# Cofinality of pages
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait

open Scale Studio CX REC Filter

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
open CX.Stream

namespace Desk

open Analysis.Langlands

variable {d : Desk K} (I : Batch) {k m : ℕ → ℕ}

lemma Valid.first_window (v : d.Valid) : firstPlace d.S ∈ window d.S := by
  rw [firstPlace, dite_eq_left v.openWindow]
  exact v.openWindow.choose_spec

open scoped Classical in
lemma Valid.first (v : d.Valid) : firstPlace d.S ∈ d.S :=
  (Finset.mem_erase.mp v.first_window).2

lemma Valid.window_width (v : d.Valid) (x : ℕ) : 0 ≤ HB.const I (d.width x) := by
  rw [← map_zero (HB.const I)]
  exact ((HB.draw_const _).le (HB.draw_const _)).mpr
    (Eventually.of_forall fun _ _ => (v.warm x).le)

variable (d) in
lemma head_eq_tag (x : ℕ) :
    d.head I x =
      mark x (HP.tag (fun _ _ => firstPlace d.S) (HB.const I (d.width x))) :=
  congrArg _ <| ((HP.draw_const _).eq ((HB.draw_const _).tag _)).mpr
    (Eventually.of_forall fun _ _ => rfl)

lemma Valid.nn_head (v : d.Valid) (x : ℕ) : 0 ≤ d.head I x := by
  rw [head_eq_tag]
  exact mark_nonneg.mpr (HP.tag_nonneg _ (v.window_width I x))

lemma Valid.bound_head (v : d.Valid) (x : ℕ) :
    d.head I x ≤ mark x (HP.stamp d.S (HB.const I (d.width x))) := by
  rw [head_eq_tag]
  exact mark_le_mark.mpr <| HP.tag_le_stamp _ _ (Eventually.of_forall fun _ _ => v.first)
    (v.window_width I x)

variable (d)

lemma bill_eq (x : ℕ) (hk : swift k) :
    d.bill I x k = d.base I - d.head I x - mark x (HP.stamp d.S (pace I k ^ 10)) := by
  rw [bill, hk.stripe]
  rfl

lemma bill_anti (x : ℕ) (hk : swift k) (hm : swift m) (mk : m ≤ᶠ[uf.f] k) :
    d.bill I x k ≤ d.bill I x m := by
  rw [bill_eq _ _ _ hk,bill_eq _ _ _ hm]
  exact sub_le_sub_left (mark_le_mark.mpr (HP.stamp_mono _
    (pow_le_pow_left₀ (zero_le_one.trans (hm.one_le_pace I))
      (hm.pace_le I hk mk) _))) _

private lemma house (x n : ℕ) :
    nest d.S (offset I d.v) x n =
      d.base I - mark x (HP.stamp d.S (HB.natScale ^ (n+1))) :=
  (sub_eq_add_neg ..).symm

variable {d}

lemma Valid.bill_cofinal (v : d.Valid) (x n : ℕ) :
    ∃ k, swift k ∧ d.bill I x k ≤ nest d.S (offset I d.v) x n := by
  obtain ⟨k,hk,g⟩ := exists_swift_ge (n+1)
  refine ⟨k,hk,?_⟩
  rw [bill_eq _ _ _ hk,house]
  refine sub_le_sub (sub_le_self _ (v.nn_head I _)) (mark_le_mark.mpr (HP.stamp_mono _ ?_))
  refine le_trans ?_ (le_self_pow₀ (hk.one_le_pace I) (by decide : 10 ≠ 0))
  apply ((HB.draw_natScale.pow _).le (hk.draw_pace I)).mpr
  filter_upwards [g] with _ h _
  exact_mod_cast h

private lemma roof (hk : swift k) (r : ℝ) :
    ∃ n, HB.const I r + pace I k ^ 10 ≤ HB.natScale ^ (n+1) := by
  let f := fun i => r + (dy (k i) : ℝ)^10
  have h : POL (uf.std r) := by growth [huge_N]
  have g : POL' f := Moderate.add h (Moderate.pow hk.poly 10)
  obtain ⟨n,h⟩ := huge_N.moderate_iff.mp g
  refine ⟨n,?_⟩
  apply (((HB.draw_const _).add ((hk.draw_pace I).pow _)).le
    (HB.draw_natScale.pow _)).mpr
  have hi : uf.cls f ≤ N ^ (n+1) :=
    (le_abs_self _).trans (h.trans
      (pow_le_pow_right₀ huge_N.one_lt.le (Nat.le_succ n)))
  exact ((uf.cls_le f (fun i => (i : ℝ)^(n+1))).mp hi).mono fun _ h _ => h

lemma Valid.roof_bill (v : d.Valid) (x : ℕ) (hk : swift k) :
    ∃ n, nest d.S (offset I d.v) x n ≤ d.bill I x k := by
  obtain ⟨n,h⟩ := roof I hk (d.width x)
  refine ⟨n,?_⟩
  rw [bill_eq _ _ _ hk, house, sub_sub]
  apply sub_le_sub_left
  refine (add_le_add_left (v.bound_head I x) _).trans ?_
  rw [← map_add, ← HP.stamp_add]
  exact mark_le_mark.mpr (HP.stamp_mono _ h)

end Desk

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait
