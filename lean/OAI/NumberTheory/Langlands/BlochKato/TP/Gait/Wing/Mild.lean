module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.HBar
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Plank

/-! Edge bill control. -/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing

open Studio Filter Scale
open scoped Slices

variable {I : ℕ → Type} {K : Type} [Group K] [TopologicalSpace K]
  [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

structure Mild (P : Packets K) (s : HS I K) (c : HB I) : Prop where
  nn : 0 ≤ s
  mass : s.mass ≤ c
  back : (turn s).mass ≤ c
  fee : P.HAllows s c c

lemma mild (P : Packets K) (s : HS I K) (hs : 0 ≤ s) (p : HB I)
    (great : ∀ r : ℝ, HB.const I r ≤ p) (hw : ∀ k, s.weight k ≤ p) :
    Mild P s (p^2) := by
  have p1 : 1 ≤ p := by simpa using great 1
  have w2 : s.weight 0 ≤ p^2 := (hw 0).trans (by
    rw [sq]
    exact le_mul_of_one_le_right (zero_le_one.trans p1) p1)
  refine ⟨hs, le_trans ?_ w2, le_trans ?_ w2, ?_⟩
  · ultra with n i
    exact (le_abs_self _).trans (Seam.abs_mass_le _ _)
  · ultra with n i
    exact (le_abs_self _).trans (Seam.abs_flip_mass_le _ _)
  obtain ⟨U, h⟩ := s.exists_level
  obtain ⟨k, C, hC, a⟩ := P.h_quantitative U
  have H := a I 1 le_rfl s h
  have rec1 : (1 : HB I).recip = 1 := by simpa using HB.mul_recip (le_refl (1 : HB I))
  rw [rec1, mul_one, one_pow, one_mul] at H
  have le : HB.const I C * s.light k ≤ p ^ 2 := by
    rw [sq]
    exact (mul_le_mul_of_nonneg_left ((s.light_le k).trans (hw k)) (by ultra with n i; exact hC)).trans
      (mul_le_mul_of_nonneg_right (great C) (zero_le_one.trans p1))
  exact H.mono le le

namespace Mild

variable {P : Packets K} {s : HS I K} {c : HB I} (h : Mild P s c)
variable {x y : ℕ} {d : HD I K} {b : ℕ → ℝ}
include h
local notation "t" => P.hbed I b

lemma flip : Mild P (turn s) c :=
  ⟨turn_nonneg.mpr h.nn, h.back, by rw [turn_turn]; exact h.mass, h.fee.flip⟩

lemma nonneg : 0 ≤ c := h.fee.nonneg

private lemma charge' (xy : x < y) (hd : d.2 = 0) :
    ∃ σ, (t).Pays Set.univ (d - seam x y s).2 σ ∧
      ∀ i, (t).due σ i = Finsupp.single x c i + Finsupp.single y c i := by
  let r : Pair := ⟨x, y, xy⟩
  refine ⟨Finsupp.single r (c, c), ⟨Finsupp.single_nonneg.mpr ⟨h.nonneg, h.nonneg⟩, ?_⟩, ?_⟩
  · intro r' _
    rw [Prod.snd_sub, hd, zero_sub, seam_of_lt xy, stitch_snd, ← Finsupp.single_neg]
    by_cases e : r' = r
    · subst r'
      change (t).ask (Finsupp.single r (-s) r) _
      rw [Finsupp.single_eq_same, Finsupp.single_eq_same]
      exact h.fee.neg
    · erw [Finsupp.single_eq_of_ne e, Finsupp.single_eq_of_ne e]
      exact P.h_allows_zero
  · simp [Bed.due, r]

private lemma charge (xy : x ≠ y) (hd : d.2 = 0) :
    ∃ σ, (t).Pays Set.univ (d - seam x y s).2 σ ∧
      ∀ i, (t).due σ i = Finsupp.single x c i + Finsupp.single y c i := by
  rcases xy.lt_or_gt with l|l
  · exact h.charge' l hd
  · rw [← seam_turn]
    obtain ⟨σ, hσ, e⟩ := h.flip.charge' (b := b) l hd
    exact ⟨σ, hσ, fun i => (e i).trans (add_comm ..)⟩

lemma wide (xy : x ≠ y) (hd : d.2 = 0)
    (hx : 2*c ≤ (t).w d x) (hy : 2*c ≤ (t).w d y)
    (other : ∀ i, i ≠ x → i ≠ y → 0 ≤ (t).w d i) :
    (t).Wide (d - seam x y s) := by
  obtain ⟨σ, hσ, e⟩ := h.charge (b := b) xy hd
  refine ⟨σ, hσ, fun i _ => ?_⟩
  rw [e, Bed.w_sub, Bed.shift_seam _ xy, le_sub_iff_add_le]
  rw [two_mul] at hx hy
  by_cases ix : i = x
  · simpa [ix, xy.symm] using (add_le_add_right h.mass c).trans hx
  by_cases iy : i = y
  · simpa [iy, xy] using (add_le_add_right h.back c).trans hy
  simpa [Ne.symm ix, Ne.symm iy] using other i ix iy

lemma cold (xy : x ≠ y) (hd : d.2 = 0)
    (hx : (t).w d x ≤ -c) (hy : (t).w d y ≤ -c) :
    (t).Cold {x, y} d ∧ (t).Cold {x, y} (d - seam x y s) := by
  constructor
  · refine ⟨0, ?_, ?_⟩
    · rw [hd]
      exact ⟨le_rfl, fun _ _ => P.h_allows_zero⟩
    · simpa using And.intro (hx.trans <| neg_nonpos.mpr h.nonneg)
        (hy.trans <| neg_nonpos.mpr h.nonneg)
  obtain ⟨σ, hσ, e⟩ := h.charge (b := b) xy hd
  refine ⟨σ, hσ.subset (Set.subset_univ _), fun i hi => ?_⟩
  rw [e, Bed.w_sub, Bed.shift_seam _ xy]
  have h1 : 0 ≤ s.mass := by simpa using HS.mass_mono h.nn
  have h2 : 0 ≤ (turn s).mass := by simpa using HS.mass_mono h.flip.nn
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
  rcases hi with rfl|rfl
  · simpa [xy.symm] using (sub_le_self _ h1).trans hx
  · simpa [xy] using (sub_le_self _ h2).trans hy

end Mild
end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing
