module

public import OAI.NumberTheory.Langlands.Length.Short

import OAI.NumberTheory.Langlands.Length.LengthBasic
import Mathlib.Tactic.Linarith

/-!
# Flatness

In a short exact sequence in fixed width `d`, if either endpoint is flat,
then all prefix lengths add. In particular if two terms are flat so is the
third. Compare lemma calculus:flatness Paper 1.

Uses the defect (length of homology in the central periodic-complex picture)
and truncation exactness, avoiding the need for scalars or for a long exact
sequence. Only requires balanced length (not necessarily faithful).

Also: truncations and shortenings of flat objects are flat.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Length

open Depths
open scoped Ac

variable {C : Ac} [Abel C] [Depths C] (ℓ : Length C ℝ)
variable {X Y Z : C} {f : Mor X Y} {g : Mor Y Z} {d t : ℝ}

/-- Testing flatness in width `d`. Nonnegative on objects killed at
width `d`, and identically zero on flat objects. -/
def crooked (d : ℝ) (X : C) (t : ℝ) : ℝ :=
  ℓ.h X t + ℓ.h X (d - t) - ℓ X

theorem crooked_sub (d : ℝ) (X : C) (t : ℝ) :
    ℓ.crooked d X (d - t) = ℓ.crooked d X t := by
  unfold crooked
  rw [sub_sub_cancel, add_comm]

/-- The two depths complement each other modulo `Killed`. -/
theorem _root_.OAI.NumberTheory.Langlands.Depths.Killed.D_le_K (hk : Killed d X) (t : ℝ) : D t X ≤ K (d - t) X := by
  rcases le_total d t with h|h
  · rw [(hk.mono h).D_eq]
    exact bot_le
  rcases le_total t 0 with h'|h'
  · rw [(hk.mono (by linarith : d ≤ d - t)).K_eq]
    exact le_top
  rw [← killed_add_iff (sub_nonneg.mpr h) h', sub_add_cancel]
  exact hk

theorem _root_.OAI.NumberTheory.Langlands.Depths.Killed.D_sub_le_K (hk : Killed d X) (t : ℝ) :
    D (d - t) X ≤ K t X := by
  simpa only [sub_sub_cancel] using hk.D_le_K (d - t)

section

variable [ℓ.Balanced]

theorem crooked_eq (d : ℝ) (X : C) (t : ℝ) :
    ℓ.crooked d X t = ℓ.sb (K (d - t) X) - ℓ.sb (D t X) := by
  rw [crooked, sb_K, sb_D]; abel

theorem crooked_nonneg (hk : Killed d X) (t : ℝ) : 0 ≤ ℓ.crooked d X t := by
  rw [crooked_eq]
  exact sub_nonneg.mpr (ℓ.sb_mono (hk.D_le_K t))

/-- The defect bounds how much is lost upon passing `T` through a mono. -/
theorem h_sub_rk_Tmap_le (mf : f.Monic) (hk : Killed d Y) (t : ℝ) :
    ℓ.h X t - ℓ.rk (Tmap t f) ≤ ℓ.crooked d X t := by
  rw [rk_Tmap, crooked_eq, sb_D, ← pull_K _ mf]
  linarith only [ℓ.sb_mono (f.pull_mono (hk.D_le_K t))]

/-- The defect bounds how much is lost upon passing `K` through an epi. -/
theorem h_sub_rk_Kmap_le (eg : g.Epic) (hk : Killed d Y) (t : ℝ) :
    ℓ.h Z t - ℓ.rk (Kmap t g) ≤ ℓ.crooked d Z t := by
  rw [rk_Kmap, ← crooked_sub, crooked_eq, sub_sub_cancel, sb_K, ← push_D _ eg]
  exact sub_le_sub le_rfl (ℓ.sb_mono (g.push_mono (hk.D_sub_le_K t)))

theorem short_loss_le (H : ShortExactA f g) (hk : Killed d Y) (t : ℝ) :
    ℓ.h X t + ℓ.h Z t - ℓ.h Y t ≤ min (ℓ.crooked d X t) (ℓ.crooked d Z t) := by
  refine le_min ?_ ?_
  · rw [ℓ.h_exact_T H.exact H.epic, add_sub_add_right_eq_sub]
    exact ℓ.h_sub_rk_Tmap_le H.monic hk t
  · rw [ℓ.h_exact_K H.exact H.monic, add_sub_add_left_eq_sub]
    exact ℓ.h_sub_rk_Kmap_le H.epic hk t

end

variable {ℓ}

theorem Flat.crooked_zero (hx : ℓ.Flat d X) (t : ℝ) : ℓ.crooked d X t = 0 := by
  rw [crooked]
  have ha := hx.killed
  rcases le_total t 0 with h|h
  · rw [h_nonpos ℓ h, h_killed ℓ (ha.mono (by linarith : d ≤ d - t)), zero_add, sub_self]
  rcases le_total d t with ht|ht
  · rw [h_killed ℓ (ha.mono ht), h_nonpos ℓ (sub_nonpos.mpr ht), add_zero, sub_self]
  obtain ⟨r, hr⟩ := hx.linear
  rw [← ℓ.h_killed ha, hr, hr, hr, min_eq_left ht, min_eq_left (by linarith : d - t ≤ d),
      min_self, max_eq_left h, max_eq_left (sub_nonneg.mpr ht), max_eq_left (h.trans ht)]
  ring

section

variable [ℓ.Balanced]

theorem Flat.D_eq (hx : ℓ.Flat d X) (hf : ℓ.Faithful) (t : ℝ) :
    D t X = K (d - t) X := by
  apply hf.sb_eq (hx.killed.D_le_K t)
  have := hx.crooked_zero t
  rw [crooked_eq, sub_eq_zero] at this
  exact this.symm

theorem h_short_flat (H : ShortExactA f g) (hk : Killed d Y)
    (hx : ℓ.Flat d X ∨ ℓ.Flat d Z) (t : ℝ) :
    ℓ.h Y t = ℓ.h X t + ℓ.h Z t := by
  refine le_antisymm (ℓ.h_short_le H t) (sub_nonpos.mp ((ℓ.short_loss_le H hk t).trans ?_))
  rcases hx with hx|hz
  · exact (min_le_left ..).trans_eq (hx.crooked_zero t)
  · exact (min_le_right ..).trans_eq (hz.crooked_zero t)

theorem flat_middle (H : ShortExactA f g) (hk : Killed d Y)
    (hx : ℓ.Flat d X) (hz : ℓ.Flat d Z) : ℓ.Flat d Y := by
  obtain ⟨r, hr⟩ := hx.linear
  obtain ⟨s, hs⟩ := hz.linear
  refine ⟨hk, r + s, fun t => ?_⟩
  rw [h_short_flat H hk (.inl hx), hr, hs, mul_add]

theorem flat_left (H : ShortExactA f g)
    (hy : ℓ.Flat d Y) (hz : ℓ.Flat d Z) : ℓ.Flat d X := by
  obtain ⟨r, hr⟩ := hy.linear
  obtain ⟨s, hs⟩ := hz.linear
  refine ⟨hy.killed.monic H.monic, r - s, fun t => ?_⟩
  rw [mul_sub, ← hr, ← hs, h_short_flat H hy.killed (.inr hz), add_sub_cancel_right]

theorem flat_right (H : ShortExactA f g)
    (hx : ℓ.Flat d X) (hy : ℓ.Flat d Y) : ℓ.Flat d Z := by
  obtain ⟨r, hr⟩ := hy.linear
  obtain ⟨s, hs⟩ := hx.linear
  refine ⟨hy.killed.epic H.epic, r - s, fun t => ?_⟩
  rw [mul_sub, ← hr, ← hs, h_short_flat H hy.killed (.inl hx), add_sub_cancel_left]

end

namespace Flat

theorem iso (hx : ℓ.Flat d X) (e : IsoA X Y) : ℓ.Flat d Y := by
  obtain ⟨r, hr⟩ := hx.linear
  exact ⟨hx.killed.iso e, r, fun t => (ℓ.h_iso e.symm t).trans (hr t)⟩

theorem bip (hx : ℓ.Flat d X) (hy : ℓ.Flat d Y) : ℓ.Flat d (Langlands.bip X Y) := by
  obtain ⟨r, hr⟩ := hx.linear
  obtain ⟨s, hs⟩ := hy.linear
  refine ⟨hx.killed.bip hy.killed, r + s, fun t => ?_⟩
  rw [h_bip, hr, hs, mul_add]

theorem flat_T (hx : ℓ.Flat d X) (ht : t ≤ d) : ℓ.Flat t (T t X) := by
  obtain ⟨r, hr⟩ := hx.linear
  refine ⟨killed_T t X, r, fun s => ?_⟩
  rw [h_T, hr, min_eq_left ((min_le_right s t).trans ht)]

theorem flat_K [ℓ.Balanced] (hx : ℓ.Flat d X) (ht : t ≤ d) :
    ℓ.Flat t (K t X).obj := by
  obtain ⟨r, hr⟩ := hx.linear
  refine ⟨killed_K t X, r, fun s => ?_⟩
  rw [h_K, hr, min_eq_left ((min_le_right s t).trans ht)]

private theorem shorten_aux (hx : ℓ.Flat d X) (h : 0 ≤ t) (ht : t ≤ d) (hk : Killed (d - t) Y)
    (hd : ∀ s : ℝ, 0 ≤ s → ℓ.h Y s = ℓ.h X (t + s) - ℓ.h X t) :
    ℓ.Flat (d - t) Y := by
  obtain ⟨r, hr⟩ := hx.linear
  refine ⟨hk, r, fun s => ?_⟩
  rcases le_total s 0 with hs|hs
  · rw [h_nonpos ℓ hs, max_eq_right ((min_le_left _ _).trans hs), zero_mul]
  rw [hd s hs, hr, hr, min_eq_left ht, max_eq_left h]
  rw [max_eq_left (le_min (add_nonneg h hs) (h.trans ht)),
    max_eq_left (le_min hs (sub_nonneg.mpr ht))]
  rw [← sub_mul, ← min_sub_sub_right, add_sub_cancel_left]

theorem flat_D (hx : ℓ.Flat d X) (h : 0 ≤ t) (ht : t ≤ d) :
    ℓ.Flat (d - t) (D t X).obj :=
  shorten_aux hx h ht ((le_K_iff ..).mp (hx.killed.D_le_K t)) (fun _ => ℓ.h_D X h)

theorem flat_DK [ℓ.Balanced] (hx : ℓ.Flat d X) (h : 0 ≤ t) (ht : t ≤ d) :
    ℓ.Flat (d - t) (DK t X) := by
  refine shorten_aux hx h ht ?_ (fun _ => ℓ.h_DK X h)
  unfold Killed DK
  rw [← push_D _ (K t X).proj_epic, ← le_bot_iff, Mor.push_le_iff, Mor.pull_bot, Sb.ker_proj]
  exact hx.killed.D_sub_le_K t

end Flat

end OAI.NumberTheory.Langlands.Length
