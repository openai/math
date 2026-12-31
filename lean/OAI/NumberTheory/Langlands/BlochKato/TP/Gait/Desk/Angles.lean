module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Sunlight
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.BoxSplit

/-!
# Splitting the dome
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait

namespace Desk

open Studio
open Finsupp (single)

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

open scoped Classical
local notation "∞ₚ" => Place.infinite (K := ℚ) default

variable {b : ℕ → ℝ} {d : Desk K} {t u : ℝ}

namespace Valid

lemma gleam_high (h : d.Valid) (e : b = d.b) (x : ℕ) (ht : 0 ≤ t) :
    BoxHigh b (d.sun x t) := by
  subst b
  intro i
  rw [boxWidth]
  by_cases a : x = i
  · rwa [← a, sun_gleam_width]
  simpa [sun, zero, a, width] using (h.warm i).le

lemma crop_split (h : d.Valid) (g : ∞ₚ ∈ d.S) (e : b = d.b)
    (x k : ℕ) (ht : 0 ≤ t) :
    BoxSplit b x (d.outlay (d.run k)) (glow K t)
      (d.dome x k t) (d.sun x t) (d.dome x k t - single x (glow K t)) where
  high := h.gleam_high e x ht
  v_eq := d.dome_sun x k t
  w_eq := rfl
  inf := d.outlay_inf (d.nice_run k).1 (d.nice_glow g ht)
  width := by rw [e, boxWidth, sun_gleam_width, glow_width]

lemma glow_split (h : d.Valid) (e : b = d.b) (x : ℕ) (ht : 0 ≤ t) (tu : t ≤ u) :
    BoxSplit b x (d.gleam (u-t)) (glow K t)
      (d.sun x u) (d.sun x t) (d.sun x u - single x (glow K t)) where
  high := h.gleam_high e x ht
  v_eq := by rw [← sun_gleam_add, add_sub_cancel]
  w_eq := rfl
  inf := h.gleam_glow (sub_nonneg.mpr tu) ht
  width := by rw [e, boxWidth, sun_gleam_width, glow_width]

lemma dome_glow_split (h : d.Valid) (g : ∞ₚ ∈ d.S) (e : b = d.b)
    (x k : ℕ) (ht : 0 ≤ t) (tu : t ≤ u) :
    BoxSplit b x (d.gleam (u-t) + d.outlay (d.run k)) (glow K t)
      (d.dome x k u) (d.sun x t) (d.dome x k u - single x (glow K t)) := by
  have a := h.glow_split e x ht tu
  have c := h.crop_split g e x k ht
  refine ⟨a.high, ?_, rfl, add_touching a.inf c.inf, a.width⟩
  rw [dome_sun, a.v_eq, Finsupp.single_add, add_assoc]

end Valid

/-! ## Complementary window split -/

lemma window_glow (S : Finset (Place ℚ)) (ht : 0 ≤ t) :
    banner (window S) t ⊓ glow K t = 0 := by
  apply le_antisymm _ (le_inf (banner_nonneg _ ht) (glow_nonneg K ht))
  refine ⟨fun r => ?_, ?_⟩
  · change min ((banner (window S) t : Pole K).1 r) ((glow K t).1 r) ≤ 0
    by_cases e : r.rational = ∞ₚ
    · exact (min_le_left ..).trans (by simp [banner_eval, e, window])
    · exact (min_le_right ..).trans (by simp [glow, Pin.H, e])
  · exact inf_le_left

lemma Valid.window_dome_split (h : d.Valid) (g : ∞ₚ ∈ d.S) (e : b = d.b) (x k : ℕ)
    (a : BoxHigh b (d.chamber x (banner (window d.S) (days k)) (d.run k))) :
    BoxSplit b x (banner (window d.S) (days k) + d.gleam (days k)) (glow K (days k))
      (d.dome x k (days k))
      (d.chamber x (banner (window d.S) (days k)) (d.run k))
      (d.dome x k (days k) - single x (glow K (days k))) where
  high := a
  v_eq := by
    rw [dome, chamber, page, Finsupp.single_add, ← add_assoc, sub_add_cancel]
  w_eq := rfl
  inf := by
    have hd : 0 ≤ days k := by unfold days; positivity
    exact add_touching (window_glow _ hd) (h.gleam_glow hd hd)
  width := by
    rw [boxWidth, chamber, Finsupp.sub_apply, Finsupp.single_eq_same, map_sub, ← add_sub_assoc,
      e, pad_width, run, ← glow_window K d.S g, map_add, add_sub_cancel_right]

end Desk

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait
