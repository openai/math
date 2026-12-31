module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Sheet
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.CoreSun
import Mathlib.Tactic.Abel

/-!
# AV crop rectangles

`d.sun x t` will house the infinity prefix at width t; it's
built with a positive *finite*-place pin. `glow K t` is instead
a positive *infinity*-place pin at the same width.

`d.dome x k t` houses both a page and a sun;
we'll transport by infinity cut there.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait

open Finsupp (single)
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

variable (K) in
def glow (t : ℝ) : Pole K := Pole.pin K (t • Pin.H)

namespace Desk

variable (d : Desk K)

def gleam (t : ℝ) : Pole K :=
  Pole.pin K (t • Pin.base (firstPlace d.S))

def dome (x k : ℕ) (t : ℝ) : ℕ →₀ Pole K :=
  d.page x k + single x (d.gleam t)

/-- Width-increase relation; the narrow desk represents a suffix. -/
structure Suffix (x : ℕ) (j : ℝ) (d' : Desk K) : Prop where
  pins : d.S = d'.S
  basis : d.b = d'.b
  nn : 0 ≤ j
  eqn : d'.v = d.v + single x (glow K j)

end Desk

open scoped Classical
local notation "∞ₚ" => Place.infinite (K := ℚ) default

section
variable (K) {t : ℝ}

lemma glow_add (s t : ℝ) : glow K (s+t) = glow K s + glow K t := by
  simp [glow, add_smul]

lemma glow_width (t : ℝ) : Pole.width (glow K t) = t := by
  simp [glow, Pin.H]

lemma glow_nonneg (ht : 0 ≤ t) : 0 ≤ glow K t :=
  (Pole.pin_nonneg _).mpr (smul_nonneg ht (Pin.base_nonneg _))

lemma glow_mono : Monotone (glow K) := by
  rintro t u le
  obtain ⟨s, hs, rfl⟩ := exists_nonneg_add_of_le le
  rw [glow_add]
  exact le_add_of_nonneg_right (glow_nonneg K hs)

lemma glow_window (S : Finset (Place ℚ)) (g : ∞ₚ ∈ S) (t : ℝ) :
    glow K t + banner (window S) t = banner S t := by
  simp only [glow, Pin.H, banner, ← map_add]
  rw [← Finset.add_sum_erase _ _ g]

lemma glow_le_banner (S : Finset (Place ℚ)) (g : ∞ₚ ∈ S) (ht : 0 ≤ t) :
    glow K t ≤ banner S t := by
  rw [← glow_window K S g]
  exact le_add_of_nonneg_right (Desk.banner_nonneg _ ht)

end

namespace Desk

variable (d : Desk K) {d' : Desk K} {x : ℕ} {s t j : ℝ}

lemma gleam_add (s t : ℝ) : d.gleam (s+t) = d.gleam s + d.gleam t := by
  simp [gleam, add_smul]

lemma gleam_width (t : ℝ) : Pole.width (d.gleam t) = t := by simp [gleam]

lemma gleam_nonneg (ht : 0 ≤ t) : 0 ≤ d.gleam t :=
  (Pole.pin_nonneg _).mpr (smul_nonneg ht (Pin.base_nonneg _))

lemma sun_gleam (x : ℕ) (t : ℝ) :
    d.sun x t = d.zero x + single x (d.gleam t) := rfl

lemma sun_gleam_add (x : ℕ) (s t : ℝ) :
    d.sun x (s+t) = d.sun x s + single x (d.gleam t) := by
  rw [sun_gleam, sun_gleam, gleam_add, Finsupp.single_add, add_assoc]

lemma sun_gleam_mono (x : ℕ) : Monotone (d.sun x) := by
  intro s t le
  obtain ⟨u, hu, rfl⟩ := exists_nonneg_add_of_le le
  rw [sun_gleam_add]
  exact le_add_of_nonneg_right (Finsupp.single_nonneg.mpr (d.gleam_nonneg hu))

lemma sun_gleam_width (x : ℕ) (t : ℝ) :
    d.b x + Pole.width (d.sun x t x) = t := by
  rw [sun_gleam, Finsupp.add_apply, map_add, ← add_assoc, zero_width, zero_add,
    Finsupp.single_eq_same, gleam_width]

lemma page_le_dome (x k : ℕ) (ht : 0 ≤ t) :
    d.page x k ≤ d.dome x k t :=
  le_add_of_nonneg_right (Finsupp.single_nonneg.mpr (d.gleam_nonneg ht))

lemma dome_sun (x k : ℕ) (t : ℝ) :
    d.dome x k t = d.sun x t + single x (d.outlay (d.run k)) :=
  add_right_comm (d.zero x) _ _

lemma sun_le_dome (x k : ℕ) (t : ℝ) : d.sun x t ≤ d.dome x k t := by
  rw [dome_sun]
  exact le_add_of_nonneg_right
    (Finsupp.single_nonneg.mpr (d.outlay_nonneg (d.nice_run k).1))

lemma dome_mono (x : ℕ) {k l : ℕ} (kl : k ≤ l) (le : s ≤ t) :
    d.dome x k s ≤ d.dome x l t := by
  calc
    _ ≤ d.dome x l s := add_le_add (d.pad_mono x (d.run_mono kl)) le_rfl
    _ ≤ _ := by
      rw [dome_sun, dome_sun]
      exact add_le_add (d.sun_gleam_mono x le) le_rfl

lemma nice_glow (g : ∞ₚ ∈ d.S) (ht : 0 ≤ t) : d.Nice (glow K t) :=
  ⟨glow_nonneg K ht, t, glow_le_banner K _ g ht⟩

variable {d}

lemma Valid.gleam_ne (h : d.Valid) : firstPlace d.S ≠ ∞ₚ := by
  rw [firstPlace, dite_eq_left h.openWindow]
  exact (Finset.mem_erase.mp h.openWindow.choose_spec).1

lemma Valid.gleam_glow (h : d.Valid) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    d.gleam s ⊓ glow K t = 0 := by
  apply le_antisymm _ (le_inf (d.gleam_nonneg hs) (glow_nonneg K ht))
  refine ⟨fun r => ?_, ?_⟩
  · change min ((d.gleam s).1 r) ((glow K t).1 r) ≤ 0
    by_cases e : r.rational = firstPlace d.S
    · exact (min_le_right ..).trans (by simp [glow, Pin.H, e, h.gleam_ne])
    · exact (min_le_left ..).trans (by simp [gleam, e])
  · exact inf_le_left

lemma Shared.sun_gleam_le (r : d.Shared x d') (t : ℝ) :
    d.sun x t ≤ d'.sun x t := by
  rw [sun, sun, r.pins]
  exact add_le_add r.zero le_rfl

lemma Shared.dome_le (r : d.Shared x d') (k : ℕ) (t : ℝ) :
    d.dome x k t ≤ d'.dome x k t := by
  rw [dome, dome, gleam, gleam, r.pins]
  exact add_le_add (r.page k) le_rfl

namespace Suffix
variable (r : d.Suffix x j d')
include r

lemma le : d.v ≤ d'.v := by
  rw [r.eqn]
  exact le_add_of_nonneg_right (Finsupp.single_nonneg.mpr (glow_nonneg K r.nn))

lemma shared {y : ℕ} (ne : y ≠ x) : d.Shared y d' :=
  ⟨r.pins, r.basis, r.le, by simp [r.eqn, ne.symm]⟩

lemma valid (h : d.Valid) : d'.Valid :=
  (r.shared (Nat.succ_ne_self _)).valid h

lemma widen : d'.width x = d.width x + j := by
  simp [Desk.width, r.basis, r.eqn, glow_width, add_assoc]

lemma sun (t : ℝ) :
    d'.sun x (t+j) = d.sun x t + single x (glow K j) := by
  simp only [Desk.sun, zero, header, r.widen, r.pins, r.eqn, add_smul, map_add,
    Finsupp.single_add]
  abel

lemma sun_le (t : ℝ) : d.sun x t ≤ d'.sun x (t+j) := by
  rw [r.sun]
  exact le_add_of_nonneg_right (Finsupp.single_nonneg.mpr (glow_nonneg K r.nn))

end Suffix
end Desk

lemma add_touching {M : Type*} [AddCommGroup M] [Lattice M] [IsOrderedAddMonoid M]
    {a b c : M} (ac : a ⊓ c = 0) (bc : b ⊓ c = 0) :
    (a + b) ⊓ c = 0 := by
  have ha : 0 ≤ a := ac ▸ inf_le_left (a := a) (b := c)
  have hb : 0 ≤ b := bc ▸ inf_le_left (a := b) (b := c)
  have hc : 0 ≤ c := ac ▸ inf_le_right (a := a) (b := c)
  apply le_antisymm _ (le_inf (add_nonneg ha hb) hc)
  rw [← ac]
  refine le_inf ?_ inf_le_right
  calc
    _ ≤ (a + b) ⊓ (a + c) := inf_le_inf le_rfl (le_add_of_nonneg_left ha)
    _ = a := by rw [← add_inf, bc, add_zero]

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait
