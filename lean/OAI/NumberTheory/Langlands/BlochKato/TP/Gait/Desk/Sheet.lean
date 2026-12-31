module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk
import Mathlib.Tactic.Abel

/-!
# Stamp fees on a Desk

Singleton port prefixes, replacement intermediate model
(compare LAU and AV).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk

open scoped Classical

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

variable (d : Desk K) {u v : Pole K}

/-- Inside the page for `v`, subtract stamp `u`. -/
def chamber (x : ℕ) (u v : Pole K) : ℕ →₀ Pole K :=
  d.pad x v - Finsupp.single x u

section
variable {X : (ℕ →₀ Pole K) → (ℕ →₀ Pole K) → Sort*}
  (cut : ∀ v a, (ℕ →₀ Pole K) → X v a)

/-- Template prefix operation, reading the component on the smaller pad
using an ambient binary cut (e.g., on Arch pulses). -/
abbrev slicer (x : ℕ) (u v : Pole K) : X (d.pad x v) (d.pad x u) :=
  cut (d.pad x v) (d.pad x u) (d.chamber x u v)

/-- Dyadic prefix operation. -/
abbrev snipper (x i j : ℕ) : X (d.page x j) (d.page x i) :=
  d.slicer cut x (d.run i) (d.run j)

end

lemma banner_eval (S : Finset (Place ℚ)) (t : ℝ) (r : PinPoint) :
    (banner S t : Pole K).1 r = if r.rational ∈ S then t else 0 := by
  rw [banner, Pole.pin_fst]
  simp [mul_ite]

lemma banner_width (S : Finset (Place ℚ)) (t : ℝ) :
    Pole.width (banner S t : Pole K) = S.card * t := by
  simp [banner]

lemma banner_nonneg (S : Finset (Place ℚ)) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ (banner S t : Pole K) := by
  refine ⟨fun r => ?_, le_rfl⟩
  rw [banner_eval]
  split <;> [exact ht; exact le_rfl]

lemma banner_mono (S : Finset (Place ℚ)) : Monotone (banner (K := K) S) := by
  intro t t' h
  exact ⟨fun r => by rw [banner_eval, banner_eval]; split <;> simp [h], le_rfl⟩

lemma banner_add (S : Finset (Place ℚ)) (t t' : ℝ) :
    (banner S (t+t') : Pole K) = banner S t + banner S t' := by
  simp [banner, add_smul, Finset.sum_add_distrib]

lemma window_le (S : Finset (Place ℚ)) {t : ℝ} (ht : 0 ≤ t) :
    banner (window S) t ≤ (banner S t : Pole K) := by
  refine ⟨fun r => ?_, le_rfl⟩
  rw [banner_eval, banner_eval]
  split
  · rename_i hr
    rw [ite_eq_left (Finset.mem_of_mem_erase hr)]
  · split <;> simp [ht]

lemma outlay_nonneg (hu : 0 ≤ u) : 0 ≤ d.outlay u :=
  (Pole.pin_nonneg _).mpr (smul_nonneg (Pole.width_nonneg hu) (Pin.base_nonneg _))

lemma outlay_width (u : Pole K) : Pole.width (d.outlay u) = Pole.width u := by
  simp [outlay]

lemma outlay_sub (u v : Pole K) : d.outlay (u-v) = d.outlay u - d.outlay v := by
  simp [outlay, sub_smul]

lemma spare : sparePlace d.S ∉ d.S := (Infinite.exists_notMem_finset d.S).choose_spec

lemma outlay_inf (hu : 0 ≤ u) (hv : d.Nice v) : d.outlay u ⊓ v = 0 := by
  obtain ⟨h, t, k⟩ := hv
  apply le_antisymm _ (le_inf (d.outlay_nonneg hu) h)
  refine ⟨fun r => ?_, (inf_le_left : _ ≤ (d.outlay u).2)⟩
  change min ((d.outlay u).1 r) (v.1 r) ≤ 0
  by_cases e : r.rational = sparePlace d.S
  · refine (min_le_right ..).trans ((k.1 r).trans ?_)
    rw [banner_eval, ite_eq_right (by rw [e]; exact d.spare)]
  · exact (min_le_left ..).trans (by simp [outlay, e])

lemma nice_run (i : ℕ) : d.Nice (d.run i) :=
  ⟨banner_nonneg _ (pow_nonneg (Nat.cast_nonneg _) _), days i, le_rfl⟩

lemma run_width (i : ℕ) : Pole.width (d.run i) = d.S.card * days i :=
  banner_width ..

lemma run_mono : Monotone d.run := by
  intro i j h
  apply banner_mono
  apply pow_le_pow_left₀ (Nat.cast_nonneg _)
  exact Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide) h)

open Filter in
lemma Nice.le_run {d : Desk K} (h : d.Nice u) : ∀ᶠ k in atTop, u ≤ d.run k := by
  obtain ⟨-,t,h⟩ := h
  have a : Tendsto (fun k => (dy k : ℝ)) atTop atTop := by
    simpa only [dy, Nat.cast_pow, Nat.cast_ofNat] using
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  filter_upwards [a.eventually (eventually_ge_atTop t), a.eventually (eventually_ge_atTop 1)]
    with k hk hk'
  exact h.trans (banner_mono _ (hk.trans (le_self_pow₀ hk' (by decide))))

/-- Increment for a stamp of uniform depth (including ∞ if present). -/
def tub (x : ℕ) (t : ℝ) : Pole K :=
  banner d.S t - d.header x

lemma tub_mono (x : ℕ) : Monotone (d.tub x) :=
  fun _ _ h => sub_le_sub_right (banner_mono _ h) _

lemma flush_le_tub (x : ℕ) {t : ℝ} (ht : 0 ≤ t) : d.flush x t ≤ d.tub x t :=
  sub_le_sub_right (window_le _ ht) _

lemma flush_mono (x : ℕ) : Monotone (d.flush x) :=
  fun _ _ h => sub_le_sub_right (banner_mono _ h) _

lemma header_width (x : ℕ) : Pole.width (d.header x) = d.width x := by simp [header]

lemma zero_width (x : ℕ) : d.b x + Pole.width (d.zero x x) = 0 := by
  simp only [zero, Finsupp.sub_apply, Finsupp.single_eq_same, map_sub, header_width, width]
  abel

lemma pad_width (x : ℕ) (u : Pole K) :
    d.b x + Pole.width (d.pad x u x) = Pole.width u := by
  rw [pad, Finsupp.add_apply, Finsupp.single_eq_same, map_add, outlay_width,
    ← add_assoc, zero_width, zero_add]

lemma pad_add (x : ℕ) (u v : Pole K) :
    d.pad x v = d.pad x u + Finsupp.single x (d.outlay (v-u)) := by
  rw [pad, pad, outlay_sub, Finsupp.single_sub]
  abel

lemma pad_mono (x : ℕ) : Monotone (d.pad x) := by
  intro u v h
  rw [d.pad_add x u v]
  exact le_add_of_nonneg_right (Finsupp.single_nonneg.mpr (d.outlay_nonneg (sub_nonneg.mpr h)))

lemma chamber_le (x : ℕ) (hu : 0 ≤ u) (v) : d.chamber x u v ≤ d.pad x v :=
  sub_le_self _ (Finsupp.single_nonneg.mpr hu)

lemma chamber_mono (x : ℕ) (u : Pole K) : Monotone (d.chamber x u) :=
  fun _ _ h => sub_le_sub_right (d.pad_mono x h) _

lemma chamber_anti (x : ℕ) (v : Pole K) : Antitone (fun u => d.chamber x u v) :=
  fun _ _ h => sub_le_sub_left (Finsupp.single_le_single.mpr h) _

namespace Valid

variable {d} {t : ℝ}

lemma header_nonneg (h : d.Valid) (x : ℕ) : 0 ≤ d.header x :=
  (Pole.pin_nonneg _).mpr (smul_nonneg (h.warm x).le (Pin.base_nonneg _))

lemma tub_upper (h : d.Valid) (x : ℕ) : d.tub x t ≤ banner d.S t :=
  sub_le_self _ (h.header_nonneg x)

lemma tub_le (h : d.Valid) (x : ℕ) {i : ℕ} (ht : t ≤ days i) :
    d.tub x t ≤ d.run i :=
  (d.tub_mono x ht).trans (h.tub_upper _)

lemma flush_upper (h : d.Valid) (x : ℕ) (ht : 0 ≤ t) :
    d.flush x t ≤ banner d.S t :=
  (d.flush_le_tub x ht).trans (h.tub_upper _)

lemma flush_le (h : d.Valid) (x : ℕ) {i : ℕ} (ht : t ≤ days i) :
    d.flush x t ≤ d.run i :=
  (d.flush_mono x ht).trans (h.flush_upper x (pow_nonneg (Nat.cast_nonneg _) _))

lemma nice_flush (h : d.Valid) {x : ℕ} (ht : d.width x ≤ t) : d.Nice (d.flush x t) := by
  have h₀ := le_trans (h.warm x).le ht
  have he : firstPlace d.S ∈ window d.S := by
    rw [firstPlace, dite_eq_left h.openWindow]
    exact h.openWindow.choose_spec
  refine ⟨sub_nonneg.mpr ⟨fun r => ?_, le_rfl⟩, t, h.flush_upper x h₀⟩
  rw [banner_eval]
  by_cases e : r.rational = firstPlace d.S
  · simpa [header, e, he]
  · simp [header, e]; split <;> simp [h₀]

lemma nice_tub (h : d.Valid) {x : ℕ} (ht : d.width x ≤ t) : d.Nice (d.tub x t) :=
  ⟨(h.nice_flush ht).1.trans (d.flush_le_tub x ((h.warm x).le.trans ht)), t, h.tub_upper x⟩

lemma window_le_flush (h : d.Valid) (x : ℕ) (t : ℝ) :
    banner (window d.S) t ≤ d.flush x (t + d.width x) := by
  rw [flush, banner_add, add_sub_assoc]
  exact le_add_of_nonneg_right (h.nice_flush le_rfl).1

lemma banner_le_tub (h : d.Valid) (x : ℕ) (t : ℝ) :
    banner d.S t ≤ d.tub x (t + d.width x) := by
  rw [tub, banner_add, add_sub_assoc]
  exact le_add_of_nonneg_right (h.nice_tub le_rfl).1

lemma pad_box (h : d.Valid) (x : ℕ) (hu : 0 ≤ u) (i : ℕ) :
    0 ≤ d.b i + Pole.width (d.pad x u i) := by
  by_cases e : x = i
  · rw [← e, pad_width]; exact Pole.width_nonneg hu
  simpa [pad, zero, e, width] using (h.warm i).le

end Valid

/-- Rise on spectator axes, at a given vertex x. -/
structure Shared (x : ℕ) (e : Desk K) : Prop where
  pins : d.S = e.S
  basis : d.b = e.b
  le : d.v ≤ e.v
  keep : d.v x = e.v x

namespace Shared

variable {d} {e : Desk K} {x : ℕ}

lemma width (s : d.Shared x e) : d.width x = e.width x := by
  simp [Desk.width, s.basis, s.keep]

lemma header (s : d.Shared x e) : d.header x = e.header x := by
  simp [Desk.header, s.width, s.pins]

lemma run (s : d.Shared x e) (i : ℕ) : d.run i = e.run i := by
  simp [Desk.run, s.pins]

lemma tub (s : d.Shared x e) (t : ℝ) : d.tub x t = e.tub x t := by
  simp [Desk.tub, s.header, s.pins]

lemma flush (s : d.Shared x e) (t : ℝ) : d.flush x t = e.flush x t := by
  simp [Desk.flush, s.header, s.pins]

lemma zero (s : d.Shared x e) : d.zero x ≤ e.zero x := by
  rw [Desk.zero, Desk.zero, s.header]
  exact sub_le_sub_right s.le _

lemma pad (s : d.Shared x e) (u : Pole K) : d.pad x u ≤ e.pad x u := by
  simp only [Desk.pad, Desk.outlay, s.pins]
  gcongr
  exact s.zero

lemma nice (s : d.Shared x e) {p : Pole K} (hp : d.Nice p) : e.Nice p := by
  simpa only [Nice, s.pins] using hp

lemma chamber (s : d.Shared x e) (u v : Pole K) : d.chamber x u v ≤ e.chamber x u v :=
  sub_le_sub_right (s.pad v) _

lemma page (s : d.Shared x e) (i : ℕ) : d.page x i ≤ e.page x i := by
  rw [Desk.page, Desk.page, s.run]
  exact s.pad _

lemma shave (s : d.Shared x e) (t : ℝ) : d.shave x t ≤ e.shave x t := by
  rw [Desk.shave, Desk.shave, s.flush]
  exact s.pad _

lemma valid (s : d.Shared x e) (h : d.Valid) : e.Valid where
  warm i := (h.warm i).trans_le (by
    rw [Desk.width, Desk.width, s.basis]
    exact add_le_add le_rfl (Pole.width_mono (s.le i)))
  openWindow := s.pins ▸ h.openWindow

end Shared

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk
