module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Tare
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Bill

/-!
# Counting sky coefficients over the rational field
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Studio

open Filter MPoly _root_.NumberField

abbrev lowland : GField := ⊥

lemma lowland_d : lowland.d = 1 := by
  let e : lowland ≃ₐ[ℚ] ℚ := AlgEquiv.ofRingEquiv
    (f := LField.botEquiv) LField.botEquiv.toRingHom.toRatAlgHom.commutes
  exact (LinearEquiv.finrank_eq e.toLinearEquiv).trans (Module.finrank_self _)

local notation "Q" => algebraMap ℚ K

lemma lowland_of {x : K} (h : x ∈ lowland.subfield) : ∃ a, Q a = x := h

lemma rat_arch (x : PinPoint) (hx : x.rational = noon) (a : ℚ) :
    x.abv (Q a) = |(a:ℝ)| := by
  rw [x.abv_rat, hx, Place.abv_infinite]
  simp

def Grain (n : ℕ) (w r : ℝ) (a : K) : Prop :=
  a ∈ lowland.subfield ∧ ∀ x, x.abv a ≤ cap n (sky w) r x

variable {n : ℕ} {w r : ℝ} {a b : ℚ}

lemma Grain.size (h : Grain n w r (Q a)) : |(a:ℝ)| ≤ Real.exp (n.factorial * (w+r)) := by
  obtain ⟨x,hx⟩ := PinPoint.rational_surjective noon
  simpa only [rat_arch x hx, cap, sky_arch hx, speck_arch hx, mul_one] using h.2 x

lemma Grain.spaced [Balance] (hr : 0 < r) (ha : Grain n w r (Q a)) (hb : Grain n w r (Q b))
    (h : |(a:ℝ)-b| ≤ Real.exp (-(n.factorial * (r * drift)))) : Q a = Q b := by
  rw [← sub_eq_zero]
  refine cap_kills (n := n) (p := sky (-r-r*drift)) hr.le (fun x => ?_) ?_
  · by_cases hx : x.rational = noon
    · rw [← map_sub, rat_arch x hx, Rat.cast_sub]
      refine h.trans ?_
      rw [cap, sky_arch hx, speck_arch hx, Real.exp_le_exp]
      exact le_of_eq (by ring)
    · rw [sub_eq_add_neg]
      refine (finite_nonarch hx _ _).trans ?_
      rw [x.abv.map_neg]
      refine (max_le (ha.2 x) (hb.2 x)).trans (cap_le ?_)
      rw [sky_finite hx, sky_finite hx]
  · rw [sky_width]; linarith

lemma grain_zero : Grain n w r 0 :=
  ⟨lowland.subfield.zero_mem, fun x => by rw [map_zero]; exact (cap_pos ..).le⟩

lemma Grain.mono {a : K} (h : Grain n w r a) {s} (hs : r ≤ s) : Grain n w s a :=
  ⟨h.1, fun x => (h.2 x).trans (cap_mono le_rfl hs)⟩

lemma grain_nat {k : ℕ} (hk : k ≤ Real.exp (n.factorial * w)) : Grain n w 0 k := by
  refine ⟨lowland.subfield.natCast_mem _, fun x => ?_⟩
  rw [cap, zero_mul, add_zero]
  by_cases hx : x.rational = noon
  · rw [← map_natCast Q, rat_arch x hx, Rat.cast_natCast,
      abs_of_nonneg (Nat.cast_nonneg _), sky_arch hx]
    exact hk
  · rw [sky_finite hx, mul_zero, Real.exp_zero]
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] using
      finite_sum_le hx (Finset.range k) (fun _ => 1) zero_le_one (by simp)

/-- Lower inventory. -/
lemma grain_stock (n : ℕ) (w : ℝ) : ∃ s : Finset K,
    Real.exp (n.factorial * w) ≤ s.card ∧ ∀ a ∈ s, Grain n w 0 a := by
  let t := Finset.range (⌊Real.exp (n.factorial * w)⌋₊+1)
  refine ⟨t.map ⟨_, Nat.cast_injective⟩, ?_, ?_⟩
  · rw [Finset.card_map, Finset.card_range, Nat.cast_add, Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  · intro a ha
    obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp ha
    exact grain_nat ((Nat.cast_le.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hk))).trans
      (Nat.floor_le (Real.exp_pos _).le))

lemma grain_cover [Balance] (n : ℕ) (hw : 0 ≤ w) (hr : 0 < r) : ∃ s : Finset K,
    s.card ≤ 3 * Real.exp (n.factorial * (w + r + r * drift)) ∧
    ∀ a, Grain n w r a → a ∈ s := by
  classical
  let H := Real.exp (n.factorial * (w+r))
  let D := Real.exp (n.factorial * (r*drift))
  have hD : 0 < D := Real.exp_pos _
  have hH : 0 < H := Real.exp_pos _
  have eq : H * D = Real.exp (n.factorial * (w + r + r * drift)) := by
    rw [mul_add, Real.exp_add]
  have hHD : 1 ≤ H * D := by
    rw [eq, Real.one_le_exp_iff]
    have := drift_nonneg
    positivity
  let cell (a : ℚ) := ((a:ℝ) + H) * D
  let key (a : ℚ) := ⌊cell a⌋₊
  have low (a : ℚ) (ha : Grain n w r (Q a)) : key a ≤ cell a :=
    Nat.floor_le (mul_nonneg (by linarith [(abs_le.mp ha.size).1]) hD.le)
  let t := Finset.range (⌊2 * (H * D)⌋₊+1)
  let pick (k : ℕ) : K := if h : ∃ a, Grain n w r (Q a) ∧ key a = k then Q h.choose else 0
  refine ⟨t.image pick, (Nat.cast_le.mpr Finset.card_image_le).trans ?_, fun x hx => ?_⟩
  · rw [Finset.card_range, Nat.cast_add, Nat.cast_one, ← eq]
    linarith [Nat.floor_le (show 0 ≤ 2 * (H * D) by positivity)]
  obtain ⟨a,rfl⟩ := lowland_of hx.1
  refine Finset.mem_image.mpr ⟨key a, Finset.mem_range.mpr (Nat.lt_succ_of_le ?_), ?_⟩
  · apply Nat.floor_mono
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp hx.size).2]) hD.le
  · have ex : ∃ b, Grain n w r (Q b) ∧ key b = key a := ⟨_,hx,rfl⟩
    unfold pick
    rw [dite_eq_left ex]
    obtain ⟨hb,he⟩ := ex.choose_spec
    generalize ex.choose = b at *
    apply hb.spaced hr hx
    have dist : |cell b - cell a| ≤ 1 := by
      have h₁ := low b hb
      have h₂ : cell b < key b + 1 := Nat.lt_floor_add_one _
      rw [he] at h₁ h₂
      have h₃ : cell a < key a + 1 := Nat.lt_floor_add_one _
      rw [abs_le]
      constructor <;> linarith [low a hx]
    simp only [cell, ← sub_mul, add_sub_add_right_eq_sub, abs_mul, abs_of_pos hD] at dist
    rw [Real.exp_neg, ← one_div]
    exact (le_div_iff₀ hD).mpr dist

end Studio
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
