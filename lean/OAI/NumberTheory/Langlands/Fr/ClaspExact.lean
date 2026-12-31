module

public import OAI.NumberTheory.Langlands.Fr.Clasp.ClaspPrice
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
Clasp calibration and bounds.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Fr.Clasp

open Matrix Digit LatticeModifications.Period MeasureTheory
set_option autoImplicit false

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {α : Type}
variable {r : ℝ → Clasp p ι α} {c : α → Cell p ι}
variable {g b : GL ι ℚ_[p]} {T B h k : ℝ}
variable {d d' : α → ι → ℝ}

local notation "rs" => (fun u => Clasp.joined (r u))
local notation "ctr" => (fun u => Clasp.mid (r u))
local notation "bill" => Ribbon.bill rs (cells c)
local notation "P" => physical p (Rel g b)
local notation "sh" => shell r c g b
local notation "w" => warm r c g b T B

variable {x : Clasp p ι α} {a : Bool × α}

lemma mem_steps (ha : a ∈ x.joined.steps) :
    a.2 ∈ x.hot ++ x.cold := by
  rcases List.mem_append.mp ha with h|h
  · obtain ⟨_,h,rfl⟩ := List.mem_map.mp h
    exact List.mem_append_left _ ‹_›
  · obtain ⟨_,h,rfl⟩ := List.mem_map.mp h
    exact List.mem_append_right _ ‹_›

/-- Uniform coordinate bound. -/
def Small (r : ℝ → Clasp p ι α) (c : α → Cell p ι) (d : α → ι → ℝ) (v : ℝ) : Prop :=
  ∀ u ∈ slit p, ∀ a ∈ (r u).hot ++ (r u).cold, ∀ i ∈ (c a).pick, |d a i| ≤ v

lemma Spaced.small (hd : Spaced r c h d) (hh : 0 ≤ h) : Small r c d h := by
  intro u hu a ha i hi
  rw [abs_le]
  rcases List.mem_append.mp ha with ha|ha
  · obtain ⟨h1,h2⟩ := (hd u hu).hot a ha i hi
    exact ⟨h1,h2.trans hh⟩
  · obtain ⟨h1,h2⟩ := (hd u hu).cold a ha i hi
    exact ⟨(neg_nonpos.mpr hh).trans h1,h2⟩

variable {v : ℝ}

lemma Small.shift (hd : Small r c d v) {u} (hu : u ∈ slit p)
    (ha : a ∈ (r u).joined.steps) {i} (hi : i ∈ (cells c a).pick) :
    |shift d u a i| ≤ v := by
  rw [Clasp.shift, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact le_trans (mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr hu.2))
    (hd u hu a.2 (mem_steps ha) i hi)

namespace Based

variable (hr : Based r c g b T B h k)
include hr
local notation "K" => pad p ι k

lemma le_pad : 2 ≤ K := by
  unfold pad
  have := hr.k_nonneg
  have := logP_pos p
  exact le_trans (by norm_num : (2:ℝ) ≤ 4) (le_add_of_nonneg_right (by positivity))

lemma abs_bill {f : ℝ → Bool × α → ι → ℝ}
    (hv : 0 ≤ v)
    (hf : ∀ u ∈ slit p, ∀ a ∈ (r u).joined.steps, ∀ i ∈ (cells c a).pick, |f u a i| ≤ v) :
    |bill f| ≤ K * v := by
  have hp := logP_pos p
  have hk := hr.k_nonneg
  have hs : ∀ u ∈ slit p, ‖(r u).joined.sum (cells c) (f u)‖ ≤ k * (Fintype.card ι * v) := by
    intro u hu
    rw [Ribbon.sum_slots]
    have hh : (((r u).joined.steps.length):ℝ) ≤ k := by
      simpa [joined] using hr.count u hu
    refine le_trans (norm_sum_le _ _) (le_trans (Finset.sum_le_sum
      (g:=fun _ => Fintype.card ι * v) fun j _ => ?_) ?_)
    · refine le_trans (norm_sum_le _ _) (le_trans (Finset.sum_le_sum
        (fun i hi => hf u hu _ (List.getElem_mem _) i hi)) ?_)
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ _) hv
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hh (by positivity)
  refine le_trans (norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top hs) ?_
  have : volume.real (Set.Ioc (-logP p) 0) = logP p := by simp [hp.le]
  rw [this, show k * (Fintype.card ι * v) * logP p =
    (logP p * Fintype.card ι * k) * v by ring]
  unfold pad
  refine mul_le_mul_of_nonneg_right ?_ hv
  linarith [show 0 ≤ logP p * Fintype.card ι * k by positivity]

lemma abs_offset (hv : 0 ≤ v) (hd : Small r c d v) :
    |bill (shift d)| ≤ K * v :=
  hr.abs_bill hv fun _ hu _ ha _ hi => hd.shift hu ha hi

lemma abs_moment (hv : 0 ≤ v) (hd : Small r c d v) :
    |moment r c d| ≤ K * v := by
  rw [moment_eq]
  apply hr.abs_bill hv
  intro u hu a ha i hi
  simp only [light]
  split
  · rw [one_mul]
    exact hd.shift hu ha hi
  · rwa [zero_mul, abs_zero]

lemma abs_energy (hd : Small r c d v) :
    |energy r c d| ≤ (K * v)^2 := by
  rw [mul_pow]
  refine le_trans (hr.abs_bill (sq_nonneg v) ?_) <|
    mul_le_mul_of_nonneg_right (le_self_pow₀ (hr.le_pad.trans' (by norm_num)) (by decide)) (sq_nonneg _)
  intro u hu a ha i hi
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hd.shift hu ha hi) _

lemma offset_sub :
    bill (shift (d - d')) = bill (shift d) - bill (shift d') := by
  rw [← Ribbon.bill_sub]
  · apply Ribbon.bill_congr
    intros
    simp [shift, mul_sub]
  all_goals apply hr.integrable; unfold shift; fun_prop

lemma moment_sub :
    moment r c (d - d') = moment r c d - moment r c d' := by
  convert hr.affine_moment (d:=d) (d':=d') (-1) using 1
  · simp [sub_eq_add_neg]
  · ring

variable [DegreeAPI p] [RibbonAPI p]

lemma ready (hd : Spaced r c h d) :
    (w d).Ready (rate g ctr) (K*h) T B (Fr.path g b ctr T) := by
  have hu : T ∈ Set.Icc B T := ⟨hr.range, le_rfl⟩
  have hl : B ∈ Set.Icc B T := ⟨le_rfl, hr.range⟩
  have hs := hd.small hr.nonneg
  unfold warm
  refine ⟨hr.window hd hu, hr.window hd hl, hr.abs_moment hr.nonneg hs,
    ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only
  · rw [hr.cost hd hu, add_sub_cancel_left]
    exact hr.abs_offset hr.nonneg hs
  · rw [hr.cost hd hl, add_sub_cancel_left]
    exact hr.abs_offset hr.nonneg hs
  · rw [hr.norm hd hu, hr.norm hd hl]; ring
  · rw [hr.norm hd hl, add_sub_cancel_left]
    exact hr.abs_energy hs
  · simp [hr.metric hd hu hd hl]
  · rw [← dSq_congr (fun _ _ => rfl) (hr.path T), hr.dSq hu hd hr.zero, sub_zero]
    exact le_trans (le_abs_self _) (hr.abs_energy hs)

omit [DegreeAPI p] in
lemma norm_sub {t ε : ℝ} (ht : t ∈ Set.Icc B T)
    (hd : Spaced r c h d) (hd' : Spaced r c h d')
    (hε : 0 ≤ ε) (hs : Small r c (d-d') (T*ε)) :
    |(P).dSq (sh d t) (P).std - (P).dSq (sh d' t) (P).std| ≤ (K*T)^2*ε := by
  rw [dSq_congr (eqOn d t) (fun _ _ => rfl),
    dSq_congr (eqOn d' t) (fun _ _ => rfl),
    (hr.cal hd ht).norm, (hr.cal hd' ht).norm, add_sub_add_left_eq_sub,
    ← Ribbon.bill_sub]
  · have hT := hr.nonnegT
    have hK : 0 ≤ K := le_trans (by norm_num) hr.le_pad
    refine le_trans (hr.abs_bill (v:=2*T*(T*ε)) (by positivity) ?_) ?_
    swap
    · calc
        _ ≤ K * (K*T*(T*ε)) := by gcongr; exact hr.le_pad
        _ = _ := by ring
    intro u hu a ha i hi
    have hx := ((hr.weights hd ht.1).ord u hu).mem a ha i hi
    have hy := ((hr.weights hd' ht.1).ord u hu).mem a ha i hi
    have hxy : |temp d t u a i - temp d' t u a i| ≤ T * ε := by
      simpa [temp, shift, mul_sub] using hs.shift hu ha hi
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg hx.1 hy.1)]
    exact mul_le_mul (by linarith [hx.2, hy.2, ht.2]) hxy (abs_nonneg _) (by positivity)
  all_goals apply hr.integrable; unfold temp; fun_prop

lemma tiny {ε : ℝ} (hd : Spaced r c h d) (hd' : Spaced r c h d')
    (hε : 0 ≤ ε) (hs : Small r c (d-d') (T*ε)) :
    (w d).Tiny (w d') (K*T) ε := by
  have hu : T ∈ Set.Icc B T := ⟨hr.range, le_rfl⟩
  have hl : B ∈ Set.Icc B T := ⟨le_rfl, hr.range⟩
  have hv := mul_nonneg hr.nonnegT hε
  have e (t) (ht : t ∈ Set.Icc B T) :
      (P).dSq (sh d t) (sh d' t) ≤ (K*T*ε)^2 := by
    rw [hr.dSq ht hd hd', mul_assoc]
    exact le_trans (le_abs_self _) (hr.abs_energy hs)
  have f (t) (ht : t ∈ Set.Icc B T) :
      |(P).cost (sh d t) - (P).cost (sh d' t)| ≤ K*T*ε := by
    rw [hr.cost hd ht, hr.cost hd' ht, add_sub_add_left_eq_sub, ← hr.offset_sub, mul_assoc]
    exact hr.abs_offset hv hs
  refine ⟨e _ hu, e _ hl, ?_, f _ hu, f _ hl,
    hr.norm_sub hu hd hd' hε hs, hr.norm_sub hl hd hd' hε hs⟩
  simp only [warm, ← hr.moment_sub, mul_assoc]
  exact hr.abs_moment hv hs

lemma affine {v : α → ι → ℝ} {s : Set ℝ}
    (hs : ∀ t ∈ s, Spaced r c h (d + t • v)) :
    Warm.Affine (fun t => w (d + t • v)) s := by
  have e {z} (hz : z ∈ Set.Icc B T) : ∃ a, ∀ t ∈ s, ∀ u ∈ s,
      (P).dSq (sh (d + t • v) z) (sh (d + u • v) z) = a * (t-u)^2 := by
    refine ⟨energy r c v, fun t ht u hu => ?_⟩
    rw [hr.dSq hz (hs t ht) (hs u hu), add_sub_add_left_eq_sub, ← sub_smul, energy_smul, mul_comm]
  exact ⟨e ⟨hr.range, le_rfl⟩, e ⟨le_rfl, hr.range⟩,
    _, _, fun t _ => hr.affine_moment t⟩

lemma exact : Exact r c g b T B h k where
  first := hr.ribbon.bounds_first
  last := hr.ribbon.bounds_last
  mid := hr.center
  sandwich hd a b u hu := by
    rw [eqOn _ _ hu]
    have hc := hr.cal hd ⟨a,b⟩
    exact ⟨hc.lower u hu, hc.upper u hu⟩
  cost hd a b := by rw [hr.cost hd ⟨a,b⟩, ← hr.offset, add_assoc]
  ready := hr.ready
  tiny hd hd' e hs := hr.tiny hd hd' e hs
  affine := hr.affine

end Based
end OAI.NumberTheory.Langlands.Fr.Clasp

namespace OAI.NumberTheory.Langlands.Fr

theorem claspAPI (p : ℕ) [Fact p.Prime] [DegreeAPI p] [RibbonAPI p] :
    ClaspAPI p where exactness h := h.exact

end OAI.NumberTheory.Langlands.Fr
