module

public import OAI.NumberTheory.Langlands.Fr.RibbonCost
public import OAI.NumberTheory.Langlands.Fr.Ribbon.RibbonSum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
The sum of one shifted ribbon slice with another uses coordinatewise minima.
At rational (depth/log p) shifts this holds literally. The gap formula then extends by continuity.

Integrate the fiber gap.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Fr

open Matrix Digit LatticeModifications.Period

set_option autoImplicit false

variable {p : ℕ} [Fact p.Prime] {ι : Type}
local notation "A" => AinfC p
local notation "R" => FrameC p
local notation "Mod" => Submodule A (ι → R)

section

variable [Fintype ι] [DecidableEq ι]
variable (g b : GL ι ℚ_[p])
local notation "G" => fiber p (DA p (Rel g b))
local notation "st" => Digit.std p (DA p (Rel g b))
variable {d D : ℝ}

omit [Fintype ι] [DecidableEq ι] in
open scoped Pointwise in
lemma lag_q_lag {q : ℚ} (hq : 0 ≤ q) (hd : 0 ≤ d) (M : Mod) :
    lag (q * logP p) (lag d M) = lag (q * logP p + d) M := by
  rw [lag_q, add_comm, lag_add_q hd hq]

omit [Fintype ι] [DecidableEq ι] in
private lemma lag_min (s t : ℝ) (M : Mod) :
    lag (min s t) M = lag s M ⊔ lag t M := by
  rcases le_total s t with h | h
  · rw [min_eq_left h, sup_eq_left.mpr (lag_anti h)]
  · rw [min_eq_right h, sup_eq_right.mpr (lag_anti h)]

namespace Ribbon

variable {α : Type} {r : Ribbon p ι α} {c : α → Cell p ι} {f f' : α → ι → ℝ}

variable {s t : ℝ}

lemma Ordered.mix_shift (hf : r.Ordered c f s) (hf' : r.Ordered c f' t) (hd : 0 ≤ d) :
    r.Ordered c (fun a i => min (d + f a i) (f' a i)) (min (d+s) t) := by
  refine ⟨fun a ha i hi => ?_, ?_⟩
  · obtain ⟨hs, hs'⟩ := hf.mem a ha i hi
    obtain ⟨ht, ht'⟩ := hf'.mem a ha i hi
    exact ⟨le_min (add_nonneg hd hs) ht, min_le_min (add_le_add le_rfl hs') ht'⟩
  · exact (hf.desc.and hf'.desc).imp fun ⟨h, k⟩ i hi j hj =>
      min_le_min (add_le_add le_rfl (h i hi j hj)) (k i hi j hj)

private lemma lag_melt_le {M : Mod} :
    lag d (r.melt c f) ≤ M ↔ lag d (deck r.last) ≤ M ∧
      ∀ a ∈ r.steps, ∀ i ∈ (c a).pick, lag d (lag (f a i) (thread (c a).frame i)) ≤ M := by
  simp only [melt, Cell.paint, thread, lag_sup, lag_iSup, sup_le_iff, iSup_le_iff]

lemma lag_melt_sup {q : ℚ} (hq : 0 ≤ q) (hf : r.Ordered c f s) (f' : α → ι → ℝ) :
    lag (q * logP p) (r.melt c f) ⊔ r.melt c f' =
      r.melt c (fun a i => min (q * logP p + f a i) (f' a i)) := by
  refine eq_of_forall_ge_iff fun M => ?_
  rw [sup_le_iff, lag_melt_le]
  simp only [melt_le, Cell.paint_le, lag_min, sup_le_iff]
  constructor
  · rintro ⟨⟨_, h⟩, hm, h'⟩
    refine ⟨hm, fun a ha i hi => ⟨?_, h' a ha i hi⟩⟩
    rw [← lag_q_lag hq (hf.mem a ha i hi).1]
    exact h a ha i hi
  · rintro ⟨hm, h⟩
    refine ⟨⟨lag_le_self.trans hm, fun a ha i hi => ?_⟩, hm, fun a ha i hi => (h a ha i hi).2⟩
    rw [lag_q_lag hq (hf.mem a ha i hi).1]
    exact (h a ha i hi).1

variable {g b} [API p]

omit [API p] in
private lemma shift_min_floor (u v : ℝ) :
    shift (min u v) st = shift u st ⊔ shift v st := by
  rcases le_total u v with h | h
  · rw [min_eq_left h, sup_eq_left.mpr (shift_anti h)]
  · rw [min_eq_right h, sup_eq_right.mpr (shift_anti h)]

lemma Band.shift_sup {q : ℚ} (hr : Band g b D r c) (hq : 0 ≤ q)
    (hs : s ∈ Set.Icc 0 D) (ht : t ∈ Set.Icc 0 D) (hf : r.Ordered c f s) (f' : α → ι → ℝ) :
    shift (q * logP p) (bead g b r c s f) ⊔ bead g b r c t f' =
      bead g b r c (min (q * logP p + s) t) (fun a i => min (q * logP p + f a i) (f' a i)) := by
  have hq0 : 0 ≤ q * logP p := mul_nonneg (by exact_mod_cast hq) (logP_pos p).le
  have hD := hs.1.trans hs.2
  have e : shift (q * logP p) (shift s st) = shift (q * logP p + s) st := by
    rw [shift_q, qshift_shift]
  unfold bead
  rw [slice_shorten g b hs.1 hs.2 (hr.melt_le _), slice_shorten g b ht.1 ht.2 (hr.melt_le _),
    slice_shorten g b (le_min (add_nonneg hq0 hs.1) ht.1) ((min_le_right ..).trans ht.2)
      (hr.melt_le _), Digit.shift_sup, e, shift_min_floor,
    ← lag_melt_sup hq hf, slice_sup g b (lag_le_self.trans (hr.melt_le _)),
    slice_lag g b hD hq0 (hr.melt_le _),
    sup_assoc _ (shift D st), sup_eq_right.mpr (slice_between g b hD _).1]
  ac_rfl

def hinge (s t d : ℝ) := max (t - s - d) 0

private lemma hinge_eq (s t d : ℝ) : hinge s t d = t - min (d+s) t := by
  unfold hinge
  rcases le_total (d+s) t with h | h
  · rw [min_eq_left h, max_eq_left (by linarith)]; ring
  · rw [min_eq_right h, max_eq_right (by linarith), sub_self]

open Filter Topology

private lemma eq_extension (p : ℕ) [Fact p.Prime] {x y : ℝ → ℝ}
    (hx : Continuous x) (hy : Continuous y)
    (h : ∀ q : ℚ, 0 ≤ q → x (q * logP p) = y (q * logP p))
    (hd : 0 ≤ d) : x d = y d := by
  by_contra hh
  obtain ⟨ε, he, hball⟩ := Metric.isOpen_iff.mp (isOpen_ne_fun hx hy) d hh
  obtain ⟨q, hq, hq'⟩ := exists_depth_between p (lt_add_of_pos_right d he)
  have hmem : q * logP p ∈ Metric.ball d ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hq)]
    linarith only [hq']
  exact hball hmem (h q (Rat.cast_nonneg.mp (nonneg_of_mul_nonneg_left (hd.trans hq.le)
    (logP_pos p))))

variable [(fiber p (DA p (Rel g b))).Laws]

lemma Band.gap (hr : Band g b D r c)
    (hs : s ∈ Set.Icc 0 D) (ht : t ∈ Set.Icc 0 D)
    (hf : r.Ordered c f s) (hf' : r.Ordered c f' t) (hd : 0 ≤ d) :
    (G).gap ((G).delta d (bead g b r c s f)) (bead g b r c t f') =
      fare g r.first * hinge s t d + r.sum c (fun a i => hinge (f a i) (f' a i) d) := by
  have vs : (G).valid (bead g b r c s f) := slice_valid g b hs.1 _
  have vt : (G).valid (bead g b r c t f') := slice_valid g b ht.1 _
  have cont (u v : ℝ) : Continuous (hinge u v) := by unfold hinge; fun_prop
  refine eq_extension p ((G).continuous_gap_delta vs vt)
    ((continuous_const.mul (cont s t)).add (continuous_sum r c
      (fun a i => cont (f a i) (f' a i)))) ?_ hd
  intro q hq
  have hq0 : 0 ≤ q * logP p := mul_nonneg (by exact_mod_cast hq) (logP_pos p).le
  have mix := hf.mix_shift hf' hq0
  have hmix := hr.mono ((min_le_right (q * logP p + s) _).trans ht.2)
  have e := hr.shift_sup hq hs ht hf f'
  change (G).delta _ _ ⊔ _ = _ at e
  rw [gap_eq_cost_sup G ((G).valid_delta _ vs) vt, e,
    (hr.mono ht.2).cost ht.1 hf', hmix.cost (le_min (add_nonneg hq0 hs.1) ht.1) mix]
  simp only [Pi.add_apply, Pi.mul_apply, hinge_eq]
  rw [sum_sub r c f' (fun a i => min (q * logP p + f a i) (f' a i))]
  ring

end Ribbon
end

open MeasureTheory Set

namespace Ribbon

private lemma hinge_integral (s t : ℝ) :
    IntegrableOn (hinge s t) (Ioi 0) ∧
    2 * ∫ d in Ioi 0, hinge s t d = (max (t-s) 0)^2 := by
  let m := max (t-s) 0
  have hm : 0 ≤ m := le_max_right ..
  have hsmall : EqOn (hinge s t) (fun d => m-d) (Ioc 0 m) := by
    intro d hd
    have hpos := hd.1.trans_le hd.2
    have he : m = t-s := by
      rcases max_choice (t-s) 0 with h | h
      · exact h
      · exact False.elim (ne_of_gt hpos h)
    rw [hinge, ← he, max_eq_left (sub_nonneg.mpr hd.2)]
  have hlarge : EqOn (hinge s t) (fun _ => 0) (Ioi m) :=
    fun _ hd => max_eq_right (sub_nonpos.mpr ((le_max_left ..).trans (le_of_lt hd)))
  have hi : IntegrableOn (hinge s t) (Ioc 0 m) :=
    (show Continuous (hinge s t) by unfold hinge; fun_prop).integrableOn_Ioc
  have hj : IntegrableOn (hinge s t) (Ioi m) :=
    integrableOn_zero.congr_fun hlarge.symm measurableSet_Ioi
  rw [← Ioc_union_Ioi_eq_Ioi hm]
  refine ⟨hi.union hj, ?_⟩
  change _ = m^2
  rw [setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hi hj,
    setIntegral_congr_fun measurableSet_Ioi hlarge, integral_zero, add_zero,
    setIntegral_congr_fun measurableSet_Ioc hsmall, ← intervalIntegral.integral_of_le hm,
    intervalIntegral.integral_sub intervalIntegrable_const (continuous_id'.intervalIntegrable ..),
    intervalIntegral.integral_const, integral_id, smul_eq_mul]
  ring

private lemma max_sq_add (s t : ℝ) :
    max (t-s) 0 ^ 2 + max (s-t) 0 ^ 2 = (s-t)^2 := by
  rcases le_total s t with h | h
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]; ring
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]; ring

variable [Fintype ι] [DecidableEq ι]
variable (g b : GL ι ℚ_[p])
local notation "G" => fiber p (DA p (Rel g b))
local notation "st" => Digit.std p (DA p (Rel g b))
variable {d D : ℝ}

variable {α : Type} {r : Ribbon p ι α} {c : α → Cell p ι} {f f' : α → ι → ℝ}

variable {g b} {s t : ℝ} [API p] [(fiber p (DA p (Rel g b))).Laws]

private lemma directed (hr : Band g b D r c)
    (hs : s ∈ Icc 0 D) (ht : t ∈ Icc 0 D)
    (hf : r.Ordered c f s) (hf' : r.Ordered c f' t) :
    2 * ∫ d in Ioi (0 : ℝ),
      (G).gap ((G).delta d (bead g b r c s f)) (bead g b r c t f') =
      fare g r.first * max (t-s) 0 ^ 2 + r.sum c (fun a i => max (f' a i - f a i) 0 ^ 2) := by
  let w (d : ℝ) (a : α) (i : ι) := hinge (f a i) (f' a i) d
  have hi : ∀ a ∈ r.steps, ∀ i ∈ (c a).pick, IntegrableOn (fun d => w d a i) (Ioi 0) :=
    fun _ _ _ _ => (hinge_integral ..).1
  rw [setIntegral_congr_fun measurableSet_Ioi
    (g := fun d => fare g r.first * hinge s t d + r.sum c (w d))
    (fun d hd => hr.gap hs ht hf hf' (le_of_lt hd)),
    integral_add ((hinge_integral s t).1.const_mul _) (integrable_sum hi),
    integral_const_mul, integral_sum hi, mul_add, mul_left_comm, (hinge_integral s t).2,
    ← sum_mul_left]
  exact congrArg (_ + ·) (sum_congr fun _ _ _ _ => (hinge_integral ..).2)

lemma Band.dSq (hr : Band g b D r c)
    (hs : s ∈ Icc 0 D) (ht : t ∈ Icc 0 D)
    (hf : r.Ordered c f s) (hf' : r.Ordered c f' t) :
    (G).dSq (bead g b r c s f) (bead g b r c t f') =
      fare g r.first * (s-t)^2 + r.sum c (fun a i => (f a i - f' a i)^2) := by
  have vs : (G).valid (bead g b r c s f) := slice_valid g b hs.1 _
  have vt : (G).valid (bead g b r c t f') := slice_valid g b ht.1 _
  rw [(G).dSq_split vs vt, mul_add, directed hr hs ht hf hf', directed hr ht hs hf' hf,
    add_add_add_comm, ← mul_add, max_sq_add, ← sum_add]
  exact congrArg (_ + ·) (sum_congr fun _ _ _ _ => max_sq_add ..)

end Ribbon
end OAI.NumberTheory.Langlands.Fr
