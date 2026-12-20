module

public import OAI.NumberTheory.BSD.C04.Ambient.Basic
public import OAI.NumberTheory.HeckeWeil.AR.AngleAPI

/-!
# Directed gaps and overlap

Useful inequalities; construction from reductions; stability under
rescaling duration, restricting the generic cuts, and averaging.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.C04

variable {V : Type*} {L : Type*} [RankLat L]

namespace IsLocalGap

variable {g : ℝ → L → L → ℝ} (h : IsLocalGap g)
variable {x y z x' y' : L} {d d' : ℝ}

include h

lemma of_le (hxy : x ≤ y) (d) : g d x y = 0 :=
  le_antisymm ((h.le_gap ..).trans_eq (by rw [gap_of_le hxy, mul_zero])) (h.nonneg ..)

lemma self (d x) : g d x x = 0 := h.of_le le_rfl d

lemma of_nonpos (hd : d ≤ 0) (x y) : g d x y = 0 :=
  le_antisymm ((h.le_gap ..).trans_eq (by rw [max_eq_right hd, zero_mul])) (h.nonneg ..)

lemma of_ge (hyx : y ≤ x) (d) : g d x y = max d 0 * (len x - len y) := by
  rw [← h.sub_rev, h.of_le hyx, sub_zero]

lemma mono_left (hx : x ≤ x') (d y) : g d x y ≤ g d x' y :=
  (h.triangle d x x' y).trans_eq (by rw [h.of_le hx, zero_add])

lemma anti_right (hy : y' ≤ y) (d x) : g d x y ≤ g d x y' :=
  (h.triangle d x y' y).trans_eq (by rw [h.of_le hy, add_zero])

lemma mono (hd : d ≤ d') (hx : x ≤ x') (hy : y' ≤ y) : g d x y ≤ g d' x' y' :=
  (h.mono_d hd x y).trans ((h.mono_left hx ..).trans (h.anti_right hy ..))

lemma zero_mono (h' : g d' x' y' = 0) (hd : d ≤ d') (hx : x ≤ x') (hy : y' ≤ y) :
    g d x y = 0 :=
  le_antisymm ((h.mono hd hx hy).trans_eq h') (h.nonneg ..)

lemma zero_trans (hxy : g d x y = 0) (hyz : g d y z = 0) : g d x z = 0 :=
  le_antisymm ((h.triangle d x y z).trans_eq (by rw [hxy, hyz, add_zero])) (h.nonneg ..)

lemma sub_le (d x y x' y') :
    g d x y - g d x' y' ≤ max d 0 * (gap x x' + gap y' y) := by
  rw [mul_add]
  linarith only [h.triangle d x x' y, h.triangle d x' y' y, h.le_gap d x x', h.le_gap d y' y]

lemma dist_le (d x y x' y') :
    dist (g d x y) (g d x' y') ≤ max d 0 * (dist x x' + dist y y') := by
  have h0 (z w : L) : gap z w ≤ dist z w := (gap_le_d1 ..).trans_eq (dist_eq_d1 ..).symm
  rw [Real.dist_eq, abs_sub_le_iff]
  constructor
  · rw [dist_comm y]
    exact (h.sub_le ..).trans (mul_le_mul_of_nonneg_left (add_le_add (h0 ..) (h0 ..))
      (le_max_right ..))
  · rw [dist_comm x]
    exact (h.sub_le ..).trans (mul_le_mul_of_nonneg_left (add_le_add (h0 ..) (h0 ..))
      (le_max_right ..))

lemma dist_duration_le (d e x y) :
    dist (g d x y) (g e x y) ≤ dist (max d 0) (max e 0) * gap x y := by
  wlog he : e ≤ d generalizing d e
  · rw [dist_comm, dist_comm (max d 0)]
    exact this e d (le_of_not_ge he)
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (h.mono_d he x y)), Real.dist_eq,
    abs_of_nonneg (sub_nonneg.mpr (max_le_max he le_rfl))]
  exact h.sub_d he x y

lemma tendsto {ι : Type*} {D : ι → ℝ} {X Y : ι → L} {l : Filter ι}
    (hd : Tendsto D l (𝓝 d)) (hx : Tendsto X l (𝓝 x)) (hy : Tendsto Y l (𝓝 y)) :
    Tendsto (fun i => g (D i) (X i) (Y i)) l (𝓝 (g d x y)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hd' := hd.max (tendsto_const_nhds (x := (0 : ℝ)))
  have hu := (hd'.mul ((tendsto_iff_dist_tendsto_zero.mp hx).add
    (tendsto_iff_dist_tendsto_zero.mp hy))).add
    ((tendsto_iff_dist_tendsto_zero.mp hd').mul_const (gap x y))
  rw [add_zero, mul_zero, zero_mul, add_zero] at hu
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) hu
  exact (dist_triangle _ (g (D i) x y) _).trans (add_le_add (h.dist_le ..) (h.dist_duration_le ..))

lemma restrict (x : L) :
    IsLocalGap (fun d (y z : Set.Iic x) => g d y z) where
  nonneg d y z := h.nonneg d y z
  le_gap d y z := h.le_gap d y z
  sub_rev d y z := h.sub_rev d y z
  triangle d y z w := h.triangle d y z w
  mono_d hd y z := h.mono_d hd y z
  sub_d hd y z := h.sub_d hd y z

lemma scale {s : ℝ} (hs : 0 < s) :
    IsLocalGap (fun d x y => s * g (d / s) x y) := by
  have hh (d : ℝ) : s * max (d / s) 0 = max d 0 := by
    rw [mul_max_of_nonneg _ _ hs.le, mul_div_cancel₀ _ hs.ne', mul_zero]
  refine ⟨fun _ _ _ => mul_nonneg hs.le (h.nonneg ..), ?_, ?_, ?_, ?_, ?_⟩
  · exact fun _ _ _ => (mul_le_mul_of_nonneg_left (h.le_gap ..) hs.le).trans_eq
      (by rw [← mul_assoc, hh])
  · intro d x y
    rw [← mul_sub, h.sub_rev, ← mul_assoc, hh]
  · exact fun _ _ _ _ => (mul_le_mul_of_nonneg_left (h.triangle ..) hs.le).trans_eq (mul_add ..)
  · exact fun hd _ _ => mul_le_mul_of_nonneg_left
      (h.mono_d (div_le_div_of_nonneg_right hd hs.le) ..) hs.le
  · intro d d' hd x y
    rw [← mul_sub]
    exact (mul_le_mul_of_nonneg_left (h.sub_d (div_le_div_of_nonneg_right hd hs.le) x y)
      hs.le).trans_eq (by rw [← mul_assoc, mul_sub, hh, hh])

omit h in
lemma average {ι : Type*} {gs : ι → ℝ → L → L → ℝ}
    (avg : (ι → ℝ) →ₗ[ℝ] ℝ) (mono : Monotone avg) (const : ∀ a : ℝ, avg (fun _ => a) = a)
    (h : ∀ i, IsLocalGap (gs i)) :
    IsLocalGap (fun d x y => avg fun i => gs i d x y) where
  nonneg d x y := (const 0).ge.trans (mono fun i => (h i).nonneg ..)
  le_gap d x y := le_trans (mono fun i => (h i).le_gap ..) (const _).le
  sub_rev d x y := by
    rw [← map_sub]
    exact Eq.trans (congrArg avg (funext fun i => (h i).sub_rev ..)) (const _)
  triangle d x y z := by
    rw [← map_add]
    exact mono fun i => (h i).triangle ..
  mono_d hd x y := mono fun i => (h i).mono_d hd ..
  sub_d hd x y := by
    rw [← map_sub]
    exact le_trans (mono fun i => (h i).sub_d hd ..) (const _).le

end IsLocalGap

section

variable {X : Type*} [ShiftLat X] {S : L → ℝ → X} (h : IsSpec S)
include h

lemma _root_.OAI.NumberTheory.HeckeWeil.AR.IsSpec.posPart (x d) : S x (max d 0) = S x d := by
  rcases le_total 0 d with hd | hd
  · rw [max_eq_left hd]
  · rw [max_eq_right hd, h.nonpos _ le_rfl, h.nonpos _ hd]

lemma _root_.OAI.NumberTheory.HeckeWeil.AR.IsSpec.len_all (x d) : len (S x d) = max d 0 * len x :=
  (congrArg len (h.posPart x d).symm).trans (h.len _ (le_max_right ..))

lemma _root_.OAI.NumberTheory.HeckeWeil.AR.IsSpec.defect_mono {d e : ℝ} (hd : 0 ≤ d) (he : d ≤ e)
    (x y) : defect S x y d ≤ defect S x y e := by
  rw [h.defect_inf _ _ hd, h.defect_inf _ _ (hd.trans he)]
  simpa only [inf_inf_distrib_right, h.inf_anchor _ hd he] using
    (gap_inf_right_le (S x e ⊓ S y e) (S (x ⊓ y) e) (anchor d))

lemma _root_.OAI.NumberTheory.HeckeWeil.AR.IsSpec.isLocalGap :
    IsLocalGap (fun d x y => gap (S x d) (S y d)) where
  nonneg _ _ _ := gap_nonneg ..
  le_gap d x y := by
    rw [← h.posPart x d, ← h.posPart y d]
    exact h.gap_le _ _ (le_max_right ..)
  sub_rev _ _ _ := by rw [gap_sub_rev, h.len_all, h.len_all, mul_sub]
  triangle _ _ _ _ := gap_triangle ..
  mono_d {d e} he x y := by
    rw [← h.posPart x d, ← h.posPart y d, ← h.posPart x e, ← h.posPart y e]
    rw [← h.inf_anchor x (le_max_right ..) (max_le_max he le_rfl),
      ← h.inf_anchor y (le_max_right ..) (max_le_max he le_rfl)]
    exact gap_inf_right_le ..
  sub_d {d e} he x y := by
    have h' := h.defect_mono (d := max d 0) (le_max_right ..) (max_le_max he le_rfl) x y
    rw [h.defect_gap _ _ (le_max_right ..), h.defect_gap _ _ (le_max_right ..),
      h.posPart, h.posPart, h.posPart, h.posPart] at h'
    linarith only [h']

end

namespace Ambient

variable (A : Ambient V) (v : V) {x x' y y' z : A.L} {d e : ℝ}

lemma overlap_comm (d x y) : A.overlap v d x y = A.overlap v d y x := by
  unfold overlap
  linarith only [(A.isLocalGap v).sub_rev d x y]

lemma overlap_of_le (h : x ≤ y) (d) : A.overlap v d x y = max d 0 * len x := by
  rw [overlap, (A.isLocalGap v).of_le h, sub_zero]

lemma overlap_self (d x) : A.overlap v d x x = max d 0 * len x :=
  A.overlap_of_le v le_rfl _

lemma overlap_le (d x y) : A.overlap v d x y ≤ max d 0 * len x :=
  sub_le_self _ ((A.isLocalGap v).nonneg ..)

lemma overlap_of_nonpos (h : d ≤ 0) (x y) : A.overlap v d x y = 0 := by
  rw [overlap, (A.isLocalGap v).of_nonpos h, max_eq_right h, zero_mul, sub_zero]

lemma overlap_bot (d x) : A.overlap v d ⊥ x = 0 := by
  rw [A.overlap_of_le v bot_le, len_bot, mul_zero]

lemma overlap_mono_right (hy : y ≤ y') (d x) : A.overlap v d x y ≤ A.overlap v d x y' :=
  sub_le_sub_left ((A.isLocalGap v).anti_right hy d x) _

lemma overlap_mono_left (hx : x ≤ x') (d y) : A.overlap v d x y ≤ A.overlap v d x' y := by
  rw [overlap_comm, A.overlap_comm v d x']
  exact A.overlap_mono_right v hx d y

lemma overlap_nonneg (d x y) : 0 ≤ A.overlap v d x y :=
  (A.overlap_bot v d y).ge.trans (A.overlap_mono_left v bot_le ..)

lemma overlap_sub_ge (hd : d ≤ e) (x y) :
    (max e 0 - max d 0) * len (x ⊓ y) ≤ A.overlap v e x y - A.overlap v d x y := by
  have h := (A.isLocalGap v).sub_d hd x y
  rw [gap_eq] at h
  unfold overlap
  linarith only [h]

lemma overlap_mono_d (hd : d ≤ e) (x y) : A.overlap v d x y ≤ A.overlap v e x y :=
  sub_nonneg.mp ((mul_nonneg (sub_nonneg.mpr (max_le_max hd le_rfl)) (len_nonneg _)).trans
    (A.overlap_sub_ge v hd x y))

lemma overlap_mono (hd : d ≤ e) (hx : x ≤ x') (hy : y ≤ y') :
    A.overlap v d x y ≤ A.overlap v e x' y' :=
  (A.overlap_mono_d v hd ..).trans ((A.overlap_mono_left v hx ..).trans
    (A.overlap_mono_right v hy ..))

lemma tendsto_overlap {ι : Type*} {D : ι → ℝ} {X Y : ι → A.L} {l : Filter ι}
    (hd : Tendsto D l (𝓝 d)) (hx : Tendsto X l (𝓝 x)) (hy : Tendsto Y l (𝓝 y)) :
    Tendsto (fun i => A.overlap v (D i) (X i) (Y i)) l (𝓝 (A.overlap v d x y)) :=
  ((hd.max tendsto_const_nhds).mul hx.len).sub ((A.isLocalGap v).tendsto hd hx hy)

lemma localGap_eq_zero_iff (hd : 0 ≤ d) :
    A.localGap v d x y = 0 ↔ A.overlap v d x y = d * len x := by
  rw [overlap, max_eq_left hd, sub_eq_self]

end Ambient

end OAI.NumberTheory.BSD.C04
