module

public import OAI.Analysis.AsymptoticField.SmoothRepresentative.Open
public import Mathlib.Topology.MetricSpace.Thickening
import OAI.Analysis.AsymptoticField.Ultrametric

/-!
# Metric collars

Open strict-radius collars (`thicken`), phrased with norm inequalities.
In the sharp metric on 𝓡 these interact very well with the order:
an interval stays an interval, and there is a simple transitive relation
(`Fringe`) precisely describing the one-sided collar.
-/

open OAI.Analysis.AsymptoticField.SmoothRepresentative
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public section

namespace AsymptoticField

open Set

/-! ## General facts -/

section

/-- Open metric collar. -/
def thicken {X : Type*} [NormedAddCommGroup X] (r : ℝ) (s : Set X) : Set X :=
  {x | ∃ y ∈ s, ‖x - y‖ < r}

variable {X : Type*} [NormedAddCommGroup X] {x y : X} {r R : ℝ} {s t : Set X}

theorem thicken_eq_thickening (r : ℝ) (s : Set X) :
    thicken r s = Metric.thickening r s := by
  ext x
  rw [Metric.mem_thickening_iff]
  simp only [thicken, mem_ofPred_eq, dist_eq_norm]

theorem isOpen_thicken : IsOpen (thicken r s) :=
  thicken_eq_thickening r s ▸ Metric.isOpen_thickening

theorem subset_thicken (hr : 0 < r) : s ⊆ thicken r s :=
  fun x hx => ⟨x, hx, by simpa⟩

theorem thicken_mono (hr : r ≤ R) (hs : s ⊆ t) : thicken r s ⊆ thicken R t := by
  rintro x ⟨y, hy, h⟩
  exact ⟨y, hs hy, h.trans_le hr⟩

theorem thicken_radius_mono (hr : r ≤ R) : thicken r s ⊆ thicken R s :=
  thicken_mono hr Subset.rfl

theorem thicken_set_mono (hs : s ⊆ t) : thicken r s ⊆ thicken r t :=
  thicken_mono le_rfl hs

theorem thicken_pos (h : x ∈ thicken r s) : 0 < r := by
  obtain ⟨_, _, k⟩ := h
  exact (norm_nonneg _).trans_lt k

theorem thicken_union (r : ℝ) (s t : Set X) :
    thicken r (s ∪ t) = thicken r s ∪ thicken r t := by
  simp only [thicken_eq_thickening, Metric.thickening_union]

variable [IsUltrametricDist X]

theorem mem_thicken_of_close (hy : y ∈ thicken r s) (h : ‖x - y‖ < r) :
    x ∈ thicken r s := by
  obtain ⟨z, hz, hy⟩ := hy
  exact ⟨z, hz, um_trans_lt h hy⟩

theorem ball_subset_thicken (hy : y ∈ thicken r s) : Metric.ball y r ⊆ thicken r s :=
  fun _ hx => mem_thicken_of_close hy (by rw [← dist_eq_norm]; exact hx)

theorem thicken_idem : thicken r (thicken r s) = thicken r s := by
  ext x
  constructor
  · rintro ⟨y, hy, h⟩
    exact mem_thicken_of_close hy h
  · exact fun hx => subset_thicken (thicken_pos hx) hx

end

/-! ## A relaxed order in 𝓡 -/

variable [Scale] {x y z a b c d : 𝓡} {r s : ℝ}

/-- ≤ allowing a valuation fringe. Still transitive! -/
def Fringe (r : ℝ) (x y : 𝓡) := x ≤ y ∨ ‖x - y‖ < r

namespace Fringe

theorem rev : Fringe r x y ↔ x ≤ y ∨ ‖y - x‖ < r := by rw [Fringe, norm_sub_rev]

theorem le (h : x ≤ y) : Fringe r x y := .inl h

theorem ball (h : ‖x - y‖ < r) : Fringe r x y := .inr h

theorem ball' (h : ‖y - x‖ < r) : Fringe r x y := rev.mpr (.inr h)

theorem refl (r x) : Fringe r x x := le le_rfl

theorem weaken (h : Fringe r x y) (hrs : r ≤ s) : Fringe s x y :=
  h.imp id (·.trans_le hrs)

theorem iff_lt (hr : 0 < r) : Fringe r x y ↔ x < y ∨ ‖x - y‖ < r := by
  refine ⟨?_, Or.imp (·.le) id⟩
  rintro (h | h)
  · rcases h.lt_or_eq with h | rfl
    · exact .inl h
    · right; rwa [sub_self, norm_zero]
  · exact .inr h

theorem neg (h : Fringe r a b) : Fringe r (-b) (-a) := by
  rwa [Fringe, neg_le_neg_iff, neg_sub_neg]

theorem trans_le (h : Fringe r x y) (hy : y ≤ z) : Fringe r x z := by
  rcases h with h | h
  · exact le (h.trans hy)
  rcases le_total x z with hz | hz
  · exact le hz
  exact ball ((norm_mono (sub_nonneg.mpr hz) (sub_le_sub_left hy x)).trans_lt h)

theorem of_le (hx : x ≤ y) (h : Fringe r y z) : Fringe r x z := by
  simpa using (h.neg.trans_le (neg_le_neg hx)).neg

theorem trans (h : Fringe r x y) (h' : Fringe r y z) : Fringe r x z := by
  rcases h with h | h
  · exact h'.of_le h
  rcases h' with h' | h'
  · exact (ball h).trans_le h'
  exact ball (um_trans_lt h h')

theorem norm_lt (h : Fringe r x y) (hr : 0 < r) (hy : y ≤ x) : ‖x - y‖ < r :=
  ((iff_lt hr).mp h).resolve_left hy.not_gt

theorem close (h : Fringe r x y) (k : Fringe r y x) (hr : 0 < r) : ‖x - y‖ < r :=
  (le_total y x).elim (h.norm_lt hr) (fun le => um_symm_lt (k.norm_lt hr le))

theorem lower (h : Fringe r x y) (hx : z < x) (hz : r ≤ ‖x - z‖) : z < y := by
  by_contra! hy
  exact ((h.trans_le hy).resolve_left hx.not_ge).not_ge hz

theorem upper (h : Fringe r x y) (hy : y < z) (hz : r ≤ ‖z - y‖) : x < z := by
  by_contra! hx
  exact ((h.of_le hx).resolve_left hy.not_ge).not_ge hz

end Fringe

/-! ## Thickened intervals -/

theorem fringe_Ici (h : x ∈ thicken r (Ici a)) : Fringe r a x := by
  obtain ⟨y, hy, k⟩ := h
  exact (Fringe.ball' k).of_le hy

theorem fringe_Iic (h : x ∈ thicken r (Iic a)) : Fringe r x a := by
  obtain ⟨y, hy, k⟩ := h
  exact (Fringe.ball k).trans_le hy

theorem thicken_close_Ici (h : x ∈ thicken r (Ici a)) (hx : x ≤ a) : ‖x - a‖ < r :=
  um_symm_lt ((fringe_Ici h).norm_lt (thicken_pos h) hx)

theorem thicken_close_Iic (h : x ∈ thicken r (Iic a)) (hx : a ≤ x) : ‖x - a‖ < r :=
  (fringe_Iic h).norm_lt (thicken_pos h) hx

theorem thicken_gap_ray (h : x ∈ thicken r (Iic a)) (k : x ∈ thicken r (Ici b)) (hab : a ≤ b) :
    ‖b - a‖ < r :=
  ((fringe_Ici k).trans (fringe_Iic h)).norm_lt (thicken_pos h) hab

theorem mem_thicken_Ici (hr : 0 < r) : x ∈ thicken r (Ici a) ↔ a ≤ x ∨ ‖x - a‖ < r :=
  ⟨fun h => Fringe.rev.mp (fringe_Ici h),
    fun h => h.elim (fun le => subset_thicken hr le) (fun d => ⟨a, le_rfl, d⟩)⟩

theorem mem_thicken_Iic (hr : 0 < r) : x ∈ thicken r (Iic a) ↔ x ≤ a ∨ ‖x - a‖ < r :=
  ⟨fringe_Iic, fun h => h.elim (fun le => subset_thicken hr le) (fun d => ⟨a, le_rfl, d⟩)⟩

theorem mem_thicken_Ici' (hr : 0 < r) : x ∈ thicken r (Ici a) ↔ Fringe r a x :=
  (mem_thicken_Ici hr).trans Fringe.rev.symm

theorem mem_thicken_Iic' (hr : 0 < r) : x ∈ thicken r (Iic a) ↔ Fringe r x a :=
  mem_thicken_Iic hr

theorem thicken_between {U : Set 𝓡} (hu : U.OrdConnected) (hr : 0 < r)
    (ha : a ∈ U) (hb : b ∈ U) (h : Fringe r a x) (k : Fringe r x b) :
    x ∈ thicken r U := by
  rcases h with h | h
  · rcases k with k | k
    · exact subset_thicken hr (hu.out ha hb ⟨h, k⟩)
    · exact ⟨b, hb, k⟩
  · exact ⟨a, ha, um_symm_lt h⟩

theorem ordConnected_thicken {s : Set 𝓡} (hs : s.OrdConnected) :
    (thicken r s).OrdConnected := by
  constructor
  intro x hx y hy z hz
  have hr := thicken_pos hx
  obtain ⟨a, ha, h⟩ := hx
  obtain ⟨b, hb, k⟩ := hy
  exact thicken_between hs hr ha hb ((Fringe.ball' h).trans_le hz.1) ((Fringe.ball k).of_le hz.2)

theorem thicken_Icc_eq_inter (hab : a ≤ b) :
    thicken r (Icc a b) = thicken r (Ici a) ∩ thicken r (Iic b) := by
  apply Subset.antisymm (subset_inter
    (thicken_set_mono Icc_subset_Ici_self) (thicken_set_mono Icc_subset_Iic_self))
  rintro x ⟨h, k⟩
  exact thicken_between ordConnected_Icc (thicken_pos h) (left_mem_Icc.mpr hab)
    (right_mem_Icc.mpr hab) (fringe_Ici h) (fringe_Iic k)

theorem mem_thicken_Icc (hr : 0 < r) (hab : a ≤ b) :
    x ∈ thicken r (Icc a b) ↔ Fringe r a x ∧ Fringe r x b := by
  rw [thicken_Icc_eq_inter hab, mem_inter_iff, mem_thicken_Ici' hr, mem_thicken_Iic' hr]

theorem thicken_close_left (h : x ∈ thicken r (Icc a b)) (hx : x ≤ a) : ‖x - a‖ < r :=
  thicken_close_Ici (thicken_set_mono Icc_subset_Ici_self h) hx

theorem thicken_close_right (h : x ∈ thicken r (Icc a b)) (hx : b ≤ x) : ‖x - b‖ < r :=
  thicken_close_Iic (thicken_set_mono Icc_subset_Iic_self h) hx

theorem thicken_Icc_seam (h : x ∈ thicken r (Icc a b)) (k : x ∈ thicken r (Icc b c)) :
    ‖x - b‖ < r :=
  (le_total b x).elim (thicken_close_right h) (thicken_close_left k)

/-- If padded intervals overlap, their gap is small. -/
theorem thicken_gap (h : x ∈ thicken r (Icc a b)) (k : x ∈ thicken r (Icc c d)) (hbc : b ≤ c) :
    ‖c - b‖ < r :=
  thicken_gap_ray (thicken_set_mono Icc_subset_Iic_self h)
    (thicken_set_mono Icc_subset_Ici_self k) hbc

theorem thicken_Icc_iff (hab : a ≤ b) (hr : 0 < r) :
    x ∈ thicken r (Icc a b) ↔
      (x ≤ a → ‖x - a‖ < r) ∧ (b ≤ x → ‖x - b‖ < r) := by
  rw [mem_thicken_Icc hr hab, Fringe.iff_lt hr, Fringe.iff_lt hr, norm_sub_rev a x,
    or_iff_not_imp_left, not_lt, or_iff_not_imp_left, not_lt]

theorem short_thicken (hrs : r ≤ s) (h : ‖b - a‖ ≤ s)
    (x) (hx : x ∈ thicken r (Icc a b)) (y) (hy : y ∈ thicken r (Icc a b)) : ‖y - x‖ ≤ s := by
  have near : ∀ t ∈ thicken r (Icc a b), ‖t - a‖ ≤ s := by
    rintro t ⟨z, hz, htz⟩
    exact um_trans (htz.le.trans hrs)
      ((norm_mono (sub_nonneg.mpr hz.1) (sub_le_sub_right hz.2 a)).trans h)
  exact um_trans (near y hy) (um_symm (near x hx))

theorem affine_thicken {β u : 𝓡} (hb : b = a + β * u) (h : 0 < β)
    (hrs : r ≤ ‖β‖ * s) (hx : x ∈ thicken r (Icc a b)) :
    β⁻¹ * (x - a) ∈ thicken s (Icc 0 u) := by
  obtain ⟨y, ⟨hl, hr⟩, hxy⟩ := hx
  refine ⟨β⁻¹ * (y - a), ⟨mul_nonneg (inv_pos.mpr h).le (sub_nonneg.mpr hl), ?_⟩, ?_⟩
  · rw [inv_mul_le_iff₀ h, sub_le_iff_le_add', ← hb]
    exact hr
  rw [← mul_sub, sub_sub_sub_cancel_right, norm_mul, norm_inv,
    inv_mul_lt_iff₀ (norm_pos_iff.mpr h.ne')]
  exact hxy.trans_le hrs

/-! ## Open representatives -/

namespace Fringe

theorem openRep_left (hr : 0 < r) (y) : OpenRep {x | Fringe r x y} := by
  have e : {x | Fringe r x y} = Iio y ∪ Metric.ball y r := by
    ext
    rw [mem_ofPred, iff_lt hr, mem_union, mem_Iio, Metric.mem_ball, dist_eq_norm]
  exact e ▸ (OpenRep.Iio y).union (OpenRep.ball y r)

theorem openRep_right (hr : 0 < r) (x) : OpenRep {y | Fringe r x y} := by
  have e : {y | Fringe r x y} = Ioi x ∪ Metric.ball x r := by
    ext
    rw [mem_ofPred, iff_lt hr, mem_union, mem_Ioi, Metric.mem_ball, dist_eq_norm, norm_sub_rev]
  exact e ▸ (OpenRep.Ioi x).union (OpenRep.ball x r)

end Fringe

theorem openRep_thicken_Ici (hr : 0 < r) (a : 𝓡) : OpenRep (thicken r (Ici a)) := by
  have e : thicken r (Ici a) = {x | Fringe r a x} := Set.ext fun _ => mem_thicken_Ici' hr
  exact e ▸ Fringe.openRep_right hr a

theorem openRep_thicken_Iic (hr : 0 < r) (a : 𝓡) : OpenRep (thicken r (Iic a)) := by
  have e : thicken r (Iic a) = {x | Fringe r x a} := Set.ext fun _ => mem_thicken_Iic' hr
  exact e ▸ Fringe.openRep_left hr a

theorem openRep_thicken_Icc (hr : 0 < r) (a b : 𝓡) : OpenRep (thicken r (Icc a b)) := by
  rcases em (a ≤ b) with h | h
  · rw [thicken_Icc_eq_inter h]
    exact (openRep_thicken_Ici hr a).inter (openRep_thicken_Iic hr b)
  rw [Icc_eq_empty h, thicken_eq_thickening, Metric.thickening_empty]
  exact OpenRep.empty

end AsymptoticField

end

end OAI.Analysis
