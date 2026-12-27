module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Trap

/-!
## Order/volume maps contract distances; exactness
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
open Set _root_.Filter Filter Topology MeasureTheory OrderDual

variable {X : Type*} [Lattice X] [Shifted X] [MetricSpace X] [Loose X]
variable {x y z w : X} {r s t : ℝ}


variable {Y : Type*} [Lattice Y] [Shifted Y] [MetricSpace Y] [Loose Y]
variable {a b : Y}

lemma area_le_area
    (h : ∀ t, 0 < t → gap a (shift t b) ≤ gap x (shift t y)) :
    area a b ≤ area x y :=
  mul_le_mul_of_nonneg_left
    (setIntegral_mono_on (integrableOn_gap ..) (integrableOn_gap ..) measurableSet_Ioi h)
    (by norm_num)

lemma dist_le_of_gap (hn : Near a b)
    (h : ∀ t, 0 < t → gap a (shift t b) ≤ gap x (shift t y))
    (k : ∀ t, 0 < t → gap b (shift t a) ≤ gap y (shift t x)) :
    dist a b ≤ dist x y := by
  apply le_of_sq_le_sq _ dist_nonneg
  rw [← hn.area_sum]
  exact (add_le_add (area_le_area h) (area_le_area k)).trans (area_sum_le ..)

omit [MetricSpace X] [MetricSpace Y] [Loose X] [Loose Y] in
lemma gap_map_le (f : X → Y) (mf : Monotone f)
    (vf : ∀ x y, vol (f x) - vol (f y) = vol x - vol y) (x y : X) :
    gap (f x) (f y) ≤ gap x y := by
  rw [gap, gap, ← vf]
  exact sub_le_sub_right (vol_mono (sup_le (mf le_sup_left) (mf le_sup_right))) _

lemma dist_map_le (f : X → Y) (mf : Monotone f)
    (sf : ∀ t x, f (shift t x) = shift t (f x))
    (vf : ∀ x y, vol (f x) - vol (f y) = vol x - vol y)
    (hn : Near (f x) (f y)) :
    dist (f x) (f y) ≤ dist x y := by
  apply dist_le_of_gap hn <;> intro t _ <;> rw [← sf] <;> exact gap_map_le f mf vf ..

/-- Exactness for one pair forces lattice operations preserved. -/
theorem map_sort_of_dist (f : X → Y) (mf : Monotone f)
    (df : ∀ x y, dist (f x) (f y) ≤ dist x y)
    (hn : Near (f x) (f y))
    (he : dist (f x) (f y) = dist x y) :
    f (x ⊓ y) = f x ⊓ f y ∧ f (x ⊔ y) = f x ⊔ f y := by
  have hu : _ + _ ≤ dist x (x ⊔ y)^2 :=
    (dist_sq_add_of_le le_sup_left
      (sup_le (mf le_sup_left) (mf le_sup_right))).trans
      (pow_le_pow_left₀ dist_nonneg (df ..) _)
  have hl : _ + _ ≤ dist (x ⊓ y) x ^ 2 :=
    (dist_sq_add_of_le (le_inf (mf inf_le_left) (mf inf_le_right)) inf_le_left).trans
      (pow_le_pow_left₀ dist_nonneg (df ..) _)
  rw [dist_comm _ (f x), dist_comm _ x] at hl
  have e : dist (f (x ⊓ y)) (f x ⊓ f y)^2 + dist (f x ⊔ f y) (f (x ⊔ y))^2 ≤ 0 := by
    linarith only [hl,hu,hn.pyth.trans (congrArg (·^2) he), dist_sq_sort_self_le x y]
  obtain ⟨l,r⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp
    (le_antisymm e (by positivity))
  simp at l r
  exact ⟨l,r.symm⟩

/-! ### Maps exact at a basepoint -/

variable (f : X → Y) (mf : Monotone f)
    (sf : ∀ t x, f (shift t x) = shift t (f x)) (o : X)
    (df : ∀ x, dist (f o) (f x) = dist o x)
include sf df

lemma mass_of_radial : mass Y = mass X := by
  have h := dist_sq_shift 1 (f o) (f o)
  rw [← sf, dist_comm, df, dist_comm, dist_sq_shift] at h
  simpa using h.symm

lemma vol_of_radial (x y : X) :
    vol (f x) - vol (f y) = vol x - vol y := by
  have h (z : X) := dist_sq_shift_right 1 (f o) (f z)
  simp only [mass_of_radial f sf o df, ← sf, df, dist_sq_shift_right] at h
  linarith only [h x, h y]

include mf

private lemma near_of_radial_aux (h : Near o x) (l : o ≤ x) : Near (f o) (f x) := by
  have t : Tendsto (fun t => f (crop o t x)) atTop (𝓝 (f x)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have u := ((tendsto_const_nhds (x := dist o x ^ 2)).sub
      (((tendsto_const_nhds (x := o)).dist h.tendsto_crop).pow 2)).sqrt
    rw [sub_self,Real.sqrt_zero] at u
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ u
    filter_upwards [eventually_ge_atTop 0] with t ht
    have l₁ : o ≤ crop o t x := by
      simpa [crop_self o ht] using crop_mono t (le_refl o) l
    have l₂ : crop o t x ≤ x :=
      inf_le_left.trans (sup_le le_rfl ((shift_le_self (neg_nonpos.mpr ht) _).trans l))
    apply Real.le_sqrt_of_sq_le
    rw [le_sub_iff_add_le', ← df, ← df]
    exact dist_sq_add_of_le (mf l₁) (mf l₂)
  exact Near.of_tendsto tendsto_const_nhds t
    (Eventually.of_forall fun _ => ((bound_crop ..).map f mf sf).near)

/-- Exactness at a basepoint preserves nearness there. -/
theorem near_of_radial (h : Near o x) : Near (f o) (f x) := by
  have l : Near (f o) (f (o ⊓ x)) := by
    apply near_toDual_iff.mp
    refine near_of_radial_aux (X := Xᵒᵈ) (Y := Yᵒᵈ) (x := toDual (o ⊓ x))
      (fun z : Xᵒᵈ => toDual (f (ofDual z))) ?_ ?_ (toDual o) ?_ ?_ ?_
    · exact fun _ _ h => mf h
    · exact fun t z => sf (-t) (ofDual z)
    · exact fun _ => df _
    · exact near_toDual_iff.mpr ((Near.refl o).inf h)
    · exact (inf_le_left (a := o))
  have u := near_of_radial_aux f mf sf o df ((Near.refl o).sup h) le_sup_left
  exact l.of_between u (mf inf_le_right) (mf le_sup_right)

/-- Radially isometric morphisms are contracting. -/
theorem dist_le_of_radial [Tight X] (x y : X) : dist (f x) (f y) ≤ dist x y :=
  dist_map_le f mf sf (vol_of_radial f sf o df)
    ((near_of_radial f mf sf o df (near o x)).symm.trans
      (near_of_radial f mf sf o df (near o y)))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
