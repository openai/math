module

public import OAI.Analysis.AsymptoticField.Regular
public import Mathlib.Analysis.Convex.Basic
import OAI.Analysis.AsymptoticField.KSet
import OAI.Analysis.AsymptoticField.Point
import OAI.Analysis.VectorCalculus.RayIntegrals
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Mean value theorem

Nearly-internality (`NearlyInternalOn`, existence of representatives compatible
with passage to the shadow) gives enough compact-like behavior over
Colombeau intervals for a familiar mean value *equality* (`NearlyInternalOn.mvt_Ioo`).
This needs some extra hypothesis beyond classical smoothness: nonconstant
locally constant functions exist even on nontrivial intervals!
The input is attainment of extrema (see `KSet`); then the classical argument
applies, since order neighborhoods and sharp norm neighborhoods agree.

For vector-model targets we derive the corresponding *inequality* with the
derivative at a single point (`NearlyInternalOn.exists_norm_sub_le_uIoo`), using
norming functionals. Both are proved in a Cauchy form (two functions
differentiated at the same point), useful to measure progress against
another clock.

Practical consequences:

* scalar monotonicity;
* displacement and growth bounds (including short Grönwall);
* multivariate versions for segments, up through quadratic errors.
-/

open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section
namespace AsymptoticField

open Filter Set
open scoped Topology

variable [Scale]

theorem col_uniqueDiffOn_Icc {a b : 𝓡} (h : a < b) :
    UniqueDiffOn 𝓡 (Icc a b) := by
  intro x hx
  rw [uniqueDiffWithinAt_iff_accPt, accPt_iff_frequently_nhdsNE]
  rcases hx.2.eq_or_lt with rfl | hx'
  · exact (Eventually.frequently (Icc_mem_nhdsLT h)).filter_mono (nhdsLT_le_nhdsNE _)
  · apply Frequently.filter_mono _ (nhdsGT_le_nhdsNE _)
    exact Eventually.frequently
      (mem_of_superset (Icc_mem_nhdsGT hx') (Icc_subset_Icc hx.1 le_rfl))

theorem col_uniqueDiffOn_uIcc {a b : 𝓡} (h : a ≠ b) :
    UniqueDiffOn 𝓡 (uIcc a b) :=
  col_uniqueDiffOn_Icc (inf_lt_sup.mpr h)

/-! ### Nearly-internality restores Rolle's theorem

NI functions attain extrema on closed bounded intervals (a shadow compactness property).
At an interior extremum the derivative must vanish, by taking slopes in both
directions; here it matters that the topology agrees with the order topology.
-/

section
variable {a b : 𝓡} {f f' : 𝓡 → 𝓡}

/-- Left maximum test. -/
theorem col_deriv_nonneg {x d : 𝓡} (hd : HasDerivAt f d x)
    (h : ∀ᶠ y in 𝓝[<] x, f y ≤ f x) : 0 ≤ d := by
  apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd).1
  filter_upwards [eventually_mem_nhdsWithin, h] with y (hy : y < x) hm
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr hm) (sub_nonpos.mpr hy.le)

theorem col_deriv_at_max {x d : 𝓡} (hd : HasDerivAt f d x)
    (h : ∀ᶠ y in 𝓝 x, f y ≤ f x) : d = 0 := by
  apply le_antisymm _ (col_deriv_nonneg hd (h.filter_mono nhdsWithin_le_nhds))
  apply le_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2
  filter_upwards [eventually_mem_nhdsWithin, h.filter_mono nhdsWithin_le_nhds]
    with y (hy : x < y) hm
  rw [slope_def_field]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hm) (sub_nonneg.mpr hy.le)

private theorem rolle_up (hf : NearlyInternalOn f (uIcc a b)) (he : f a = f b)
    (hd : ∀ x ∈ uIoo a b, HasDerivAt f (f' x) x)
    {c : 𝓡} (hc : c ∈ uIoo a b) (h : f a ≤ f c) :
    ∃ x ∈ uIoo a b, f' x = 0 := by
  suffices ∃ x ∈ uIoo a b, IsMaxOn f (uIcc a b) x by
    obtain ⟨x, hx, hm⟩ := this
    exact ⟨x, hx, col_deriv_at_max (hd x hx)
      (mem_of_superset (Icc_mem_nhds hx.1 hx.2) hm)⟩
  obtain ⟨x, hx, hm⟩ := kSet_uIcc.exists_isMaxOn nonempty_uIcc hf
  rcases lt_or_ge (f a) (f x) with h' | h'
  · have ha : a ≠ x := fun e => h'.ne (congrArg f e)
    have hb : x ≠ b := fun e => h'.ne (he.trans (congrArg f e.symm))
    refine ⟨x, ?_, hm⟩
    rcases mem_uIcc.mp hx with hx | hx
    · exact mem_uIoo_of_lt (hx.1.lt_of_ne ha) (hx.2.lt_of_ne hb)
    · exact mem_uIoo_of_gt (hx.1.lt_of_ne hb.symm) (hx.2.lt_of_ne ha.symm)
  · exact ⟨c, hc, fun _ hy => (hm hy).trans (h'.trans h)⟩

private theorem rolle (hf : NearlyInternalOn f (uIcc a b)) (hab : a ≠ b) (he : f a = f b)
    (hd : ∀ x ∈ uIoo a b, HasDerivAt f (f' x) x) :
    ∃ x ∈ uIoo a b, f' x = 0 := by
  obtain ⟨c, hc⟩ := nonempty_uIoo.mpr hab
  rcases le_total (f a) (f c) with h | h
  · exact rolle_up hf he hd hc h
  · simpa only [neg_eq_zero] using rolle_up (f' := fun x => -f' x) hf.neg (congrArg Neg.neg he)
      (fun _ hx => (hd _ hx).neg) hc (neg_le_neg h)

end

/-! ### Cauchy and ordinary mean value theorems -/

theorem hasDerivAt_uIoo {s t : 𝓡} {Y : Type} [NormedAddCommGroup Y]
    [NormedSpace 𝓡 Y] {f f' : 𝓡 → Y} {I : Set 𝓡}
    (df : ∀ u ∈ I, HasDerivWithinAt f (f' u) I u)
    (h : uIcc s t ⊆ I) : ∀ u ∈ uIoo s t, HasDerivAt f (f' u) u :=
  fun u hu => (df u (h (uIoo_subset_uIcc_self hu))).hasDerivAt
    (Filter.mem_of_superset (Icc_mem_nhds hu.1 hu.2) h)

namespace NearlyInternalOn

section
variable {s t a b : 𝓡} {f f' g g' : 𝓡 → 𝓡}

/-- Cauchy mean value theorem: derivatives in the interior, no
differentiability required at the endpoints. -/
theorem cauchy_mvt_uIoo
    (hf : NearlyInternalOn f (uIcc s t)) (hg : NearlyInternalOn g (uIcc s t)) (ne : s ≠ t)
    (df : ∀ u ∈ uIoo s t, HasDerivAt f (f' u) u)
    (dg : ∀ u ∈ uIoo s t, HasDerivAt g (g' u) u) :
    ∃ u ∈ uIoo s t, (f t - f s) * g' u = (g t - g s) * f' u := by
  have h := ((NearlyInternalOn.const (f t - f s)).mul hg).sub
    ((NearlyInternalOn.const (g t - g s)).mul hf)
  obtain ⟨u, hu, e⟩ := rolle
    (f' := fun v => (f t - f s) * g' v - (g t - g s) * f' v) h ne (by
      rw [eq_comm, ← sub_eq_zero, sub_sub_sub_comm, ← mul_sub, ← mul_sub, mul_comm, sub_self])
    fun v hv => ((dg v hv).const_mul _).sub ((df v hv).const_mul _)
  exact ⟨u, hu, sub_eq_zero.mp e⟩

theorem cauchy_mvt_Ioo
    (hf : NearlyInternalOn f (Icc s t)) (hg : NearlyInternalOn g (Icc s t)) (lt : s < t)
    (df : ∀ u ∈ Ioo s t, HasDerivAt f (f' u) u)
    (dg : ∀ u ∈ Ioo s t, HasDerivAt g (g' u) u) :
    ∃ u ∈ Ioo s t, (f t - f s) * g' u = (g t - g s) * f' u := by
  rw [← uIcc_of_le lt.le, ← uIoo_of_le lt.le] at *
  exact hf.cauchy_mvt_uIoo hg lt.ne df dg

theorem cauchy_mvt
    (hf : NearlyInternalOn f (uIcc s t)) (hg : NearlyInternalOn g (uIcc s t))
    (df : ∀ u ∈ uIcc s t, HasDerivWithinAt f (f' u) (uIcc s t) u)
    (dg : ∀ u ∈ uIcc s t, HasDerivWithinAt g (g' u) (uIcc s t) u) :
    ∃ u ∈ uIcc s t, (f t - f s) * g' u = (g t - g s) * f' u := by
  rcases eq_or_ne s t with rfl | ne
  · exact ⟨_, left_mem_uIcc, by simp⟩
  obtain ⟨u, hu, e⟩ := hf.cauchy_mvt_uIoo hg ne (hasDerivAt_uIoo df .rfl) (hasDerivAt_uIoo dg .rfl)
  exact ⟨u, uIoo_subset_uIcc_self hu, e⟩

theorem mvt_Ioo (hf : NearlyInternalOn f (Icc a b)) (hab : a < b)
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) :
    ∃ x ∈ Ioo a b, f b - f a = f' x * (b - a) := by
  simpa only [mul_one, mul_comm (b - a)] using
    hf.cauchy_mvt_Ioo .id hab hd (fun _ _ => hasDerivAt_id _)

theorem exists_deriv_eq (hf : NearlyInternalOn f (Icc a b)) (hab : a < b)
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) :
    ∃ x ∈ Ioo a b, f' x = (f b - f a) / (b - a) := by
  obtain ⟨x, hx, he⟩ := hf.mvt_Ioo hab hd
  exact ⟨x, hx, ((div_eq_iff (sub_pos.mpr hab).ne').mpr he).symm⟩

theorem mvtWithin (hf : NearlyInternalOn f (uIcc a b))
    (hd : ∀ x ∈ uIcc a b, HasDerivWithinAt f (f' x) (uIcc a b) x) :
    ∃ x ∈ uIcc a b, f b - f a = f' x * (b - a) := by
  simpa only [mul_one, mul_comm (b - a)] using
    hf.cauchy_mvt .id hd (fun _ _ => hasDerivWithinAt_id ..)

theorem mvtWithin_Icc (hf : NearlyInternalOn f (Icc a b)) (hab : a ≤ b)
    (hd : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x) :
    ∃ x ∈ Icc a b, f b - f a = f' x * (b - a) := by
  rw [← uIcc_of_le hab] at *
  exact hf.mvtWithin hd

theorem mvt_Icc (hf : NearlyInternalOn f (Icc a b)) (hab : a ≤ b)
    (hd : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) :
    ∃ x ∈ Icc a b, f b - f a = f' x * (b - a) :=
  hf.mvtWithin_Icc hab fun x hx => (hd x hx).hasDerivWithinAt

theorem mvt (hf : NearlyInternalOn f (uIcc a b))
    (hd : ∀ x ∈ uIcc a b, HasDerivAt f (f' x) x) :
    ∃ x ∈ uIcc a b, f b - f a = f' x * (b - a) :=
  hf.mvtWithin fun x hx => (hd x hx).hasDerivWithinAt

end

/-! ### Monotonicity -/

variable {s : Set 𝓡} {a b : 𝓡} {f : 𝓡 → 𝓡}

private theorem slope_ok (hf : NearlyInternalOn f (Icc a b)) (hab : a < b) (P : 𝓡 → Prop)
    (h : ∀ x ∈ Ioo a b, ∃ d, HasDerivAt f d x ∧ P d) :
    P ((f b - f a) / (b - a)) := by
  choose! d hd hp using h
  obtain ⟨x, hx, he⟩ := hf.exists_deriv_eq hab hd
  rw [← he]
  exact hp x hx

theorem lt_of_deriv_pos (hf : NearlyInternalOn f (Icc a b)) (hab : a < b)
    (hd : ∀ x ∈ Ioo a b, ∃ d, HasDerivAt f d x ∧ 0 < d) : f a < f b :=
  sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hab)).mp (slope_ok hf hab (0 < ·) hd))

theorem le_of_deriv_nonneg (hab : a ≤ b) (hf : NearlyInternalOn f (Icc a b))
    (h : ∀ x ∈ Ioo a b, ∃ d, HasDerivAt f d x ∧ 0 ≤ d) : f a ≤ f b := by
  rcases hab.eq_or_lt with rfl | hab
  · exact le_rfl
  simpa only [le_div_iff₀ (sub_pos.mpr hab), zero_mul, sub_nonneg] using slope_ok hf hab (0 ≤ ·) h

theorem le_of_deriv_nonpos (hab : a ≤ b) (hf : NearlyInternalOn f (Icc a b))
    (h : ∀ x ∈ Ioo a b, ∃ d, HasDerivAt f d x ∧ d ≤ 0) : f b ≤ f a := by
  rcases hab.eq_or_lt with rfl | hab
  · exact le_rfl
  simpa only [div_le_iff₀ (sub_pos.mpr hab), zero_mul, sub_nonpos] using slope_ok hf hab (· ≤ 0) h

private theorem inside (h : Icc a b ⊆ s) : Ioo a b ⊆ interior s := by
  rw [← interior_Icc]
  exact interior_mono h

theorem monotoneOn_of_deriv_nonneg (hs : s.OrdConnected) (hf : NearlyInternalOn f s)
    (h : ∀ x ∈ interior s, ∃ d, HasDerivAt f d x ∧ 0 ≤ d) :
    MonotoneOn f s := fun _ ha _ hb hab =>
  have sub := hs.out ha hb
  (hf.mono sub).le_of_deriv_nonneg hab fun x hx => h x (inside sub hx)

theorem antitoneOn_of_deriv_nonpos (hs : s.OrdConnected) (hf : NearlyInternalOn f s)
    (h : ∀ x ∈ interior s, ∃ d, HasDerivAt f d x ∧ d ≤ 0) :
    AntitoneOn f s := fun _ ha _ hb hab =>
  have sub := hs.out ha hb
  (hf.mono sub).le_of_deriv_nonpos hab fun x hx => h x (inside sub hx)

end NearlyInternalOn

/-! ### Vector mean value inequalities -/

variable {Y : Type} {Y₀ : ℕ → Type}
variable [Model Y Y₀]
variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]

namespace NearlyInternalOn

variable {s t a b : 𝓡} {f f' : 𝓡 → Y} {g g' : 𝓡 → 𝓡}

/-- Cauchy mean value inequality: project onto a norming functional for the displacement. -/
theorem cauchy_norm_uIoo
    (hf : NearlyInternalOn f (uIcc s t)) (hg : NearlyInternalOn g (uIcc s t)) (ne : s ≠ t)
    (df : ∀ u ∈ uIoo s t, HasDerivAt f (f' u) u)
    (dg : ∀ u ∈ uIoo s t, HasDerivAt g (g' u) u) :
    ∃ u ∈ uIoo s t, ‖f t - f s‖ * ‖g' u‖ ≤ ‖g t - g s‖ * ‖f' u‖ := by
  obtain ⟨L, hL, hL', eq⟩ := ModelVectorSpace.dc_norming (f t - f s)
  obtain ⟨u, hu, e⟩ := (hL.after hf).cauchy_mvt_uIoo hg ne
    (fun x hx => L.hasFDerivAt.comp_hasDerivAt _ (df x hx)) dg
  refine ⟨u, hu, ?_⟩
  rw [← eq, map_sub, ← norm_mul, e, norm_mul]
  exact mul_le_mul_of_nonneg_left
    ((L.le_of_opNorm_le hL' _).trans_eq (one_mul _)) (norm_nonneg _)

/-- Mean value inequality with the derivative at a single point. -/
theorem exists_norm_sub_le_uIoo
    (hf : NearlyInternalOn f (uIcc s t)) (ne : s ≠ t)
    (df : ∀ u ∈ uIoo s t, HasDerivAt f (f' u) u) :
    ∃ u ∈ uIoo s t, ‖f t - f s‖ ≤ ‖t - s‖ * ‖f' u‖ := by
  simpa only [norm_one, mul_one] using
    hf.cauchy_norm_uIoo .id ne df fun _ _ => hasDerivAt_id _

/-- An estimate of speed in the clock `g` yields a bound on displacement. -/
theorem compare_rate {I : Set 𝓡} (hf : NearlyInternalOn f I)
    (hi : I.OrdConnected) (hg : NearlyInternalOn g I)
    (df : ∀ t ∈ I, HasDerivWithinAt f (f' t) I t)
    (dg : ∀ t ∈ I, HasDerivWithinAt g (g' t) I t)
    {B : ℝ} (h : ∀ t ∈ I, 0 < ‖g' t‖ ∧ ‖f' t‖ ≤ B * ‖g' t‖)
    {s t} (hs : s ∈ I) (ht : t ∈ I) :
    ‖f t - f s‖ ≤ B * ‖g t - g s‖ := by
  rcases eq_or_ne s t with rfl | ne
  · simp
  have sub := hi.uIcc_subset hs ht
  obtain ⟨u, hu, e⟩ := (hf.mono sub).cauchy_norm_uIoo (hg.mono sub) ne
    (hasDerivAt_uIoo df sub) (hasDerivAt_uIoo dg sub)
  obtain ⟨pos, small⟩ := h u (sub (uIoo_subset_uIcc_self hu))
  apply le_of_mul_le_mul_right _ pos
  rw [mul_comm B, mul_assoc]
  exact e.trans (mul_le_mul_of_nonneg_left small (norm_nonneg _))

theorem norm_sub_le {A : ℝ}
    (hf : NearlyInternalOn f (uIcc a b)) (hd : ∀ x ∈ uIoo a b, HasDerivAt f (f' x) x)
    (h : ∀ x ∈ uIoo a b, ‖f' x‖ ≤ A) :
    ‖f b - f a‖ ≤ ‖b - a‖ * A := by
  rcases eq_or_ne a b with rfl | ne
  · simp
  obtain ⟨x, hx, e⟩ := hf.exists_norm_sub_le_uIoo ne hd
  exact e.trans (mul_le_mul_of_nonneg_left (h x hx) (norm_nonneg _))

theorem norm_sub_le' {A : ℝ}
    (hf : NearlyInternalOn f (uIcc a b))
    (hd : ∀ x ∈ uIcc a b, HasDerivWithinAt f (f' x) (uIcc a b) x)
    (h : ∀ x ∈ uIcc a b, ‖f' x‖ ≤ A) :
    ‖f b - f a‖ ≤ ‖b - a‖ * A :=
  hf.norm_sub_le (hasDerivAt_uIoo hd .rfl) (fun x hx => h x (uIoo_subset_uIcc_self hx))

theorem eq_of_deriv_zero {y : 𝓡 → Y} (hy : NearlyInternalOn y (uIcc a b))
    (hd : ∀ t ∈ uIcc a b, HasDerivWithinAt y 0 (uIcc a b) t) :
    y b = y a := by
  simpa [sub_eq_zero] using hy.norm_sub_le' hd (fun _ _ => (norm_zero (E := Y)).le)

theorem eq_of_deriv_zero_of_mem {t : 𝓡} {y : 𝓡 → Y} (hy : NearlyInternalOn y (uIcc a b))
    (hd : ∀ t ∈ uIcc a b, HasDerivWithinAt y 0 (uIcc a b) t) (ht : t ∈ uIcc a b) :
    y t = y a :=
  have sub := uIcc_subset_uIcc_left ht
  (hy.mono sub).eq_of_deriv_zero (fun s hs => (hd s (sub hs)).mono sub)

theorem interval_bounded (hf : NearlyInternalOn f (uIcc a b)) :
    ∃ A : ℝ, ∀ x ∈ uIcc a b, ‖f x‖ ≤ A := by
  obtain ⟨x, -, h⟩ := kSet_uIcc.exists_max_norm nonempty_uIcc hf
  exact ⟨_, h⟩

/-! ### Growth and Grönwall -/

/-- Grönwall (sharp norm) in the clock `g`, budget `D` for its excursion. -/
theorem small_gronwall_rate {R D : ℝ}
    (hf : NearlyInternalOn f (uIcc a b)) (hg : NearlyInternalOn g (uIcc a b))
    (df : ∀ s ∈ uIcc a b, HasDerivWithinAt f (f' s) (uIcc a b) s)
    (dg : ∀ s ∈ uIcc a b, HasDerivWithinAt g (g' s) (uIcc a b) s)
    (herr : ∀ s ∈ uIcc a b, 0 < ‖g' s‖ ∧ ‖f' s‖ ≤ R * ‖g' s‖ * ‖f s‖)
    (hD : ∀ s ∈ uIcc a b, ‖g s - g a‖ ≤ D)
    (hR : 0 ≤ R) (small : R * D < 1) :
    ‖f b‖ ≤ ‖f a‖ ∧ ‖f b - f a‖ ≤ R * D * ‖f a‖ := by
  let : IsUltrametricDist Y := ModelVectorSpace.ultraDist (Y₀ := Y₀)
  obtain ⟨t, ht, hmax⟩ := kSet_uIcc.exists_max_norm nonempty_uIcc hf
  have step s (hs : s ∈ uIcc a b) : ‖f s - f a‖ ≤ R * D * ‖f t‖ := by
    rw [mul_right_comm]
    refine (hf.compare_rate ordConnected_uIcc hg df dg (B := R * ‖f t‖) ?_
      left_mem_uIcc hs).trans (mul_le_mul_of_nonneg_left (hD s hs) (mul_nonneg hR (norm_nonneg _)))
    intro r hr
    obtain ⟨pos, slow⟩ := herr r hr
    rw [mul_right_comm]
    exact ⟨pos, slow.trans (mul_le_mul_of_nonneg_left (hmax r hr) (mul_nonneg hR pos.le))⟩
  rw [um_eq_rel small (um_symm (step t ht))]
  exact ⟨hmax _ right_mem_uIcc, step _ right_mem_uIcc⟩

/-- Short Grönwall in the ordinary clock. -/
theorem small_gronwall {R : ℝ} (hf : NearlyInternalOn f (uIcc a b))
    (hd : ∀ s ∈ uIcc a b, HasDerivWithinAt f (f' s) (uIcc a b) s)
    (herr : ∀ s ∈ uIcc a b, ‖f' s‖ ≤ R * ‖f s‖) (hR : 0 ≤ R)
    (small : R * ‖b - a‖ < 1) :
    ‖f b‖ ≤ ‖f a‖ ∧ ‖f b - f a‖ ≤ R * ‖b - a‖ * ‖f a‖ := by
  refine hf.small_gronwall_rate .id hd (fun _ _ => hasDerivWithinAt_id ..)
    ?_ (fun _ hs => col_step hs) hR small
  simpa only [norm_one, mul_one, zero_lt_one, true_and] using herr

/-- Short-interval maximum principle. The derivative can be treated as an absolute or
relative error depending on scale; no uniform smallness factor is needed in the latter
case, as the mean value estimate uses the derivative at a single point. -/
theorem small_max {ε : ℝ}
    (hf : NearlyInternalOn f (uIcc a b))
    (df : ∀ s ∈ uIcc a b, HasDerivWithinAt f (f' s) (uIcc a b) s)
    (herr : ∀ s ∈ uIcc a b, ‖b - a‖ * ‖f' s‖ ≤ ε ∨ ‖b - a‖ * ‖f' s‖ < ‖f s‖)
    (start : ‖f a‖ ≤ ε) : ∀ s ∈ uIcc a b, ‖f s‖ ≤ ε := by
  let : IsUltrametricDist Y := ModelVectorSpace.ultraDist (Y₀ := Y₀)
  obtain ⟨t, ht, hmax⟩ := kSet_uIcc.exists_max_norm nonempty_uIcc hf
  suffices ‖f t‖ ≤ ε from fun s hs => (hmax s hs).trans this
  rcases eq_or_ne a t with rfl | ne
  · exact start
  have sub := uIcc_subset_uIcc_left ht
  obtain ⟨u, hu, e⟩ := (hf.mono sub).exists_norm_sub_le_uIoo ne (hasDerivAt_uIoo df sub)
  have um := sub (uIoo_subset_uIcc_self hu)
  have g : ‖f a - f t‖ ≤ ‖b - a‖ * ‖f' u‖ := (um_symm e).trans
    (mul_le_mul_of_nonneg_right (col_step ht) (norm_nonneg _))
  rcases herr u um with lo | lt
  · exact um_pass (um_symm (g.trans lo)) start
  · rwa [← um_eq_of_near (g.trans_lt (lt.trans_le (hmax u um)))]

end NearlyInternalOn

/-! ### Segment estimates

Parameterize as `x + r • v`, where `r` runs through the (unordered)
interval from zero to `t`; also specialize to `t = 1`.
-/

variable {X : Type} {X₀ : ℕ → Type}
variable [Model X X₀]
variable [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀]
variable {S : Set X} {x y v : X} {f : X → Y} {A : ℝ}

section
variable {t : 𝓡} {w : Y}

theorem dc_norm_step {r : 𝓡} (h : r ∈ uIcc 0 t) : ‖r‖ ≤ ‖t‖ := by
  simpa using col_step h

theorem dc_affine (x v : X) (t : 𝓡) : HasDerivAt (fun r => x + r • v) v t :=
  hasDerivAt_add_smul t x v

theorem NearlyInternalOn.dc_segment (hf : NearlyInternalOn f S) {D : X → X →L[𝓡] Y}
    (hd : ∀ y ∈ S, HasFDerivWithinAt f (D y) S y)
    (hseg : ∀ r ∈ uIcc 0 t, x + r • v ∈ S)
    (h : ∀ r ∈ uIcc 0 t, ‖D (x + r • v) v - w‖ ≤ A) :
    ‖f (x + t • v) - f x - t • w‖ ≤ ‖t‖ * A := by
  let g (r : 𝓡) := f (x + r • v) - r • w
  have hg : NearlyInternalOn g (uIcc 0 t) :=
    (hf.comp ((const x).add (id.smul (const v))) hseg).sub (id.smul (const w))
  have hd' (r) (hr : r ∈ uIcc 0 t) :
      HasDerivWithinAt g (D (x + r • v) v - w) (uIcc 0 t) r :=
    ((hd _ (hseg _ hr)).comp_hasDerivWithinAt (f := fun q => x + q • v) r
      (dc_affine x v r).hasDerivWithinAt hseg).sub (hasDerivAt_smul r w).hasDerivWithinAt
  rw [sub_right_comm]
  simpa only [g, zero_smul, add_zero, sub_zero] using hg.norm_sub_le' hd' h

theorem NearlyInternalOn.dc_dirDerivWithin (hf : NearlyInternalOn f S) (hd : DifferentiableOn 𝓡 f S)
    (hseg : ∀ r ∈ uIcc 0 t, x + r • v ∈ S)
    (h : ∀ r ∈ uIcc 0 t, ‖dirDerivWithin S v f (x + r • v)‖ ≤ A) :
    ‖f (x + t • v) - f x‖ ≤ ‖t‖ * A := by
  simpa only [smul_zero, sub_zero] using hf.dc_segment (w := 0) (A := A)
    (fun y hy => (hd y hy).hasFDerivWithinAt)
    hseg (fun r hr => by rw [sub_zero]; exact h r hr)

/-- Quadratic error from the second directional derivative.
First MVT: for the function minus its linearization.
Second MVT: controls the variation in derivative in that bound. -/
theorem RegularOn.dc_linearize (hf : RegularOn f S) (hS : UniqueDiffOn 𝓡 S)
    (hseg : ∀ r ∈ uIcc 0 t, x + r • v ∈ S)
    (h : ∀ r ∈ uIcc 0 t, ‖AsymptoticField.dirDerivWithin S v
      (AsymptoticField.dirDerivWithin S v f) (x + r • v)‖ ≤ A) :
    ‖f (x + t • v) - f x - t • AsymptoticField.dirDerivWithin S v f x‖ ≤ ‖t‖ ^ 2 * A := by
  rw [sq, mul_assoc]
  apply hf.ni.dc_segment (fun y hy => (hf.diff y hy).hasFDerivWithinAt) hseg
  intro r hr
  have hs := uIcc_subset_uIcc_left hr
  have hd := hf.cd hS v
  exact (hd.ni.dc_dirDerivWithin hd.diff (fun s h => hseg s (hs h)) (fun s h' => h s (hs h'))).trans
    (mul_le_mul_of_nonneg_right (dc_norm_step hr) ((norm_nonneg _).trans (h r hr)))

end

theorem NearlyInternalOn.segment_le (hf : NearlyInternalOn f S) (hd : DifferentiableOn 𝓡 f S)
    (hseg : ∀ t ∈ Icc (0 : 𝓡) 1, x + t • v ∈ S)
    (h : ∀ t ∈ Icc (0 : 𝓡) 1, ‖dirDerivWithin S v f (x + t • v)‖ ≤ A) :
    ‖f (x + v) - f x‖ ≤ A := by
  rw [← uIcc_of_le zero_le_one] at hseg h
  simpa only [one_smul, norm_one, one_mul] using hf.dc_dirDerivWithin hd hseg h

theorem RegularOn.linearize_le (hf : RegularOn f S) (hS : UniqueDiffOn 𝓡 S)
    (hseg : ∀ t ∈ Icc (0 : 𝓡) 1, x + t • v ∈ S)
    (h : ∀ t ∈ Icc (0 : 𝓡) 1, ‖AsymptoticField.dirDerivWithin S v
      (AsymptoticField.dirDerivWithin S v f) (x + t • v)‖ ≤ A) :
    ‖f (x + v) - f x - AsymptoticField.dirDerivWithin S v f x‖ ≤ A := by
  rw [← uIcc_of_le zero_le_one] at hseg h
  simpa only [one_smul, norm_one, one_pow, one_mul] using hf.dc_linearize hS hseg h

/-! ### Segments with ambient derivatives -/

theorem RegularOn.step (hf : RegularOn f S) (op : IsOpen S)
    (seg : ∀ t ∈ Icc (0 : 𝓡) 1, x + t • v ∈ S)
    (h : ∀ t ∈ Icc (0 : 𝓡) 1, ‖AsymptoticField.dirDerivWithin univ v f (x + t • v)‖ ≤ A) :
    ‖f (x + v) - f x‖ ≤ A := by
  refine hf.ni.segment_le hf.diff seg fun t ht => ?_
  rw [AsymptoticField.dirDerivWithin, fderivWithin_of_mem_nhds
    (op.mem_nhds (seg t ht)), ← fderivWithin_univ]
  exact h t ht

theorem RegularOn.step_to (hf : RegularOn f S) (op : IsOpen S)
    (seg : ∀ t ∈ Icc (0 : 𝓡) 1, x + t • (y - x) ∈ S)
    (h : ∀ t ∈ Icc (0 : 𝓡) 1, ‖AsymptoticField.dirDerivWithin univ (y - x) f (x + t • (y - x))‖ ≤ A) :
    ‖f y - f x‖ ≤ A := by
  simpa only [add_sub_cancel] using hf.step op seg h

theorem RegularOn.step_univ (hf : RegularOn f univ)
    (h : ∀ t ∈ Icc (0 : 𝓡) 1, ‖AsymptoticField.dirDerivWithin univ v f (x + t • v)‖ ≤ A) :
    ‖f (x + v) - f x‖ ≤ A :=
  hf.step isOpen_univ (fun _ _ => trivial) h

theorem RegularOn.step_to_univ (hf : RegularOn f univ)
    (h : ∀ t ∈ Icc (0 : 𝓡) 1, ‖AsymptoticField.dirDerivWithin univ (y - x) f (x + t • (y - x))‖ ≤ A) :
    ‖f y - f x‖ ≤ A :=
  hf.step_to isOpen_univ (fun _ _ => trivial) h

/-! ### Local segments -/

/-- Short segments from a point of S to nearby points of S stay in S. -/
def StarLocal (S : Set X) : Prop :=
  ∀ x ∈ S, ∀ᶠ y in 𝓝[S] x, ∀ t ∈ Icc (0 : 𝓡) 1, x + t • (y - x) ∈ S

theorem StarLocal.of_convex (h : Convex 𝓡 S) : StarLocal S :=
  fun _ hx => eventually_mem_nhdsWithin.mono fun _ hy _ => h.add_smul_sub_mem hx hy

theorem StarLocal.of_isOpen (h : IsOpen S) : StarLocal S := by
  intro x hx
  obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.mp h x hx
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hr)] with y hy t ht
  apply hs
  rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
  rw [add_sub_cancel_left, norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (col_unit_le ht)).trans_lt hy

theorem StarLocal.prod {T : Set Y} (h : StarLocal S) (g : StarLocal T) : StarLocal (S ×ˢ T) := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  rw [nhdsWithin_prod_eq]
  exact ((h x hx).prod_mk (g y hy)).mono fun _ w t ht => ⟨w.1 t ht, w.2 t ht⟩

end AsymptoticField

end

end OAI.Analysis
