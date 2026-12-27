module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Scan.Disc
public import OAI.NumberTheory.BirchSwinnertonDyer.Variation

/-!
# Layer cake estimate
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Scan

open Sums MeasureTheory Filter
open scoped Topology ComplexConjugate
open Set Real

variable {ι : Type} {q : ι → ℕ} {c : ι → ℂ} {M : ℂ}
variable {a b : ℝ} {J : Set ℝ}

variable {w : ℝ → ℂ} {V D : ℝ}

lemma cake (g : GoodQ q) (mw : Measurable w) (bw : ContinuousOn w (Icc a b))
    (bd : ∀ I, Clip I a b → ‖disc q c M I w‖ ≤ D)
    (h : Clip J a b) (hV : 0 ≤ V) (f : ℝ → ℝ) (mf : AntitoneOn f J)
    (bf : ∀ t ∈ J, f t ∈ Icc 0 V) :
    IntegrableOn (fun t => w t * (f t : ℂ)) J ∧
      ‖disc q c M J (fun t => w t * (f t : ℂ))‖ ≤ D * V := by
  let S (u : ℝ) := {t ∈ J | u ≤ f t}
  have sub (u) : S u ⊆ J := fun _ ht => ht.1
  have clip (u) : Clip (S u) a b := by
    refine ⟨⟨?_⟩, (sub u).trans h.sub⟩
    intro x hx y hy t ht
    have ht' := h.ord.out hx.1 hy.1 ht
    exact ⟨ht', hy.2.trans (mf ht' hy.1 ht.2)⟩
  have meas : Measurable (J.indicator f) := by
    refine measurable_of_Ici fun u => ?_
    by_cases hu : u ≤ 0
    · convert MeasurableSet.univ (α := ℝ)
      exact eq_univ_of_forall fun t => hu.trans (indicator_nonneg (fun x hx => (bf x hx).1) t)
    · convert (clip u).ms
      ext t; by_cases ht : t ∈ J <;> simp [S, ht, hu]
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn bw
  constructor
  · have mf' : AEStronglyMeasurable f (volume.restrict J) :=
      meas.aestronglyMeasurable.congr ((ae_restrict_mem h.ms).mono fun _ ht => indicator_of_mem ht _)
    refine IntegrableOn.of_bound (lt_top_iff_ne_top.mpr h.finite)
      (by fun_prop) (C * V)
      ((ae_restrict_mem h.ms).mono fun t ht => ?_)
    rw [norm_mul, Complex.norm_real, norm_of_nonneg (bf t ht).1]
    gcongr
    · exact (bf t ht).1
    · exact (norm_nonneg _).trans (hC _ (h.sub ht))
    · exact hC _ (h.sub ht)
    · exact (bf t ht).2
  let G := fun u => (S u).indicator w
  have mG : Measurable (Function.uncurry G) := by
    convert (mw.comp measurable_snd).indicator ((measurable_snd h.ms).inter
      (measurableSet_le measurable_fst (meas.comp measurable_snd))) using 1
    ext1 ⟨u, t⟩
    by_cases ht : t ∈ J <;> simp [G, S, indicator, ht]
  have eq : EqOn (fun t => w t * (f t : ℂ)) (fun t => ∫ u in Icc 0 V, G u t) J := by
    intro t ht
    have e : (fun u => G u t) = (Iic (f t)).indicator (fun _ => w t) := by
      ext1; simp [G, S, indicator, ht]
    dsimp only
    rw [e, setIntegral_indicator measurableSet_Iic,
      show Icc 0 V ∩ Iic (f t) = Icc 0 (f t) from
      Subset.antisymm (fun _ h => ⟨h.1.1,h.2⟩)
        (fun _ h => ⟨⟨h.1,h.2.trans (bf t ht).2⟩,h.2⟩), setIntegral_const, volume_real_Icc, sub_zero,
      max_eq_left (bf t ht).1, Complex.real_smul, mul_comm]
  rw [disc_congr h.ms eq, h.swap g G mG (C := C)]
  · refine (norm_setIntegral_le_of_norm_le_const (C := D)
      isCompact_Icc.measure_lt_top ?_).trans ?_
    · intro u _
      dsimp only [G]
      rw [disc_indicator (clip u).ms, inter_eq_self_of_subset_right (sub u)]
      exact bd _ (clip u)
    · rw [volume_real_Icc, sub_zero, max_eq_left hV]
  · intro u _ t ht
    exact (norm_indicator_le_norm_self ..).trans (hC _ (h.sub ht))

private lemma cake_real (g : GoodQ q) (mw : Measurable w) (bw : ContinuousOn w (Icc a b))
    (bd : ∀ I, Clip I a b → ‖disc q c M I w‖ ≤ D)
    (f : ℝ → ℝ) (hf : VariationBound f (Icc a b) V) (hb : f b = 0) :
    IntegrableOn (fun t => w t * (f t : ℂ)) (Icc a b) ∧
      ‖disc q c M (Icc a b) (fun t => w t * (f t : ℂ))‖ ≤ 2 * (D * V) := by
  obtain ⟨v, _, bv, hv⟩ := hf.exists_control
  simp_rw [Real.dist_eq, abs_le] at hv
  let u t := (v b - v t + f t) / 2
  let z t := (v b - v t - f t) / 2
  have bu (t) (ht : t ∈ Icc a b) : u t ∈ Icc 0 V ∧ z t ∈ Icc 0 V := by
    obtain ⟨h,h'⟩ := hv t ht b ⟨ht.1.trans ht.2, le_rfl⟩ ht.2
    dsimp only [u,z]
    constructor <;> constructor <;> linarith [(bv b).2, (bv t).1]
  obtain ⟨iu,eu⟩ := cake g mw bw bd Clip.icc hf.nonneg u
    (fun x hx y hy h => by dsimp only [u]; linarith [(hv x hx y hy h).2]) (fun t ht => (bu t ht).1)
  obtain ⟨iz,ez⟩ := cake g mw bw bd Clip.icc hf.nonneg z
    (fun x hx y hy h => by dsimp only [z]; linarith [(hv x hx y hy h).1]) (fun t ht => (bu t ht).2)
  rw [show (fun t => w t * (f t : ℂ)) =
    (fun t => w t * (u t : ℂ) - w t * (z t : ℂ)) by ext1 t; dsimp [u,z]; push_cast; ring]
  refine ⟨iu.sub iz, ?_⟩
  rw [Clip.icc.disc_sub g iu iz, two_mul]
  exact (norm_sub_le ..).trans (add_le_add eu ez)

lemma cake_bv (g : GoodQ q) (mw : Measurable w) (bw : ContinuousOn w (Icc a b))
    (bd : ∀ I, Clip I a b → ‖disc q c M I w‖ ≤ D)
    (f : ℝ → ℂ) (hf : VariationBound f (Icc a b) V) (hb : f b = 0) :
    ‖disc q c M (Icc a b) (fun t => w t * f t)‖ ≤ 4 * D * V := by
  obtain ⟨ir,er⟩ := cake_real g mw bw bd _ hf.re (by simp [hb])
  obtain ⟨ii,ei⟩ := cake_real g mw bw bd _ hf.im (by simp [hb])
  rw [show (fun t => w t * f t) =
    (fun t => w t * (f t).re + (w t * (f t).im) * Complex.I) by
      ext1; rw [mul_assoc, ← mul_add, Complex.re_add_im]]
  rw [Clip.icc.disc_add g ir (ii.integrable.mul_const _), disc_mul]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one]
  exact (add_le_add er ei).trans (le_of_eq (by ring))

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Scan
