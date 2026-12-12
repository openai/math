import OAI.Geometry.ExoticSphere.PageFibration.OrbitPants

/-!
Radial twists and changes of radius give oriented charts on truncated orbit disks.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace PageFibration
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Manifold.Surface hiding logPolar
open Set Function Filter _root_.Topology
open Skein.FramedFamily
open scoped ContDiff
open Manifold.PlanarMulticurve Manifold.PlanarMulticurve.PageCharts Pages.PlanarCurves
  Manifold.PlanarIsotopy Skein.FramedCurve

variable {s t : ℝ} {z : ℂ}

/-- Local positive function of a real variable. -/
abbrev Rising (f : ℝ → ℝ) (x : ℝ) :=
  Manifold.Orientation.PreservesOrientationAt Manifold.Orientation.realOrientation
    Manifold.Orientation.realOrientation f x

lemma rising_id (t) : Rising id t :=
  (Manifold.Orientation.PreservesOrientation.identity _).pointwise _

lemma rising_deriv {f : ℝ → ℝ} (h : Rising f t) : 0 < deriv f t :=
  (Manifold.Orientation.emitsReal_iff _).mp h.preserves

lemma rising_strict {u : Set ℝ} {f : ℝ → ℝ} (c : Convex ℝ u)
    (h : ∀ x ∈ u, Rising f x) : StrictMonoOn f u :=
  strictMonoOn_of_deriv_pos c
    (fun x hx => (LocalDiffeoAt.continuous (h x hx).regular).continuousWithinAt)
    (fun x hx => rising_deriv (h x (interior_subset hx)))

/-- Join rising functions exactly through the given levels. -/
lemma rising_join {f g : ℝ → ℝ} {a b : ℝ} (h : a < b)
    (f' : Rising f a) (g' : Rising g b) (k : f a < g b) :
    ∃ p : ℝ → ℝ, (∀ x ≤ a, p x = f x) ∧ (∀ x ≥ b, p x = g x) ∧
      ∀ x, (x < a → Rising f x) → (b < x → Rising g x) → Rising p x := by
  obtain ⟨l, fl⟩ :=
    Manifold.Collars.IncreasingDiffeo.extend_germ (LocalDiffeoAt.smoothAt f'.regular)
      (rising_deriv f')
  obtain ⟨r, gr⟩ :=
    Manifold.Collars.IncreasingDiffeo.extend_germ (LocalDiffeoAt.smoothAt g'.regular)
      (rising_deriv g')

  rw [fl.eq_of_nhds, gr.eq_of_nhds] at k
  obtain ⟨p, u, v⟩ := l.splice_germs r h k
  refine ⟨fun x => if x ≤ a then f x else if b ≤ x then g x else p x,
    fun _ hx => ite_eq_left hx,
    fun _ hx => (ite_eq_right (h.trans_le hx).not_ge).trans (ite_eq_left hx), ?_⟩
  intro x L R
  by_cases A : x < a
  · exact (L A).germ ((eventually_lt_nhds A).mono fun _ q => (ite_eq_left q.le).symm)
  by_cases B : b < x
  · exact (R B).germ ((eventually_gt_nhds B).mono fun _ q =>
      ((ite_eq_right (h.trans q).not_ge).trans (ite_eq_left q.le)).symm)
  have el : ∀ᶠ y in 𝓝 x, y ≤ a → p y = f y := by
    rcases (le_of_not_gt A).eq_or_lt with rfl|d
    · exact (u.trans fl.symm).mono fun _ e _ => e
    · exact (eventually_gt_nhds d).mono fun _ l j => (l.not_ge j).elim
  have er : ∀ᶠ y in 𝓝 x, b ≤ y → p y = g y := by
    rcases (le_of_not_gt B).eq_or_lt with rfl|d
    · exact (v.trans gr.symm).mono fun _ e _ => e
    · exact (eventually_lt_nhds d).mono fun _ l j => (l.not_ge j).elim
  apply (p.positive.pointwise x).germ
  filter_upwards [el, er] with y l r
  split
  · exact l ‹_›
  split
  · exact r ‹_›
  · rfl

def radialTwist (f : ℝ → ℝ) (a : ℝ → Circle) (z : ℂ) :=
  polarPoint (a ‖z‖ * unitDirection z) (f ‖z‖)

variable {f : ℝ → ℝ} {a : ℝ → Circle}

lemma radialTwist_polarPoint (f a) (x) (ht : 0 < t) :
    radialTwist f a (polarPoint x t) = polarPoint (a t * x) (f t) := by
  rw [radialTwist, polarPoint_norm _ ht.le, unitDirection_polarPoint _ ht]

lemma radialTwist_norm (a) (hz : 0 ≤ f ‖z‖) : ‖radialTwist f a z‖ = f ‖z‖ :=
  polarPoint_norm _ hz

lemma radialTwist_once {w : ℂ} (hz : 0 < f ‖z‖) (h : ‖z‖ = ‖w‖)
    (e : radialTwist f a z = radialTwist f a w) : z = w := by
  have r := congrArg unitDirection e
  rw [radialTwist, radialTwist, ← h, unitDirection_polarPoint _ hz,
      unitDirection_polarPoint _ hz] at r
  exact (polarPoint_unitDirection z).symm.trans
    (by rw [mul_left_cancel r, h, polarPoint_unitDirection])

lemma radialTwist_pos (nz : z ≠ 0) (h : Rising f ‖z‖) (l : 0 < f ‖z‖)
    (g : SmoothAt R smoothCircle a ‖z‖) :
    Manifold.Orientation.PreservesOrientationAt Manifold.Orientation.complexOrientation
      Manifold.Orientation.complexOrientation (radialTwist f a) z := by
  have k : SmoothAt (smoothCircle.prod R) smoothCircle (fun q : Circle × ℝ => a q.2 * q.1)
      (unitDirection z, ‖z‖) :=
    (smoothAt_snd.postSmoothAt g).mulCirc smoothAt_fst
  have u :=
    Manifold.Orientation.positiveAt_skew_left k ((Manifold.Orientation.positive_rotation
          (a ‖z‖)).pointwise (unitDirection z)) h

  have n := norm_pos_iff.mpr nz
  rw [← polarPoint_unitDirection z]
  apply (Manifold.Orientation.positiveAt_polar (unitDirection z) n).of_comp_right
  apply (u.comp (Manifold.Orientation.positiveAt_polar _ l)).germ
  have p : ∀ᶠ q : Circle × ℝ in 𝓝 (unitDirection z, ‖z‖), 0 < q.2 :=
    continuous_snd.continuousAt.eventually (eventually_gt_nhds n)
  exact p.mono fun q m => (radialTwist_polarPoint f a q.1 m).symm

lemma radialTwist_id (a) (z : ℂ) : radialTwist id a z = (a ‖z‖ : ℂ) * z := by
  unfold radialTwist polarPoint
  rw [Circle.coe_mul, ← mul_smul_comm]
  exact congrArg _ (polarPoint_unitDirection z)

lemma radialTwist_id_bij (a) : Bijective (radialTwist id a) := by
  refine bijective_iff_has_inverse.mpr
    ⟨radialTwist id (fun t => (a t)⁻¹), fun z => ?_, fun z => ?_⟩ <;>
    simp [radialTwist_id]

lemma mini_turn {r R : ℝ} (pr : 0 < r) (h : r < R) :
    ∃ m : ℂ → ℂ, Bijective m ∧ Manifold.Orientation.PreservesOrientation
      Manifold.Orientation.complexOrientation Manifold.Orientation.complexOrientation m ∧
      (∀ z : ℂ, ‖z‖ ≤ r → m z = -z) ∧ (∀ z : ℂ, R ≤ ‖z‖ → m z = z) := by
  have p := sub_pos.mpr h
  let b (t : ℝ) := Real.smoothTransition ((R - t) / (R - r)) * (1/2)
  have sb : ContDiff ℝ ∞ b :=
    (Real.smoothTransition.contDiff.comp (by fun_prop)).mul contDiff_const
  let a := spin ∘ b

  have low (z : ℂ) (hz : ‖z‖ ≤ r) : radialTwist id a z = -z := by
    have hθ := Real.smoothTransition.one_of_one_le
      (show 1 ≤ (R - ‖z‖)/(R - r) by rw [le_div_iff₀ p]; linarith)
    simp [radialTwist_id, a, b, hθ, spin_half, -one_div]
  refine ⟨_, radialTwist_id_bij a, ?_, low, ?_⟩
  · apply Manifold.Orientation.positive_of
    intro z
    by_cases nz : z = 0
    · have k :
          Manifold.Orientation.PreservesOrientation Manifold.Orientation.complexOrientation
            Manifold.Orientation.complexOrientation (fun z : ℂ => -z) := by
        simpa using Manifold.Orientation.positive_complex_mul (by norm_num : (-1 : ℂ) ≠ 0)
      subst z
      apply (k.pointwise _).germ
      exact (continuous_norm.continuousAt.eventually
        (eventually_lt_nhds (show ‖(0:ℂ)‖ < r by simpa))).mono
          fun z h => (low z h.le).symm
    exact radialTwist_pos nz (rising_id _) (norm_pos_iff.mpr nz)
      (smoothAt_of_global sb.contMDiff _).wrap
  · intro z hz
    have hθ := Real.smoothTransition.zero_of_nonpos
      (show (R - ‖z‖)/(R - r) ≤ 0 by rw [div_nonpos_iff]; right; exact ⟨by linarith, p.le⟩)
    simp [radialTwist_id, a, b, hθ, PageFibration.spin_zero]

namespace PuncturedDisk

/-- Adjust so left puncture goes to the origin. -/
lemma hop (r : PuncturedDisk) :
    ∃ m : ℂ → ℂ, Bijective m ∧ Manifold.Orientation.PreservesOrientation
      Manifold.Orientation.complexOrientation Manifold.Orientation.complexOrientation m ∧
      (∀ z, ‖z - r.left‖ ≤ 1/4 → m z = z - r.left) ∧
      (∀ z, ‖z - 1‖ ≤ 1/4 → m z = z) ∧
      (∀ z, 3 ≤ ‖z‖ → m z = z) := by
  by_cases l : r.left = 0
  · rw [l]
    exact ⟨id, bijective_id, Manifold.Orientation.PreservesOrientation.identity
        _, by simp, by simp, by simp⟩
  have l' : r.left = -1 := by cases r; rfl; rfl; exact (l rfl).elim
  rw [l']
  obtain ⟨m, mb, mp, ml, mh⟩ := mini_turn
    (by norm_num : (0 : ℝ) < 3/4) (by norm_num : (3 : ℝ)/4 < 1)
  obtain ⟨n, nb, np, nl, nh⟩ := mini_turn
    (by norm_num : (0 : ℝ) < 1/4) (by norm_num : (1 : ℝ)/4 < 1/2)
  refine ⟨fun z => n (-(1/2) + m (1/2 + z)), ?_, ?_, ?_, ?_, ?_⟩
  · exact nb.comp ((AddGroup.addLeft_bijective _).comp (mb.comp (AddGroup.addLeft_bijective _)))
  · exact (Manifold.Orientation.positive_complex_add _).comp
      (mp.comp ((Manifold.Orientation.positive_complex_add _).comp np))

  · intro z hz
    have h : ‖(1/2 : ℂ)+z‖ ≤ 3/4 := by
      rw [show 1/2 + z = (z - -1) - 1/2 by ring]
      exact (norm_sub_le ..).trans (by norm_num at hz ⊢; linarith)
    dsimp only; rw [ml _ h, show -(1/2) + -(1/2+z) = -(z - -1) by ring,
        nl _ (by rwa [norm_neg]), neg_neg]
  · intro z hz
    have h := norm_sub_le (1/2+z) (z-1)
    rw [show 1/2+z - (z-1) = 3/2 by ring, show ‖(3/2 : ℂ)‖ = 3/2 by norm_num] at h
    have k := norm_sub_le z (z-1)
    rw [sub_sub_cancel, norm_one] at k
    dsimp only; rw [mh _ (by linarith), neg_add_cancel_left, nh _ (by linarith)]
  · intro z hz
    have k := norm_sub_le (1/2+z) (1/2)
    rw [add_sub_cancel_left, show ‖(1/2 : ℂ)‖ = 1/2 by norm_num] at k
    dsimp only; rw [mh _ (by linarith), neg_add_cancel_left, nh _ (by linarith)]

end PuncturedDisk

lemma rising_third (h : 0 < t) : Rising (fun t => (8 * Real.sqrt t - 1/2)/32) t := by
  apply Manifold.Orientation.positiveAt_real
  · exact (eventually_gt_nhds h).mono fun x hx =>
      ((contDiffAt_const.mul (contDiffAt_id.sqrt hx.ne')).sub contDiffAt_const).div_const _
  · erw [(((Real.hasDerivAt_sqrt h.ne').const_mul (8 : ℝ)).sub_const _).div_const (32 : ℝ) |>.deriv]
    positivity

/-! ## The radial profile -/

def innerRadius (b : Bool) : ℝ := if b then 1/256 else 0

lemma innerRadius_bounds (b : Bool) : innerRadius b ∈ Ico 0 (1/64 : ℝ) := by
  cases b <;> norm_num [innerRadius]

def innerProfile (b : Bool) (t : ℝ) : ℝ :=
  if b then (8 * Real.sqrt t - 1/2)/32 else t

lemma innerProfile_innerRadius (b : Bool) : innerProfile b (innerRadius b) = 0 := by
  cases b <;> norm_num [innerProfile, innerRadius]

lemma innerProfile_rising (b : Bool) (h : innerRadius b ≤ t) : Rising (innerProfile b) t := by
  cases b
  · exact rising_id _
  · exact rising_third ((by norm_num [innerRadius] : (0 : ℝ) < innerRadius true).trans_le h)

private lemma innerProfile_low (b : Bool) : innerProfile b (1/64) < 1/4 := by
  cases b <;> norm_num [innerProfile]

namespace PuncturedDisk
variable (r : PuncturedDisk)

/-- Radius on `Pages.PlanarCurves` near outer end. -/
private def outerProfile (σ : ℝ) (t : ℝ) :=
  288 / (σ - r.orientHeight (r.altitude t))

private lemma mellow {x : ℝ} (h : x ∈ Icc (-6 : ℝ) 2) : x ∈ wide :=
  Icc_subset_Icc (by norm_num) (by norm_num) h

private lemma outerProfile_rising_at {σ y : ℝ} (hy : y ∈ Icc (-6 : ℝ) 2) (l : y < σ) :
    Rising (r.outerProfile σ) (r.radiusAtHeight (r.orientHeight y)) := by
  apply (r.positive_rad (mellow hy)).of_comp_right
  have pos : Rising (fun y => 288/(σ-y)) y := by
    apply Manifold.Orientation.positiveAt_real
    · exact (eventually_lt_nhds l).mono fun _ h =>
        contDiffAt_const.div (by fun_prop) (sub_pos.mpr h).ne'
    erw [((hasDerivAt_const _ (288 : ℝ)).div
      ((hasDerivAt_const _ σ).sub (hasDerivAt_id' y)) (sub_pos.mpr l).ne').deriv]
    exact div_pos (by norm_num) (pow_pos (sub_pos.mpr l) _)
  apply pos.germ
  filter_upwards [Icc_mem_nhds
    (show -6.5 < y by linarith [hy.1])
    (show y < 6.5 by linarith [hy.2])] with y hy
  change _ = r.outerProfile σ (r.radiusAtHeight (r.orientHeight y))
  rw [outerProfile, altitude_rad _ (r.out_wide hy), out_out]

/-- Profile on radii, normalizing open annulus to (0,∞). -/
structure RadialProfile (b : Bool) (s : ℝ) where
  cut : r.orientHeight s ∈ Icc (-2 : ℝ) 2
  f : ℝ → ℝ
  increasingOn : ∀ x ∈ Ico (innerRadius b) (r.radiusAtHeight s), Rising f x
  inner : ∀ x : ℝ, x ≤ 1/64 → f x = innerProfile b x
  mid : ∀ x ∈ Icc (1/4 : ℝ) 4, f x = x
  outer : ∀ y, r.orientHeight y ∈ Ico (-6) (r.orientHeight s) →
    f (r.radiusAtHeight y) = 288 / (r.orientHeight s - r.orientHeight y)

lemma wide_of_out (h : r.orientHeight s ∈ Icc (-6 : ℝ) 2) : s ∈ wide :=
  r.out_out s ▸ r.out_wide (mellow h)

lemma cut_wide (h : r.orientHeight s ∈ Icc (-2 : ℝ) 2) : s ∈ wide :=
  r.wide_of_out (Icc_subset_Icc (by norm_num) le_rfl h)

lemma has_radialProfile (b : Bool) (h : r.orientHeight s ∈ Icc (-2 : ℝ) 2) :
    Nonempty (RadialProfile r b s) := by
  obtain ⟨g, g₁, g₂, m⟩ := rising_join
    (by norm_num : (1/64 : ℝ) < 1/4)
    (innerProfile_rising b (innerRadius_bounds b).2.le) (rising_id _) (innerProfile_low b)
  have rg {x} (hx : innerRadius b ≤ x) : Rising g x :=
    m x (fun _ => innerProfile_rising b hx) (fun _ => rising_id _)
  have ll : -6 < r.orientHeight s := by linarith [h.1]
  have w : r.orientHeight (-6) ∈ wide := r.out_wide (by norm_num [wide])
  have l : g 4 < r.outerProfile (r.orientHeight s) (r.radiusAtHeight (r.orientHeight (-6))) := by
    rw [outerProfile, altitude_rad _ w, out_out, lt_div_iff₀ (sub_pos.mpr ll), g₂ _ (by norm_num),
        id_eq]
    linarith [h.2]
  obtain ⟨f, f₁, f₂, m⟩ := rising_join
    ((by norm_num : (4 : ℝ) < 9).trans (r.rad_hi w))
    (rg (by linarith [(innerRadius_bounds b).2])) (r.outerProfile_rising_at (by norm_num) ll) l
  refine ⟨⟨h, f, ?_, ?_, ?_, ?_⟩⟩

  · intro x hx
    refine m x (fun _ => rg hx.1) ?_
    intro lx
    have p := (innerRadius_bounds b).1.trans hx.1
    have u := (r.lt_rad (r.cut_wide h) p).mp hx.2
    have d : -6 < r.orientHeight (r.altitude x) := by
      rw [← r.out_out (-6), ← not_le, ← r.le_rad w]
      exact lx.not_ge
    have t : r.orientHeight (r.altitude x) ∈ Icc (-6 : ℝ) 2 := ⟨d.le, u.le.trans h.2⟩
    have k := r.outerProfile_rising_at t u
    rwa [out_out, ← (r.eq_rad (r.wide_of_out t) p).mpr rfl] at k
  · exact fun x hx => (f₁ x (by linarith)).trans (g₁ x hx)
  · exact fun x hx => (f₁ x hx.2).trans (g₂ x hx.1)
  · intro y hy
    have wy := r.wide_of_out ⟨hy.1, hy.2.le.trans h.2⟩
    have k : r.radiusAtHeight (r.orientHeight (-6)) ≤ r.radiusAtHeight y := by
      rw [← not_lt, r.rad_lt wy w, out_out]
      exact not_lt.mpr hy.1
    rw [f₂ _ k, outerProfile, altitude_rad _ wy]

variable {r} {b : Bool}

lemma RadialProfile.bij (p : RadialProfile r b s) :
    BijOn p.f (Ioo (innerRadius b) (r.radiusAtHeight s)) (Ioi 0) := by
  have w := r.cut_wide p.cut
  have bs : innerRadius b < r.radiusAtHeight s := by linarith [(innerRadius_bounds b).2,r.rad_hi w]
  have start : p.f (innerRadius b) = 0 :=
    (p.inner _ (innerRadius_bounds b).2.le).trans (innerProfile_innerRadius b)
  have m := rising_strict (convex_Ico _ _) p.increasingOn
  refine ⟨?_, m.injOn.mono Ioo_subset_Ico_self, ?_⟩
  · exact fun x hx => start ▸ m ⟨le_rfl, bs⟩ (Ioo_subset_Ico_self hx) hx.1
  intro y hy
  change 0 < y at hy
  have l : -6 < r.orientHeight s := by linarith [p.cut.1]
  obtain ⟨x, a, c⟩ := exists_between
    (max_lt l (sub_lt_self _ (show 0 < 288 / y by positivity)))
  obtain ⟨a, d⟩ := max_lt_iff.mp a
  have q : r.orientHeight (r.orientHeight x) ∈ Ico (-6 : ℝ) (r.orientHeight s) :=
    by rw [out_out]; exact ⟨a.le,c⟩
  have j : y < p.f (r.radiusAtHeight (r.orientHeight x)) := by
    rw [p.outer _ q, out_out, lt_div_iff₀ (sub_pos.mpr c), mul_comm]
    exact (lt_div_iff₀ hy).mp (by linarith)
  have wx := r.wide_of_out ⟨q.1, q.2.le.trans p.cut.2⟩
  have i := (r.rad_lt wx w).mpr q.2

  have bx : innerRadius b ≤ r.radiusAtHeight (r.orientHeight x) := by linarith [(innerRadius_bounds b).2,r.rad_hi wx]
  refine image_mono (Ioo_subset_Ioo le_rfl i.le)
    (intermediate_value_Ioo bx ?_ ⟨start.trans_lt hy, j⟩)
  exact fun z hz => (LocalDiffeoAt.continuous (p.increasingOn z ⟨hz.1,
          hz.2.trans_lt i⟩).regular).continuousWithinAt

end PuncturedDisk
end PageFibration

end

end OAI.Geometry.ExoticSphere

/-! ## Normalizing orbit disks -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace PageFibration
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Manifold.Surface hiding logPolar
open Set Function Filter _root_.Topology
open Skein.FramedFamily
open scoped ContDiff
open Manifold.PlanarMulticurve Manifold.PlanarMulticurve.PageCharts Pages.PlanarCurves
  Manifold.PlanarIsotopy Skein.FramedCurve

namespace PuncturedDisk
variable {s t : ℝ} {z : ℂ} (r : PuncturedDisk) {b : Bool}

def truncatedDomain (b : Bool) (s : ℝ) : Set ℂ :=
  {z | ‖z‖ < r.radiusAtHeight s ∧ innerRadius b < ‖z - r.left‖ ∧ z ≠ 1}

lemma isOpen_truncatedDomain : IsOpen (r.truncatedDomain b s) :=
  (isOpen_lt continuous_norm continuous_const).inter
    ((isOpen_lt continuous_const (continuous_id'.sub continuous_const).norm).inter
      isClosed_singleton.isOpen_compl)

lemma truncatedDomain_subset_disk (hs : s ∈ seamInterval) : r.truncatedDomain b s ⊆ r.disk := by
  rintro z ⟨l, h, g⟩
  exact ⟨l.trans (r.rad_in hs),
    sub_ne_zero.mp (norm_pos_iff.mp ((innerRadius_bounds b).1.trans_lt h)), g⟩

lemma mem_truncatedDomain_iff (hz : z ∈ r.disk) (hs : s ∈ wide) :
    z ∈ r.truncatedDomain b s ↔ r.orientHeight (r.height z) < r.orientHeight s ∧ innerRadius b <
      ‖z - r.left‖ := by
  rw [truncatedDomain, mem_ofPred, lt_rad _ hs (norm_nonneg _), and_iff_left hz.2.2]
  rfl

lemma mem_truncatedDomain_false_iff (hz : z ∈ r.disk) (hs : s ∈ wide) :
    z ∈ r.truncatedDomain false s ↔ r.orientHeight (r.height z) < r.orientHeight s := by
  rw [mem_truncatedDomain_iff _ hz hs]
  exact and_iff_left (norm_pos_iff.mpr (sub_ne_zero.mpr hz.2.1))

/-- Hole label and radius on new disk (at `Pages.PlanarCurves` depth d). -/
def label (i : Bool) : Fin 2 := if i then 1 else 0

def innerChartRadius (b i : Bool) (d : ℝ) :=
  if b = true ∧ i = false then ((d+1/2)/8)^2 else d/32

def innerChart (b i : Bool) (y : Circle) (d : ℝ) :=
  r.hole i + polarPoint y (innerChartRadius b i d)

lemma innerChartRadius_bounds (b : Bool) (hd : t ∈ Ioc (0 : ℝ) (1/2)) :
    innerChartRadius b false t ∈ Ioc (innerRadius b) (1/64) := by
  obtain ⟨l, h⟩ := hd
  cases b <;> simp [innerChartRadius, innerRadius] <;> constructor <;> nlinarith

lemma innerChartRadius_small (b i : Bool) (hd : t ∈ Ioc (0 : ℝ) (1/2)) :
    innerChartRadius b i t ∈ Ioc 0 (1/64) := by
  cases i
  · exact Ioc_subset_Ioc (innerRadius_bounds b).1 le_rfl (innerChartRadius_bounds b hd)
  · rw [innerChartRadius, ite_eq_right (by simp)]
    exact ⟨by linarith [hd.1], by linarith [hd.2]⟩

lemma innerChartRadius_innerProfile (b : Bool) (hd : 0 < t) :
    innerProfile b (innerChartRadius b false t) = t/32 := by
  cases b
  · rfl
  · change (8 * Real.sqrt (((t+1/2)/8)^2) - 1/2)/32 = _
    rw [Real.sqrt_sq (by positivity)]; ring

lemma innerChart_norm (b i) (y) (hd : t ∈ Ioc (0 : ℝ) (1/2)) :
    ‖r.innerChart b i y t - r.hole i‖ = innerChartRadius b i t := by
  rw [innerChart, add_sub_cancel_left, polarPoint_norm _ (innerChartRadius_small b i hd).1.le]

lemma hole_apart : 1 ≤ ‖1 - r.left‖ := by unfold left; split <;> norm_num

lemma innerChart_mem (b i) (y) (hd : t ∈ Ioc (0 : ℝ) (1/2)) (hs : s ∈ wide) :
    r.innerChart b i y t ∈ r.truncatedDomain b s := by
  set z := r.innerChart b i y t
  have e := r.innerChart_norm b i y hd
  have ⟨a, c⟩ := innerChartRadius_small b i hd
  refine ⟨?_, ?_⟩
  · linarith [norm_le_norm_sub_add z (r.hole i), r.hole_norm i, r.rad_hi hs]
  have l := norm_sub_le_norm_sub_add_norm_sub (1 : ℂ) z r.left
  rw [norm_sub_rev (1 : ℂ) z] at l
  cases i
  · change ‖z - r.left‖ = _ at e
    exact ⟨e.symm ▸ (innerChartRadius_bounds b hd).1,
      sub_ne_zero.mp (norm_pos_iff.mp (by linarith [r.hole_apart]))⟩

  · change ‖z - 1‖ = _ at e
    exact ⟨by linarith [r.hole_apart,(innerRadius_bounds b).2],
      sub_ne_zero.mp (norm_pos_iff.mp (e.symm ▸ a))⟩

def distance (s t : ℝ) := (r.orientHeight s - r.orientHeight t)/9

lemma outer_band (hs : r.orientHeight s ∈ Icc (-2 : ℝ) 2)
    (ht : r.orientHeight t ∈ Ico (-6 : ℝ) (r.orientHeight s)) :
    t ∈ wide ∧ r.distance s t ∈ Ioo 0 1 :=
  ⟨r.wide_of_out ⟨ht.1, ht.2.le.trans hs.2⟩, by
    unfold distance; constructor <;> linarith [hs.2, ht.1, ht.2]⟩

lemma outer_mem_truncatedDomain (b : Bool) (y) (hs : r.orientHeight s ∈ Icc (-2 : ℝ) 2)
    (ht : r.orientHeight t ∈ Ico (-6 : ℝ) (r.orientHeight s)) :
    r.outer y t ∈ r.truncatedDomain b s := by
  have w := (r.outer_band hs ht).1
  have e := r.norm_outer y w
  have l : 9 < ‖r.outer y t‖ := by rw [e]; exact r.rad_hi w
  refine ⟨e.trans_lt ((r.rad_lt w (r.cut_wide hs)).mpr ht.2), ?_, ?_⟩
  · linarith [norm_le_norm_sub_add (r.outer y t) r.left,
      show ‖r.left‖ ≤ 1 from r.hole_norm false, (innerRadius_bounds b).2]
  · intro g; rw [g, norm_one] at l; linarith

structure DiskChart (b : Bool) (s : ℝ) (u : Circle) where
  cut : r.orientHeight s ∈ Icc (-2 : ℝ) 2
  f : ℂ → ℂ
  pos : ∀ z ∈ r.truncatedDomain b s, Manifold.Orientation.PreservesOrientationAt Manifold.Orientation.complexOrientation Manifold.Orientation.complexOrientation f z
  bij : BijOn f (r.truncatedDomain b s) (Pages.PlanarCurves.puncturedPlane 2)
  inner : ∀ i y {t}, t ∈ Ioc (0 : ℝ) (1/2) →
    f (r.innerChart b i y t) = collarMap (some (PuncturedDisk.label i)) (y, t)
  outerProfile : ∀ y {t}, r.orientHeight t ∈ Ico (-6 : ℝ) (r.orientHeight s) →
    f (r.outer y t) = collarMap (n := 2) none (u * y⁻¹, r.distance s t)

private structure TranslatePuncture where
  m : ℂ → ℂ
  bij : Bijective m
  pos : Manifold.Orientation.PreservesOrientation Manifold.Orientation.complexOrientation Manifold.Orientation.complexOrientation m
  first : ∀ z, ‖z - r.left‖ ≤ 1/4 → m z = z - r.left
  close : ∀ z, ‖z - 1‖ ≤ 1/4 → m z = z
  away : ∀ z, 3 ≤ ‖z‖ → m z = z

variable {r}

private lemma TranslatePuncture.test (p : TranslatePuncture r) (hs : s ∈ wide) :
    z ∈ r.truncatedDomain b s ↔
      ‖p.m z‖ ∈ Ioo (innerRadius b) (r.radiusAtHeight s) ∧ p.m z ≠ 1 := by
  have h₁ : ‖p.m z‖ ≤ innerRadius b ↔ ‖z - r.left‖ ≤ innerRadius b := by
    have d : innerRadius b ≤ 1/4 := (innerRadius_bounds b).2.le.trans (by norm_num)
    constructor

    · intro h
      have eq := p.first (p.m z + r.left) (by rw [add_sub_cancel_right]; exact h.trans d)
      rw [add_sub_cancel_right] at eq
      rwa [← p.bij.1 eq, add_sub_cancel_right]
    · exact fun h => by rwa [p.first z (h.trans d)]
  have h₂ : r.radiusAtHeight s ≤ ‖p.m z‖ ↔ r.radiusAtHeight s ≤ ‖z‖ := by
    have d : 3 ≤ r.radiusAtHeight s := by linarith [r.rad_hi hs]
    constructor
    · intro h; rwa [← p.bij.1 (p.away _ (d.trans h))]
    · intro h; rwa [p.away z (d.trans h)]
  have h₃ : p.m z ≠ 1 ↔ z ≠ 1 :=
    by conv_lhs => rw [← p.close 1 (by simp)]
       exact p.bij.1.ne_iff
  rw [h₃, mem_Ioo, ← not_le, ← not_le (a := r.radiusAtHeight s), h₁, h₂, not_le, not_le]
  exact ⟨fun h => ⟨⟨h.2.1, h.1⟩, h.2.2⟩, fun h => ⟨h.1.2, h.1.1, h.2⟩⟩

private structure Twist (u : Circle) where
  a : ℝ → Circle
  smooth : ∀ t, SmoothAt R smoothCircle a t
  low : ∀ t : ℝ, t ≤ 4 → a t = 1
  high : ∀ t : ℝ, 9 ≤ t → a t = u⁻¹

private lemma twist_exists (u) : Nonempty (Twist u) := by
  obtain ⟨v, h⟩ := PageFibration.spin_surj u⁻¹
  let g (t : ℝ) := v * Real.smoothTransition (t - 4)
  have k : ContDiff ℝ ∞ g :=
    contDiff_const.mul (Real.smoothTransition.contDiff.comp (by fun_prop))
  refine ⟨⟨spin ∘ g, fun t => (smoothAt_of_global k.contMDiff t).wrap, ?_, ?_⟩⟩
  · intro t ht; rw [comp_apply]; unfold g
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, PageFibration.spin_zero]
  · intro t ht; rw [comp_apply]; unfold g
    rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one, h]

private lemma mem_twicePuncturedPlane :
    z ∈ Pages.PlanarCurves.puncturedPlane 2 ↔ z ≠ 0 ∧ z ≠ 1 := by
  rw [puncturedPlane_iff, Fin.forall_fin_two]
  simp

private lemma TranslatePuncture.image_bij (p : TranslatePuncture r) (hs : s ∈ wide) :
    BijOn p.m (r.truncatedDomain b s) {z | ‖z‖ ∈ Ioo (innerRadius b) (r.radiusAtHeight s) ∧ z ≠ 1} := by
  refine ⟨fun _ hz => (p.test hs).mp hz, p.bij.1.injOn, ?_⟩
  intro z hz
  obtain ⟨z, rfl⟩ := p.bij.2 z
  exact ⟨z, (p.test hs).mpr hz, rfl⟩

variable {u : Circle}

private lemma spiral_middle (f : RadialProfile r b s) (g : Twist u)
    (hz : ‖z‖ ∈ Icc (1/4 : ℝ) 4) : radialTwist f.f g.a z = z := by
  rw [radialTwist, f.mid _ hz, g.low _ hz.2, one_mul, polarPoint_unitDirection]

private lemma spiral_bij (f : RadialProfile r b s) (g : Twist u) :
    BijOn (radialTwist f.f g.a)
      {z | ‖z‖ ∈ Ioo (innerRadius b) (r.radiusAtHeight s) ∧ z ≠ 1} (Pages.PlanarCurves.puncturedPlane 2) := by
  have pos {z : ℂ} (hz : ‖z‖ ∈ Ioo (innerRadius b) (r.radiusAtHeight s)) : 0 < f.f ‖z‖ := f.bij.1 hz
  have i : InjOn (radialTwist f.f g.a) {z | ‖z‖ ∈ Ioo (innerRadius b) (r.radiusAtHeight s)} := by
    intro z hz w hw e
    have h := congrArg norm e
    rw [radialTwist_norm _ (pos hz).le, radialTwist_norm _ (pos hw).le] at h
    exact radialTwist_once (pos hz) (f.bij.2.1 hz hw h) e
  have o : radialTwist f.f g.a 1 = 1 := spiral_middle f g (by norm_num)
  refine ⟨?_, fun _ hz _ hw => i hz.1 hw.1, ?_⟩
  · rintro z ⟨hz, n⟩
    have p := (pos hz).trans_le (ge_of_eq (radialTwist_norm g.a (pos hz).le))
    refine mem_twicePuncturedPlane.mpr ⟨norm_pos_iff.mp p, fun e => n (i hz ?_ (e.trans o.symm))⟩
    rw [mem_ofPred, norm_one]
    exact ⟨by linarith [(innerRadius_bounds b).2], by linarith [r.rad_hi (r.cut_wide f.cut)]⟩

  intro z hz
  have ⟨nz, ne⟩ := mem_twicePuncturedPlane.mp hz
  obtain ⟨t, ht, e⟩ := f.bij.2.2 (mem_Ioi.mpr (norm_pos_iff.mpr nz))
  let y := (g.a t)⁻¹ * unitDirection z
  have q := (innerRadius_bounds b).1.trans_lt ht.1
  have h : radialTwist f.f g.a (polarPoint y t) = z := by
    rw [radialTwist_polarPoint _ _ _ q, e, mul_inv_cancel_left _ (unitDirection z),
        polarPoint_unitDirection]
  exact ⟨_, ⟨(polarPoint_norm y q.le).symm ▸ ht,
      fun k => ne (h.symm.trans (k ▸ o))⟩, h⟩

private lemma spiral_first (f : RadialProfile r b s) (g : Twist u)
    (p : TranslatePuncture r) (y) {t} (ht : t ∈ Ioc (0 : ℝ) (1/2)) :
    radialTwist f.f g.a (p.m (r.innerChart b false y t)) =
      collarMap (some (PuncturedDisk.label false)) (y, t) := by
  have ⟨l, h⟩ := innerChartRadius_small b false ht
  have e := r.innerChart_norm b false y ht
  rw [p.first _ (e.trans_le (by linarith)),innerChart]
  change radialTwist _ _ (r.left + _ - _) = (↑(0 : ℕ) : ℂ) + _
  rw [add_sub_cancel_left, radialTwist_polarPoint _ _ _ l, g.low _ (by linarith),
    one_mul, f.inner _ h, innerChartRadius_innerProfile _ ht.1, Nat.cast_zero, zero_add]; rfl

private lemma spiral_second (f : RadialProfile r b s) (g : Twist u)
    (p : TranslatePuncture r) (y) {t} (ht : t ∈ Ioc (0 : ℝ) (1/2)) :
    radialTwist f.f g.a (p.m (r.innerChart b true y t)) =
      collarMap (some (PuncturedDisk.label true)) (y, t) := by
  have h : ‖r.innerChart b true y t - 1‖ ≤ 1/4 :=
    (r.innerChart_norm b true y ht).trans_le
      ((innerChartRadius_small b true ht).2.trans (by norm_num))
  rw [p.close _ h, spiral_middle]
  · simp [innerChart, hole, polarPoint, innerChartRadius, PuncturedDisk.label, collarMap_some]
  · have e := abs_norm_sub_norm_le (r.innerChart b true y t) 1
    rw [norm_one, abs_le] at e
    exact ⟨by linarith [e.1], by linarith [e.2]⟩

private lemma spiral_outerProfile (f : RadialProfile r b s) (g : Twist u)
    (p : TranslatePuncture r) (y) {t} (ht : r.orientHeight t ∈ Ico (-6 : ℝ) (r.orientHeight s)) :
    radialTwist f.f g.a (p.m (r.outer y t)) =
      collarMap (n := 2) none (u * y⁻¹, r.distance s t) := by
  have w := (r.outer_band f.cut ht).1
  have d := r.rad_hi w
  rw [p.away _ ((by linarith : 3 ≤ r.radiusAtHeight t).trans_eq
    (r.norm_outer y w).symm), outer,
    radialTwist_polarPoint _ _ _ (r.rad_pos w), f.outer t ht, g.high _ d.le,
    collarMap_none, distance, polarPoint]
  simp [Complex.real_smul, div_eq_mul_inv]
  ring

lemma has_diskChart (b) (h : r.orientHeight s ∈ Icc (-2 : ℝ) 2) (u) :
    Nonempty (r.DiskChart b s u) := by
  obtain ⟨m, i, k, x, y, z⟩ := r.hop
  let p : TranslatePuncture r := ⟨m, i, k, x, y, z⟩
  obtain ⟨f⟩ := r.has_radialProfile b h
  obtain ⟨g⟩ := twist_exists u
  refine ⟨⟨h, _, ?_, (spiral_bij f g).comp (p.image_bij (r.cut_wide h)),
    ?_, spiral_outerProfile f g p⟩⟩
  · intro w hw
    have ht := ((p.test (r.cut_wide h)).mp hw).1
    have nz := norm_pos_iff.mp ((innerRadius_bounds b).1.trans_lt ht.1)
    exact (p.pos.pointwise _).comp (radialTwist_pos nz
      (f.increasingOn _ (Ioo_subset_Ico_self ht)) (f.bij.1 ht) (g.smooth _))
  · rintro (_|_)
    · exact spiral_first f g p
    · exact spiral_second f g p

namespace DiskChart
variable (p : r.DiskChart b s u)

open Classical in
/-- Normalization, valued in pants. -/
def toPage (z : ℂ) : (page 2).X :=
  if h : z ∈ r.truncatedDomain b s then ⟨p.f z, p.bij.1 h⟩ else ⟨_,
      (puncturedPlane_nonempty 2).some_mem⟩

lemma val (hz : z ∈ r.truncatedDomain b s) : (p.toPage z).val = p.f z := by
  rw [toPage, dite_eq_left hz]

lemma onto (x : (page 2).X) : ∃ z ∈ r.truncatedDomain b s, p.toPage z = x := by
  obtain ⟨z, hz, e⟩ := p.bij.2.2 x.2
  exact ⟨z, hz, Subtype.ext ((p.val hz).trans e)⟩

lemma inj : InjOn p.toPage (r.truncatedDomain b s) := by
  intro z hz w hw e
  apply p.bij.2.1 hz hw
  rw [← p.val hz, ← p.val hw, e]

lemma mount_pos (hz : z ∈ r.truncatedDomain b s) :
    Manifold.Orientation.PreservesOrientationAt Manifold.Orientation.complexOrientation
      (page 2).orientation p.toPage z :=
  ((positive_val 2).pointwise _).of_comp_left Subtype.val_injective
    ((p.pos _ hz).germ (by
      filter_upwards [r.isOpen_truncatedDomain.mem_nhds hz] with z hz using (p.val hz).symm))

lemma cuff_inner (i y) (ht : t ∈ Ioc (0 : ℝ) (1/2)) :
    p.toPage (r.innerChart b i y t) = cuff (some (PuncturedDisk.label i)) (y, t) := by
  apply Subtype.ext
  rw [p.val (r.innerChart_mem b i y ht (r.cut_wide p.cut)), p.inner i y ht,
    cuff_val (by decide) _ ⟨ht.1,ht.2.trans (by norm_num)⟩]

lemma cuff_outerProfile (y) (ht : r.orientHeight t ∈ Ico (-6 : ℝ) (r.orientHeight s)) :
    p.toPage (r.outer y t) = cuff none (u * y⁻¹, r.distance s t) := by
  have h := (r.outer_band p.cut ht).2
  apply Subtype.ext
  rw [p.val (r.outer_mem_truncatedDomain b y p.cut ht), p.outerProfile y ht,
    cuff_val (by decide) _ ⟨h.1,h.2.le.trans (by norm_num)⟩]

end DiskChart
end PuncturedDisk
end PageFibration

end

end OAI.Geometry.ExoticSphere
