module

public import OAI.MathematicalPhysics.NewtonianGravity.One.LinkSpec
public import OAI.MathematicalPhysics.NewtonianGravity.FastVolume
public import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Scales
import OAI.MathematicalPhysics.NewtonianGravity.Est
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Measure.Real
import OAI.MathematicalPhysics.NewtonianGravity.TameGrowth

/-!
# Trimming patches and guard costs

Boundary estimates for the link price proof.

## Dither law and guards in the group patch

Paper I §§L, ZD. The link price estimates use an ideal measure on the group
patch, having a positive continuous density independent of dither. The
normalized dither is uniformly distributed, and the duration factor near
one has positive mass.

In actual links we shrink the patch and remove the vicinity of cut points.
These come from the prediction panels (even a couple steps ahead), and from
stop decisions. This first part deals with a generic finite set of cut points.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Gr

open Set MeasureTheory Metric
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.FastBox
    OAI.MathematicalPhysics.NewtonianGravity.FastVolume ENNReal
open ENNReal (ofReal)

variable {d : ℕ} {g h : Gr d}

theorem width_pos : 0 < width := by unfold width; est

def patch (d : ℕ) : Set (Gr d) := ball (gb d) width

def rim (d : ℕ) : Set (Gr d) := closedBall (gb d) width

theorem patch_rim : patch d ⊆ rim d := ball_subset_closedBall

theorem patch_open : IsOpen (patch d) := isOpen_ball

theorem continuous_dye : Continuous (dye (d := d)) :=
  ((continuous_snd.snd.sub continuous_const).div_const _).add continuous_const

def dyeCut (t : ℝ) := (t - 1/2) * (2 * width) + 1

theorem dyeCut_gap (t : ℝ) (g : Gr d) : |g.zeta - dyeCut t| ≤ |g.dye - t| := by
  unfold dyeCut dye width
  est

theorem measurable_time : Measurable (timeFactor (d := d)) :=
  measurable_snd.snd.div (measurable_snd.fst.pow_const _)

theorem zeta_le_dist (g h : Gr d) : |g.zeta - h.zeta| ≤ dist g h := by
  rw [Prod.dist_eq, Prod.dist_eq]
  exact (le_max_right _ _).trans (le_max_right ..)

theorem dye_range (hg : g ∈ rim d) : g.dye ∈ Icc 0 1 := by
  have h : |g.zeta - 1| ≤ 1/1000 := (zeta_le_dist _ _).trans hg
  unfold dye width
  constructor <;> est [h]

theorem dye_lip (g h : Gr d) : |g.dye - h.dye| ≤ 500 * dist g h := by
  unfold dye width
  est [zeta_le_dist g h]

theorem rim_box : rim d ⊆ box d := by
  have val {z : ℝ} (h : dist z 1 ≤ 1/1000) : z ∈ Icc (1/2) 2 := by
    rw [Real.dist_eq] at h
    constructor <;> est [h]
  intro g hg
  rw [rim, mem_closedBall, Prod.dist_eq, Prod.dist_eq, max_le_iff, max_le_iff] at hg
  have h : width ≤ 1 := by unfold width; est
  exact ⟨hg.1.trans h, val hg.2.1, val hg.2.2⟩

theorem time_range (hg : g ∈ rim d) : g.timeFactor ∈ Icc (1/100) 100 := by
  obtain ⟨h₁, h₂⟩ : g.sigma ∈ Icc (1/2) 2 := (rim_box hg).2.1
  obtain ⟨h₃, h₄⟩ : g.zeta ∈ Icc (1/2) 2 := (rim_box hg).2.2
  unfold timeFactor
  constructor <;> est [h₁, h₂, h₃, h₄]

theorem rim_compact : IsCompact (rim d) := isCompact_closedBall ..

theorem time_smooth : ContDiffOn ℝ 1 timeFactor (rim d) := by
  have hs : ContDiffOn ℝ 1 sigma (rim d) := contDiff_snd.fst.contDiffOn
  have hz : ContDiffOn ℝ 1 zeta (rim d) := contDiff_snd.snd.contDiffOn
  refine hz.div (hs.pow _) (fun g hg => pow_ne_zero _ ?_)
  exact (one_half_pos.trans_le (rim_box hg).2.1.1).ne'

theorem lip_of_smooth {f : Gr d → ℝ} (h : ContDiffOn ℝ 1 f (rim d)) :
    ∃ K, LipschitzOnWith K f (rim d) :=
  h.exists_lipschitzOnWith one_ne_zero (convex_closedBall ..) rim_compact

def window (d : ℕ) (r : ℝ) : Set (Gr d) := {g | |g.timeFactor-1| < r}

theorem measurableSet_window (r : ℝ) : MeasurableSet (window d r) :=
  measurableSet_lt (measurable_time.sub_const _).norm measurable_const

/-! ### Guard zones -/

variable {r s : ℝ} {u v : Finset ℝ}

def zone (d : ℕ) (cuts : Finset ℝ) (r : ℝ) : Set (Gr d) :=
  {g | dist g (gb d) < width-r ∧ ∀ t ∈ cuts, r < |g.zeta-t|}

theorem zone_patch (hr : 0 ≤ r) : zone d u r ⊆ patch d :=
  fun _ h => h.1.trans_le (sub_le_self _ hr)

theorem zone_clear (hg : g ∈ zone d u r) (hs : s ≤ r) (hv : v ⊆ u) :
    Predict.Clear v g.zeta s :=
  fun t ht => hs.trans (hg.2 t (hv ht)).le

theorem zone_open : IsOpen (zone d u r) := by
  rw [zone, ofPred_and]
  simp_rw [ofPred_forall]
  exact isOpen_ball.inter (isOpen_biInter_finset fun _ _ =>
    isOpen_lt continuous_const (continuous_snd.snd.sub continuous_const).abs)

theorem zone_move (hg : g ∈ zone d u r) (hv : v ⊆ u)
    (hs : dist g h + s ≤ r) : h ∈ zone d v s := by
  constructor
  · have ht := dist_triangle h g (gb d)
    rw [dist_comm h g] at ht
    est [hg.1, hs, ht]
  · intro t ht
    est [zeta_le_dist g h, hs, hg.2 t (hv ht)]

theorem zone_mono (hv : v ⊆ u) (hs : s ≤ r) : zone d u r ⊆ zone d v s :=
  fun _ hg => zone_move hg hv (by rwa [dist_self, zero_add])

/-! ### Pool distribution -/

def pool (R : Gr d → ℝ) : Measure (Gr d) :=
  (volume.restrict (patch d)).withDensity (ofReal ∘ R)

variable {A : Set (Gr d)}

theorem pool_apply (R : Gr d → ℝ) (hA : MeasurableSet A) :
    pool R A = ∫⁻ g in A ∩ patch d, ofReal (R g) := by
  rw [pool, withDensity_apply _ hA, Measure.restrict_restrict hA]
  rfl

structure Fair (R : Gr d → ℝ) : Prop where
  smooth : ContDiffOn ℝ 1 R (rim d)
  pos ⦃g : Gr d⦄ : g ∈ rim d → 0 < R g
  flat ⦃g : Gr d⦄ : g ∈ rim d → R g = R (g.rot, g.sigma, 1)

namespace Fair

variable {R : Gr d → ℝ} (f : Fair R)
include f

omit f in
private theorem rim_ne (d : ℕ) : (rim d).Nonempty :=
  ⟨_, patch_rim (mem_ball_self width_pos)⟩

theorem lower : ∃ c : ℝ, 0 < c ∧ ∀ g ∈ rim d, c ≤ R g := by
  obtain ⟨g, hg, h⟩ := rim_compact.exists_isMinOn (rim_ne _) f.smooth.continuousOn
  exact ⟨_, f.pos hg, fun _ hy => h hy⟩

theorem upper : ∃ c : ℝ, 0 < c ∧ ∀ g ∈ rim d, |R g| ≤ c := by
  obtain ⟨g, hg, h⟩ := rim_compact.exists_isMaxOn (rim_ne _) f.smooth.continuousOn
  exact ⟨_, f.pos hg, fun _ hy => (abs_of_pos (f.pos hy)).le.trans (h hy)⟩

private theorem pool_bound : ∃ c : ℝ, 0 < c ∧ ∀ A : Set (Gr d), MeasurableSet A →
    pool R A ≤ ofReal c * volume (A ∩ patch d) := by
  obtain ⟨c, hc, h⟩ := f.upper
  refine ⟨c, hc, fun A hA => ?_⟩
  rw [pool_apply _ hA, ← setLIntegral_const]
  exact setLIntegral_mono measurable_const (fun g hg =>
    ENNReal.ofReal_mono ((le_abs_self _).trans (h g (patch_rim hg.2))))

theorem finite : IsFiniteMeasure (pool R) := by
  obtain ⟨c, _, h⟩ := f.pool_bound
  refine ⟨(h univ MeasurableSet.univ).trans_lt ?_⟩
  rw [univ_inter]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top

theorem positive (hA : MeasurableSet A) (hb : A ∈ nhds (gb d)) :
    0 < (pool R).real A := by
  have := f.finite
  obtain ⟨c, hc, h⟩ := f.lower
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  apply ne_of_gt
  rw [pool_apply _ hA]
  have := volume.measure_pos_of_mem_nhds
    (show A ∩ patch d ∈ nhds (gb d) from Filter.inter_mem hb (ball_mem_nhds _ width_pos))
  refine (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc).ne' this.ne').trans_le ?_
  rw [← setLIntegral_const]
  exact lintegral_mono_ae ((ae_restrict_mem (hA.inter patch_open.measurableSet)).mono
    fun g hg => ENNReal.ofReal_mono (h g (patch_rim hg.2)))

theorem pos_univ : 0 < (pool R).real univ :=
  f.positive MeasurableSet.univ Filter.univ_mem

theorem pos_window (hr : 0 < r) : 0 < (pool R).real (window d r) := by
  apply f.positive (measurableSet_window _)
  have h : ContinuousAt timeFactor (gb d) :=
    time_smooth.continuousOn.continuousAt (closedBall_mem_nhds _ width_pos)
  have ht : (gb d).timeFactor = 1 := by change 1 / (1:ℝ)^3 = 1; est
  exact (h.sub_const 1).abs (gt_mem_nhds (by simpa [ht] using hr))

/-- The dither marginal is uniform in the pool. -/
theorem zeta_marginal :
    ∃ c : ℝ≥0∞, ∀ S : Set ℝ, MeasurableSet S →
      pool R (zeta ⁻¹' S) = c * volume (S ∩ ball 1 width) := by
  classical
  let F := (rim d).piecewise R (fun _ => 0)
  let g (x : Gr d) := ofReal (F (x.rot, x.sigma, 1))
  have hg : Measurable g := by
    have hF : Measurable F := f.smooth.continuousOn.measurable_piecewise
      continuousOn_const rim_compact.measurableSet
    exact (hF.comp (measurable_fst.prodMk
      (measurable_snd.fst.prodMk measurable_const))).ennreal_ofReal
  let a := ball (0 : Biv d) width
  let b := ball (1 : ℝ) width
  have eqn : patch d = a ×ˢ (b ×ˢ b) := by
    unfold a b
    rw [ball_prod_same, ball_prod_same]
    rfl
  have eq {x : Gr d} (hx : x ∈ patch d) : ofReal (R x) = g x := by
    have hy : (x.rot, x.sigma, 1) ∈ patch d := by
      rw [eqn] at hx ⊢
      exact ⟨hx.1, hx.2.1, mem_ball_self width_pos⟩
    unfold g F
    rw [piecewise_eq_of_mem _ _ _ (patch_rim hy), f.flat (patch_rim hx)]
  refine ⟨∫⁻ x in a, ∫⁻ y in b, g (x, y, 1), fun S hS => ?_⟩
  have m : MeasurableSet (zeta (d := d) ⁻¹' S) := hS.preimage measurable_snd.snd
  rw [pool_apply _ m, setLIntegral_congr_fun (m.inter patch_open.measurableSet)
    (fun x hx => eq hx.2)]
  have eq' : zeta ⁻¹' S ∩ patch d = a ×ˢ (b ×ˢ (S ∩ b)) := by
    rw [eqn]
    exact Set.ext fun x =>
      ⟨fun ⟨s, h, k, l⟩ => ⟨h, k, s, l⟩, fun ⟨h, k, s, l⟩ => ⟨s, h, k, l⟩⟩
  have fin : volume (S ∩ ball 1 width) ≠ ∞ :=
    (lt_of_le_of_lt (measure_mono inter_subset_right) measure_ball_lt_top).ne
  rw [eq', Measure.volume_eq_prod, setLIntegral_prod g hg.aemeasurable,
    ← lintegral_mul_const' _ _ fin]
  refine lintegral_congr (fun x => ?_)
  have hx : Measurable (fun y => g (x, y)) := hg.comp measurable_prodMk_left
  rw [Measure.volume_eq_prod, setLIntegral_prod _ hx.aemeasurable,
    ← lintegral_mul_const' _ _ fin]
  exact lintegral_congr (fun y => setLIntegral_const (S ∩ b) (g (x, y, 1)))

theorem dye_marginal {S : Set ℝ} (hm : MeasurableSet S) (hs : S ⊆ Icc 0 1) :
    (pool R).real (dye ⁻¹' S) = (pool R).real univ * volume.real S := by
  let g (x : ℝ) := (x - 1) / (2 * width) + 1/2
  have hg : Measurable g :=
    ((measurable_id.sub_const _).div_const _).add_const _
  obtain ⟨c, hc⟩ := f.zeta_marginal
  have all := hc _ MeasurableSet.univ
  rw [preimage_univ, univ_inter, Real.volume_ball] at all
  have incl : g ⁻¹' S ⊆ Icc (1-width) (1+width) := by
    intro x hx
    have h : g x ∈ Icc 0 1 := hs hx
    unfold g width at h
    unfold width
    constructor <;> est [h.1, h.2]
  change (pool R (zeta ⁻¹' (g ⁻¹' S))).toReal = _
  rw [measureReal_def, all, measureReal_def, ← ENNReal.toReal_mul, hc _ (hg hm), mul_assoc]
  refine congrArg (fun x => (c * x).toReal) ?_
  have e : volume (g ⁻¹' S ∩ ball 1 width) = volume (g ⁻¹' S) := by
    rw [Real.ball_eq_Ioo, measure_congr (ae_eq_set_inter .rfl Ioo_ae_eq_Icc),
      inter_eq_self_of_subset_left incl]
  have pos : 0 < 2 * width := mul_pos (by norm_num) width_pos
  rw [e]
  unfold g
  simp only [div_eq_mul_inv, sub_eq_add_neg]
  change volume ((· + -1) ⁻¹' ((· * _) ⁻¹' ((· + _) ⁻¹' S))) = _
  rw [measure_preimage_add_right, Real.volume_preimage_mul_right (inv_ne_zero pos.ne'),
    inv_inv, abs_of_pos pos, measure_preimage_add_right]

end Fair

/-- Estimate changes linear in the trimming margin, for the radius and
price formulas. -/
theorem bound_trim {F : ℝ → ℝ} (h : ContDiff ℝ 1 F) :
    ∃ C, 0 ≤ C ∧ ∀ r ∈ Ioo 0 width, |F r - F 0| ≤ C*r := by
  obtain ⟨K, hK⟩ := h.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_Icc 0 width) isCompact_Icc
  refine ⟨K, K.coe_nonneg, fun r hr => ?_⟩
  have := hK.dist_le_mul r (Ioo_subset_Icc_self hr) 0 (left_mem_Icc.mpr width_pos.le)
  rwa [Real.dist_eq, Real.dist_eq, sub_zero, abs_of_pos hr.1] at this

private theorem shell_volume (d : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ r ∈ Ioo 0 width,
      volume.real (patch d \ ball (gb d) (width-r)) ≤ C*r := by
  let F (r : ℝ) := (width-r) ^ Module.finrank ℝ (Gr d) * volume.real (ball (0 : Gr d) 1)
  have hc : ContDiff ℝ 1 F :=
    ((contDiff_const.sub contDiff_id).pow _).mul contDiff_const
  obtain ⟨C, hC, h⟩ := bound_trim hc
  refine ⟨C, hC, fun r hr => ?_⟩
  have vol {s : ℝ} (hs : s < width) : volume.real (ball (gb d) (width-s)) = F s := by
    have hp := sub_pos.mpr hs
    rw [measureReal_def, Measure.addHaar_ball_of_pos volume _ hp, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hp.le _)]
    rfl
  unfold patch
  have : volume.real (ball (gb d) width) = F 0 := by simpa only [sub_zero] using vol width_pos
  rw [measureReal_sdiff (ball_subset_ball (sub_le_self _ hr.1.le))
    isOpen_ball.measurableSet measure_ball_lt_top.ne, this, vol hr.2]
  exact (le_abs_self _).trans ((abs_sub_comm ..).le.trans (h r hr))

namespace Fair

variable {R : Gr d → ℝ} (f : Fair R)
include f

private theorem shell_mass :
    ∃ C, 0 ≤ C ∧ ∀ r ∈ Ioo 0 width,
      (pool R).real (ball (gb d) (width-r))ᶜ ≤ C*r := by
  obtain ⟨c, hc, h⟩ := f.pool_bound
  obtain ⟨K, hK, hv⟩ := shell_volume d
  refine ⟨c*K, mul_nonneg hc.le hK, fun r hr => ?_⟩
  let b := ball (gb d) (width-r)
  have hfin : volume (bᶜ ∩ patch d) ≠ ∞ :=
    (lt_of_le_of_lt (measure_mono inter_subset_right) measure_ball_lt_top).ne
  have le := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)
    (h _ isOpen_ball.measurableSet.compl)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le, inter_comm] at le
  rw [mul_assoc]
  exact le.trans (mul_le_mul_of_nonneg_left (hv _ hr) hc.le)

theorem loss :
    ∃ C, 0 ≤ C ∧ ∀ cuts : Finset ℝ, ∀ r ∈ Ioo 0 width,
      (pool R).real (zone d cuts r)ᶜ ≤ C*r*(1 + cuts.card) := by
  have := f.finite
  obtain ⟨B, hB, hs⟩ := f.shell_mass
  obtain ⟨c, hc⟩ := f.zeta_marginal
  let K := c.toReal * 2
  let C := max B K
  refine ⟨C, hB.trans (le_max_left ..), fun cuts r hr => ?_⟩
  let shell := (ball (gb d) (width-r))ᶜ
  let bad (t : ℝ) := zeta (d := d) ⁻¹' Icc (t-r) (t+r)
  have strip (t) : (pool R).real (bad t) ≤ C*r := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right B K) hr.1.le)
    unfold bad K
    rw [measureReal_def, hc _ measurableSet_Icc, ENNReal.toReal_mul, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    refine (measureReal_mono (μ := volume) inter_subset_left measure_Icc_lt_top.ne).trans ?_
    rw [Real.volume_real_Icc]
    exact max_le (by est) (by est [hr.1])
  have sub : (zone d cuts r)ᶜ ⊆ shell ∪ (⋃ t ∈ cuts, bad t) := by
    intro g hg
    by_cases h : dist g (gb d) < width-r
    · right
      have : ¬ ∀ t ∈ cuts, r < |g.zeta-t| := fun hn => hg ⟨h, hn⟩
      push Not at this
      obtain ⟨t, ht, hbad⟩ := this
      exact mem_biUnion ht (show g.zeta ∈ Icc _ _ by constructor <;> est [hbad])
    · left; exact h
  refine (measureReal_mono sub (measure_ne_top _ _)).trans ((measureReal_union_le ..).trans ?_)
  rw [mul_add, mul_one]
  refine add_le_add ((hs r hr).trans
    (mul_le_mul_of_nonneg_right (le_max_left ..) hr.1.le)) ?_
  refine (measureReal_biUnion_finset_le cuts bad).trans ?_
  exact (Finset.sum_le_card_nsmul _ _ _ (fun t _ => strip t)).trans
    (by rw [nsmul_eq_mul, mul_comm])

end Fair
end OAI.MathematicalPhysics.NewtonianGravity.One.Gr

/-!
## Track and core margins

Two radii for link trimming. Take them inverse polynomial in the index.
In particular:

* the resulting guard costs are cheap enough;
* errors tiny at the slack scale are negligible in comparison;
* there is room to get through from core to the next track.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Link
open Problem Filter Set MeasureTheory
open scoped ENNReal FastNormed FastBox FastVolume

variable {P : Problem}

inductive Layer
  | track
  | core

section
variable (q : P.Query)

/-- Amount by which radii are trimmed. -/
def trim : Layer → ℝ
  | .track => ((q.h : ℝ) ^ (80 : ℕ))⁻¹
  | .core => ((q.h : ℝ) ^ (60 : ℕ))⁻¹

def radius (p : Layer) := 1 - trim q p

def cuts : Layer → Finset ℝ
  | .track => q.cuts ∪ q.next.cuts
  | .core => q.cuts ∪ (q.next.cuts ∪ q.next.next.cuts) ∪
      {Gr.dyeCut (q.x.q q.next.i.toNat)}

def zone (p : Layer) : Set (Gr P.D.d) :=
  Gr.zone _ (cuts q p) (trim q p)

/-- Subordinate guard, also available at arrival. -/
def buoy := max q.a⁻¹ q.next.a⁻¹

def harbor : Set (Gr P.D.d) :=
  Gr.zone _ (cuts q .track) (buoy q)

theorem zone_open (p : Layer) : IsOpen (zone q p) := Gr.zone_open

theorem pier_cuts (s : Side) : (q.pier s).cuts ⊆ cuts q .track := by
  cases s
  · exact Finset.subset_union_left
  · exact Finset.subset_union_right

theorem track_cuts : cuts q .track ⊆ cuts q .core :=
  (Finset.union_subset_union (Finset.Subset.refl _)
    Finset.subset_union_left).trans Finset.subset_union_left

theorem next_cuts : cuts q.next .track ⊆ cuts q .core :=
  Finset.subset_union_right.trans Finset.subset_union_left

theorem buoy_pier (s : Side) : (q.pier s).a⁻¹ ≤ buoy q := by
  cases s
  · exact le_max_left ..
  · exact le_max_right ..

theorem buoy_node : q.a⁻¹ ≤ buoy q := le_max_left ..

theorem buoy_pos : 0 < buoy q := (inv_pos.mpr q.a_pos).trans_le (buoy_node q)

private theorem weak : q.L⁻¹ ≤ q.a⁻¹ :=
  inv_anti₀ q.a_pos (Real.rpow_le_self_of_one_le q.one_le_L (q.k.lo_le_one _))

variable {q} {g : Gr P.D.d}

theorem harbor_patch : harbor q ⊆ Gr.patch _ :=
  Gr.zone_patch (buoy_pos _).le

theorem harbor_rim : harbor q ⊆ Gr.rim _ :=
  harbor_patch.trans Gr.patch_rim

theorem harbor_buoy (hg : g ∈ harbor q) (s : Side) :
    Predict.Clear (q.pier s).cuts g.zeta (buoy q) :=
  Gr.zone_clear hg le_rfl (pier_cuts q s)

theorem harbor_clear (hg : g ∈ harbor q) (s : Side) :
    Predict.Clear (q.pier s).cuts g.zeta (q.pier s).a⁻¹ :=
  (harbor_buoy hg s).mono (buoy_pier q s)

theorem harbor_visible (hg : g ∈ harbor q) (s : Side) :
    |g.zeta| ≤ 10 ∧ Predict.Clear (q.pier s).cuts g.zeta (q.pier s).L⁻¹ := by
  obtain ⟨h₁, h₂⟩ : g.zeta ∈ Icc (1/2) 2 := (Gr.rim_box (harbor_rim hg)).2.2
  exact ⟨by est [h₁, h₂], (harbor_clear hg s).mono (weak _)⟩

theorem booking_near (hc : ∀ s, CutOK (q.pier s)) (hg : g ∈ harbor q)
    {ζ : ℝ} (hz : |g.zeta-ζ| < q.a⁻¹) :
    q.booking ζ = q.booking g.zeta := by
  unfold Query.booking
  congr 1
  funext s
  exact ((hc s).panel ((harbor_buoy hg s).cell_eq (hz.trans_le (buoy_node _)))).symm

theorem booking_fixed (hc : ∀ s, CutOK (q.pier s)) (hg : g ∈ harbor q) :
    ∀ᶠ ζ in nhds g.zeta, q.booking ζ = q.booking g.zeta :=
  (Metric.eventually_nhds_iff.mpr
    ⟨_, inv_pos.mpr q.a_pos, fun _ h => booking_near hc hg ((abs_sub_comm ..).trans_lt h)⟩)

end

/-- Atomic allowance to absorb tiny errors. -/
def coin (q : P.Query) := q.a⁻¹

theorem coin_pos (q : P.Query) : 0 < coin q := inv_pos.mpr q.a_pos

@[mk_iff border_iff]
structure Border (q : P.Query) : Prop where
  small : trim q .core < Gr.width
  order : trim q .track ≤ trim q .core
  arrival : coin q + buoy q ≤ trim q .track
  through : coin q + trim q.next .track ≤ trim q .core
  guard : q.next.gap ≤ trim q .core
  price : coin q ≤ q.priceError
  score : coin q ≤ q.next.gap

namespace Border

variable {q : P.Query} (h : Border q) {p : Layer}
include h

theorem above (p : Layer) : trim q .track ≤ trim q p := by
  cases p
  · exact le_rfl
  · exact h.order

theorem below (p : Layer) : trim q p ≤ trim q .core := by
  cases p
  · exact h.order
  · exact le_rfl

theorem fund (p : Layer) : coin q ≤ trim q p :=
  ((le_add_of_nonneg_right (buoy_pos q).le).trans h.arrival).trans (h.above p)

theorem trim_range (p : Layer) : trim q p ∈ Ioo 0 Gr.width :=
  ⟨(coin_pos q).trans_le (h.fund p), (h.below p).trans_lt h.small⟩

theorem radius_order : radius q p ≤ radius q .track :=
  sub_le_sub_left (h.above p) _

theorem radius_range (p : Layer) : radius q p ∈ Ioo 0 1 :=
  ⟨sub_pos.mpr ((h.trim_range p).2.trans (by unfold Gr.width; est)),
   sub_lt_self _ (h.trim_range p).1⟩

theorem forward : radius q .core + coin q ≤ radius q.next .track := by
  unfold radius; est [h.through]

theorem track : zone q p ⊆ zone q .track := by
  cases p
  · exact Subset.rfl
  · exact Gr.zone_mono (track_cuts q) h.order

variable {g g' : Gr P.D.d}

theorem move (hg : g ∈ zone q p) (he : dist g g' ≤ coin q) :
    g' ∈ harbor q :=
  Gr.zone_move (h.track hg) (Finset.Subset.refl _) ((add_le_add_left he _).trans h.arrival)

theorem sub : zone q p ⊆ harbor q :=
  fun _ hg => h.move hg ((dist_self _).le.trans (coin_pos q).le)

theorem move_core (hg : g ∈ zone q .core) (he : dist g g' ≤ coin q) :
    g' ∈ zone q.next .track :=
  Gr.zone_move hg (next_cuts q) ((add_le_add_left he _).trans h.through)

theorem quota (hg : g ∈ zone q .core) :
    q.next.gap ≤ |g.dye - q.x.q q.next.i.toNat| :=
  (h.guard.trans (hg.2 _ (Finset.mem_union_right _
    (Finset.mem_singleton_self _))).le).trans (Gr.dyeCut_gap _ g)

end Border

/-! ### Margins and cut costs by power counting -/

private theorem next_index (q : P.Query) :
    q.h ≤ q.next.h + 1 ∧ q.next.h ≤ q.h + 1 := by
  change q.x.c + q.i.natAbs ≤ q.x.c + (q.i+1).natAbs + 1 ∧
    q.x.c + (q.i+1).natAbs ≤ q.x.c + q.i.natAbs + 1
  omega

private theorem h_ratio :
    (fun q => (q.next.h : ℝ)) =Θ[P.queries] (fun q => (q.h : ℝ)) := by
  growth [P.tendsto_h, next_index (P := P)]

theorem borders : ∀ᶠ q in P.queries, Border q := by
  simp only [border_iff, Gr.width, trim, coin, buoy, Query.priceError, Query.gap]
  growth [P.sep_h_u.trans P.sep_u_a, P.tendsto_a, P.tendsto_h, P.a_regular.next,
    h_ratio (P := P)]

theorem pier_cuts_ok (hs : P.ScreenOK) : ∀ᶠ q in P.queries, ∀ s, CutOK (q.pier s) := by
  filter_upwards [hs.cuts, P.tendsto_next.eventually hs.cuts] with q aux aux'
  exact fun | .future => aux | .past => aux'

private theorem count (hs : P.ScreenOK) : ∀ᶠ q in P.queries, q.cuts.card ≤ q.h^4 := by
  filter_upwards [hs.cuts, P.above_h (fun o => P.l o.k)] with q h h'
  refine h.card.trans ?_
  rw [show (4:ℕ) = 2*2 from rfl, pow_mul]
  refine Nat.pow_le_pow_left ?_ _
  rw [sq]
  exact Nat.mul_le_mul_right _ (Nat.cast_le.mp h'.le)

private theorem count_cuts (hs : P.ScreenOK) (p : Layer) :
    ∀ᶠ q in P.queries, (cuts q p).card ≤ q.h^5 := by
  have small : ∀ᶠ q in P.queries, q.h^4 + (q.next.h^4 + q.next.next.h^4) + 1 ≤ q.h^5 := by
    growth [P.tendsto_h, h_ratio (P := P), h_ratio.1.comp_tendsto P.tendsto_next]
  filter_upwards [count hs, P.tendsto_next.eventually (count hs),
    P.tendsto_next.eventually (P.tendsto_next.eventually (count hs)), small] with q a b c h
  have merge {s t : Finset ℝ} {i j} (x : s.card ≤ i) (y : t.card ≤ j) :
      (s ∪ t).card ≤ i + j :=
    (Finset.card_union_le ..).trans (Nat.add_le_add x y)
  have sub : cuts q p ⊆ cuts q .core := by
    cases p
    · exact track_cuts q
    · exact Finset.Subset.refl _
  exact (Finset.card_le_card sub).trans
    ((merge (merge a (merge b c)) (Finset.card_singleton _).le).trans h)

theorem cuts_cost (hs : P.ScreenOK) (p : Layer) (C : ℝ) :
    ∀ᶠ q in P.queries,
      C * trim q p * (1 + (cuts q p).card) ≤ q.priceError / 2 := by
  have h := count_cuts hs p
  cases p <;> simp only [trim, Query.priceError] <;> growth [h, P.tendsto_h]

/-! ### Moving to scenarios

Throughout this folder estimates use the departure scale for an edge:
even when focusing on arrival, `q` generally refers to the departing query.
In particular we use notations A, W, L, T for q-values of a, w, L, t
as functions on scenarios.
-/

/-- A query varying in the prescribed scope. -/
structure Scene {α : Type} (l : Filter α) (q : α → P.Query) : Prop where
  query : Tendsto q l P.queries

variable {α : Type} {l : Filter α} {q : α → P.Query}
local notation "A" => fun i => Query.a (q i)
local notation "L" => fun i => Query.L (q i)
local notation "W" => fun i => Query.w (q i)

namespace Scene

variable (s : Scene l q)
include s

theorem border : ∀ᶠ i in l, Border (q i) :=
  s.query.eventually borders

theorem shift (j : ℤ) : Scene l (fun i => (q i).shift j) :=
  ⟨(P.tendsto_shift j).comp s.query⟩

theorem next : Scene l (fun i => (q i).next) := s.shift 1

theorem pier (e : Side) : Scene l (fun i => (q i).pier e) := by
  cases e
  · exact s
  · exact s.next

theorem big : Tendsto A l atTop := P.tendsto_a.comp s.query

theorem tiny_w : Tiny l A W := P.tiny_w.comp_tendsto s.query

theorem sep : Separated l A L := P.sep_a_L.comp_tendsto s.query

theorem spend {E : Type} [SeminormedAddCommGroup E] {f : α → E}
    (h : Tiny l A f) : ∀ᶠ i in l, ‖f i‖ < coin (q i) := by
  unfold coin
  growth [h, s.big]

private theorem sep_h : Separated l (fun i => ((q i).h : ℝ)) A :=
  (P.sep_h_u.trans P.sep_u_a).comp_tendsto s.query

theorem compare_shift {f : P.Query → ℝ} (h : Regular f) (j : ℤ) :
    ModBoth l A (fun i => f ((q i).shift j)) (fun i => f (q i)) :=
  ((h.shift j).symm.comp_tendsto s.query).scale s.sep_h.subscale

theorem compare_pier {f : P.Query → ℝ} (h : Regular f) (e : Side) :
    ModBoth l A (fun i => f ((q i).pier e)) (fun i => f (q i)) := by
  cases e
  · exact ModBoth.of_eventuallyEq (EventuallyEq.refl _ _)
  · exact s.compare_shift h 1

theorem shift_scale (j : ℤ) :
    Subscale l (fun i => ((q i).shift j).a) A ∧
    Subscale l A (fun i => ((q i).shift j).a) := by
  have cmp := (P.a_regular.shift j).comp_tendsto s.query
  constructor <;> growth [s.sep_h, cmp]

theorem pier_scale (e : Side) :
    Subscale l (fun i => ((q i).pier e).a) A ∧
    Subscale l A (fun i => ((q i).pier e).a) := by
  cases e
  · exact ⟨Moderate.self, Moderate.self⟩
  · exact s.shift_scale 1

end Scene

/-- During the short-scale group drift of a join, guard both bookings;
also control the change in time factor and dither. -/
structure Travel (q : P.Query) (g g' : Gr P.D.d) : Prop where
  dst : g' ∈ harbor q
  booking : q.booking g'.zeta = q.booking g.zeta
  delay : |g'.timeFactor - g.timeFactor| ≤ q.priceError
  dye : 4 * |g.dye - g'.dye| ≤ q.next.gap

theorem travel (hs : P.ScreenOK) (s : Scene l q) {p : Layer}
    {g g' : α → Gr P.D.d}
    (h : ∀ᶠ i in l, g i ∈ zone (q i) p)
    (he : Tiny l A (fun i => g' i - g i)) :
    ∀ᶠ i in l, Travel (q i) (g i) (g' i) := by
  obtain ⟨K, hk⟩ := Gr.lip_of_smooth (Gr.time_smooth (d := P.D.d))
  have small : ∀ᶠ i in l,
      dist (g' i) (g i) < coin (q i) ∧
      2000 * dist (g' i) (g i) ≤ coin (q i) ∧
      K * dist (g' i) (g i) ≤ coin (q i) := by
    simp_rw [dist_eq_norm, coin]
    growth [s.big, he]
  filter_upwards [small, h, s.border, s.query.eventually (pier_cuts_ok hs)]
    with i he h b hc
  have he' := (dist_comm ..).trans_lt he.1
  have src := b.sub h
  have dst := b.move h he'.le
  refine ⟨dst, booking_near hc src ((Gr.zeta_le_dist ..).trans_lt he'), ?_, ?_⟩
  · exact ((hk.dist_le_mul _ (harbor_rim dst) _ (harbor_rim src)).trans he.2.2).trans b.price
  · refine le_trans ?_ (he.2.1.trans b.score)
    est [Gr.dye_lip (g' i) (g i)]

/-- Universalize a result from scenarios. -/
theorem every {X : Type} {v f : P.Query → X → Prop}
    (h : ∀ {α : Type} {l : Filter α} {q : α → P.Query} {x : α → X},
      Scene l q → (∀ᶠ i in l, v (q i) (x i)) → ∀ᶠ i in l, f (q i) (x i)) :
    ∀ᶠ q in P.queries, ∀ x, v q x → f q x := by
  let a := {i : P.Query × X // v i.1 i.2}
  let q : a → P.Query := fun i => i.val.1
  let l := Filter.comap q P.queries
  obtain ⟨t, ht, ht'⟩ := h (l := l) (q := q) (x := fun i => i.val.2)
    ⟨tendsto_comap⟩ (Eventually.of_forall (fun i => i.property))
  exact (show ∀ᶠ q in P.queries, q ∈ t from ht).mono
    fun q hq x hx => ht' (a := ⟨(q, x), hx⟩) hq

end OAI.MathematicalPhysics.NewtonianGravity.One.Link
