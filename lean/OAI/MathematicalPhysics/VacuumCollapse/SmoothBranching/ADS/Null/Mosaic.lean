module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APIMosaic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APIGear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRootTiming
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRootPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrameNorm
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Construction of the spacetime partition

For the tie terms (ADS critical estimates, discussion of source
patches, “Quantization at the source”, display defining R').
Implements `MosaicOK`. Our shell radius (`Tile.R`) is that enlarged
radius R', up to bounded factors.

Rather than have the centers, charts, tie cutoff or radii themselves
depend continuously on duration, we make finitely many candidate
choices, each with a scalar factor depending continuously on duration.
Near the transition, the tie decision is constant on each tile (so as
a cutoff on the partition this naturally transitions smoothly in
spacetime).

* First use a partition in time at unit scale.
* Depending on the tag estimating `P`, set a lower bound on the shell radius.
* Near each marked event, partition in dyadic annuli down to this lower bound.
* Subdivide each shell into small patches using a fixed stencil.
* Assign charts; arrange these to agree around a given marked event.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Mosaic

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section

open RM Years
open scoped Real ContDiff

/-! ## Coordinates adapted to the shells -/

abbrev Plane := (ℝ × ℝ) × V 3 × ℝ

/-- On each unit pane these coordinates separate points and their size, on
the slightly enlarged northern hemisphere, measures distance to the
nearest marked event there. -/
def coord (p : ESU) : Plane :=
  ((Real.sin p.1, Real.sin p.1 * Real.cos p.1), S3.xyz p.2, 1 - S3.z p.2)

lemma norm_coord (p : ESU) :
    ‖coord p‖ = max |Real.sin p.1| (max ‖S3.xyz p.2‖ (1 - S3.z p.2)) := by
  have hz : S3.z p.2 ≤ 1 := by
    nlinarith only [S3.sq_xyz_add_sq_z p.2, sq_nonneg (S3.z p.2 - 1)]
  simp only [coord, Prod.norm_def, Real.norm_eq_abs, abs_mul,
    max_eq_left (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)),
    abs_of_nonneg (sub_nonneg.mpr hz)]

lemma width_le (p : ESU) : Leak.width p ≤ 2 * ‖coord p‖ := by
  rw [Leak.width, two_mul, norm_coord]
  exact add_le_add (le_max_left ..) ((le_max_left ..).trans (le_max_right ..))

lemma coord_bound {p : ESU} (hz : -1/4 ≤ S3.z p.2) :
    ‖coord p‖ ≤ 1.25 ∧ ‖coord p‖ ≤ 4 * Leak.width p := by
  have he := S3.sq_xyz_add_sq_z p.2
  have hr := rad_nonneg (S3.xyz p.2)
  have hr' : 1 - S3.z p.2 ≤ 2 * rad (S3.xyz p.2) := by
    apply le_of_sq_le_sq _ (by positivity)
    have hz' : 0 ≤ 1 - S3.z p.2 := by
      nlinarith only [he, sq_nonneg (S3.z p.2 - 1)]
    nlinarith only [he, hz, hz', mul_nonneg hz' (show 0 ≤ S3.z p.2 + 1/4 by linarith only [hz])]
  have hr'' : rad (S3.xyz p.2) ≤ 2 * ‖S3.xyz p.2‖ :=
    (rad_le _).trans (mul_le_mul_of_nonneg_right
      ((Real.sqrt_le_iff).mpr (by norm_num)) (norm_nonneg _))
  rw [norm_coord, Leak.width]
  constructor
  · refine max_le ((Real.abs_sin_le_one _).trans (by norm_num)) (max_le ?_ ?_)
    · apply (norm_le_rad _).trans
      apply le_of_sq_le_sq _ (by norm_num)
      linarith only [he, sq_nonneg (S3.z p.2)]
    · linarith only [hz]
  · have hs := abs_nonneg (Real.sin p.1)
    refine max_le ?_ (max_le ?_ ?_) <;> linarith only [hs, hr, hr', hr'']

section
variable [Request] [Design] [Moment]

lemma extend_period {α : Type} {f : ℝ → α} (h : Function.Periodic f (2*π)) :
    Function.Periodic f Yperiod := by
  rw [Yperiod, Yradius, mul_comm, ← nsmul_eq_mul]
  exact h.nsmul _

lemma coord_sep {p q : ESU} (h : arc p.1 q.1 ≤ 1.5) :
    cdist p q ≤ 6 * ‖coord p - coord q‖ := by
  let D := ‖coord p - coord q‖
  have hD : 0 ≤ D := norm_nonneg _
  have h' : ‖coord p - coord q‖ ≤ D := le_rfl
  simp only [coord, Prod.norm_def, Prod.fst_sub, Prod.snd_sub,
    Real.norm_eq_abs, max_le_iff] at h'
  obtain ⟨⟨hs, hc⟩, hx, hz⟩ := h'
  refine max_le ?_ ?_
  · have ha := Real.mul_abs_le_abs_sin (show |fold (p.1 - q.1)| ≤ π/2 from
        h.trans (by linarith only [Real.pi_gt_three]))
    rw [periodic_fold (extend_period Real.sin_periodic)] at ha
    have hb : |Real.sin (p.1 - q.1)| ≤ D * (1+1) + D := by
      rw [Real.sin_sub, show Real.sin p.1 * Real.cos q.1 - Real.cos p.1 * Real.sin q.1 =
        (Real.sin p.1 - Real.sin q.1) * (Real.cos p.1 + Real.cos q.1) -
          (Real.sin p.1 * Real.cos p.1 - Real.sin q.1 * Real.cos q.1) by ring]
      refine (abs_sub ..).trans (add_le_add ?_ hc)
      rw [abs_mul]
      exact mul_le_mul hs ((abs_add_le ..).trans (add_le_add
        (Real.abs_cos_le_one _) (Real.abs_cos_le_one _))) (abs_nonneg _) hD
    have hπ : 1/2 ≤ 2/π := (le_div_iff₀ Real.pi_pos).mpr
      (by linarith only [Real.pi_le_four])
    change |fold (p.1 - q.1)| ≤ 6 * D
    linarith only [(mul_le_mul_of_nonneg_right hπ (abs_nonneg _)).trans (ha.trans hb)]
  · apply le_trans _ (show D ≤ 6 * D by linarith only [hD])
    rw [Subtype.dist_eq, dist_eq_norm, pi_norm_le_iff_of_nonneg hD]
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [sub_sub_sub_cancel_left, abs_sub_comm (S3.z q.2)] at hz
      exact hz
    · exact ((norm_le_pi_norm (S3.xyz p.2 - S3.xyz q.2)) j).trans hx

end

/-! ## Assigning charts

Each point has a preferred stereographic patch. To get agreement
around marked events, freeze it on each cluster of points with
`‖coord‖ ≤ 0.002`. On that set, being within time-distance one is
an equivalence relation with classes of small diameter.
-/

def patch (p : ESU) : Patch :=
  ⟨⟨sph.side (SPatch.swap p.2)⟩, p.1⟩

lemma patch_spec [Period] {p q : ESU} (h : cdist q p ≤ 0.1) :
    (patch p).valid q ∧ ‖(patch p).focus q‖ ≤ 0.1 := by
  let b := sph.side (SPatch.swap p.2)
  let v := SPatch.swap q.2
  obtain ⟨ha, hd⟩ := max_le_iff.mp h
  have he : 0.9 ≤ sph.denom b v.1 := by
    have h1 : 1 ≤ sph.denom b (SPatch.swap p.2).1 := sph.denom_side _
    have h2 : |sph.denom b v.1 - sph.denom b (SPatch.swap p.2).1| ≤ 0.1 := by
      have hs : |sph.sign b| = 1 := by cases b <;> norm_num [sph.sign]
      rw [sph.denom, sph.denom, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, hs, one_mul]
      rw [Subtype.dist_eq, dist_eq_norm] at hd
      exact (norm_le_pi_norm _ 2).trans hd
    linarith only [h1, (abs_le.mp h2).1]
  have hp : 0 < sph.denom b v.1 := lt_of_lt_of_le (by norm_num) he
  refine ⟨hp.ne', (pi_norm_le_iff_of_nonneg (by norm_num)).mpr ?_⟩
  intro i
  rw [Patch.focus]
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [vecT_zero, Real.norm_eq_abs, abs_div]
    exact (div_le_div_of_nonneg_right ha (abs_nonneg _)).trans (by norm_num)
  · rw [vecT_succ, Real.norm_eq_abs]
    change |(16:ℝ)⁻¹ * ((sph.denom b v.1)⁻¹ * v.1 j.castSucc)| ≤ 0.1
    rw [abs_mul, abs_mul, abs_inv (sph.denom ..), abs_of_pos hp]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul
      (inv_anti₀ (by norm_num) he)
      ((norm_le_pi_norm ..).trans (sph.norm_le_one v)) (abs_nonneg _) (by norm_num))
      (abs_nonneg _)).trans (by norm_num)

section
variable [Request] [Design] [Moment]

def cluster (p q : ESU) : Prop :=
  ‖coord q‖ ≤ 0.002 ∧ arc q.1 p.1 ≤ 1

def chart (p : ESU) : Patch :=
  if ‖coord p‖ ≤ 0.002 then patch (Classical.epsilon (cluster p)) else patch p

lemma cluster_dist {p q : ESU} (hp : ‖coord p‖ ≤ 0.002) (h : cluster p q) :
    cdist p q ≤ 0.024 := by
  have ha : arc p.1 q.1 ≤ 1.5 := by
    rw [arc_comm]
    exact h.2.trans (by norm_num)
  refine (coord_sep ha).trans ?_
  linarith only [norm_sub_le (coord p) (coord q), hp, h.1]

lemma chart_spec (p x : ESU) (h : cdist x p ≤ 0.001) :
    (chart p).valid x ∧ ‖(chart p).focus x‖ ≤ 0.1 := by
  unfold chart
  split_ifs with hp
  · let q := Classical.epsilon (cluster p)
    have hq : cluster p q := Classical.epsilon_spec ⟨p, hp, by simp⟩
    obtain ⟨ha, hd⟩ := max_le_iff.mp h
    obtain ⟨hb, he⟩ := max_le_iff.mp (cluster_dist hp hq)
    exact patch_spec (max_le
      ((arc_triangle ..).trans ((add_le_add ha hb).trans (by norm_num)))
      ((dist_triangle ..).trans ((add_le_add hd he).trans (by norm_num))))
  · exact patch_spec (h.trans (by norm_num))

lemma cluster_move {p p' q : ESU} (hp : ‖coord p‖ ≤ 0.002) (ha : arc p.1 p'.1 ≤ 0.001)
    (h : cluster p q) : cluster p' q := by
  have hb := (max_le_iff.mp (cluster_dist hp h)).1
  rw [arc_comm] at hb
  exact ⟨h.1, (arc_triangle ..).trans ((add_le_add hb ha).trans (by norm_num))⟩

lemma chart_same {p p' : ESU} (hp : ‖coord p‖ ≤ 0.002) (hp' : ‖coord p'‖ ≤ 0.002)
    (h : cdist p p' ≤ 0.001) : chart p = chart p' := by
  have ha := (max_le_iff.mp h).1
  have he : cluster p = cluster p' := funext fun _ => propext
    ⟨cluster_move hp ha, cluster_move hp' (by rwa [arc_comm])⟩
  rw [chart, chart, ite_eq_left hp, ite_eq_left hp', he]

end

/-! ## Fixed stencil and basic shapes

A fixed smooth partition of unity into sets of small diameter on
the norm-ball of radius two. Applies to each shell after translating
the problem to our coordinates and dividing them by the radius.
-/

structure Stencil where
  n : ℕ
  φ : Fin n → Plane → ℝ
  smooth (i) : ContDiff ℝ ∞ (φ i)
  nonneg (i x) : 0 ≤ φ i x
  diam (i) {x y} : φ i x ≠ 0 → φ i y ≠ 0 → ‖x-y‖ ≤ 1e-7
  sum {x} : ‖x‖ ≤ 2 → ∑ i, φ i x = 1

lemma support_bound {c x : Plane} (b : ContDiffBump c) (h : b x ≠ 0) :
    dist x c ≤ b.rOut :=
  le_of_lt (show x ∈ Metric.ball c b.rOut from b.support_eq ▸ h)

lemma stencil_exists : Nonempty Stencil := by
  obtain ⟨s, -, hs, hc⟩ := (isCompact_closedBall (0 : Plane) 3).finite_cover_balls
    (show (0:ℝ) < 1e-8 by norm_num)
  let := hs.fintype
  let n := Fintype.card s
  let e : Fin n ≃ s := (Fintype.equivFin s).symm
  let a : ContDiffBump (0 : Plane) := ⟨2, 3, by norm_num, by norm_num⟩
  let b (i : Fin n) : ContDiffBump (e i).val := ⟨1e-8, 2e-8, by norm_num, by norm_num⟩
  let D (x : Plane) := (1 - a x) + ∑ i, b i x
  have hp (x) : 0 < D x := by
    by_cases ha : a x = 0
    · exact add_pos_of_pos_of_nonneg (by rw [ha, sub_zero]; exact zero_lt_one)
        (Finset.sum_nonneg fun i _ => (b i).nonneg)
    refine add_pos_of_nonneg_of_pos (sub_nonneg.mpr a.le_one)
      (Finset.sum_pos' (fun i _ => (b i).nonneg) ?_)
    obtain ⟨y, hy, hd⟩ := Set.mem_iUnion₂.mp (hc (show x ∈ Metric.closedBall 0 3
      from support_bound a ha))
    obtain ⟨i, hi⟩ := e.surjective ⟨y, hy⟩
    refine ⟨i, Finset.mem_univ _, ?_⟩
    rw [(b i).one_of_mem_closedBall]
    · exact zero_lt_one
    · change dist x (e i).val ≤ 1e-8
      rw [hi]
      exact le_of_lt hd
  refine ⟨n, fun i x => b i x / D x, ?_, fun i x => div_nonneg (b i).nonneg (hp x).le,
    ?_, ?_⟩
  · exact fun i => (b i).contDiff.div ((contDiff_const.sub a.contDiff).add
      (ContDiff.sum fun j _ => (b j).contDiff)) (fun x => (hp x).ne')
  · intro i x y hx hy
    rw [← dist_eq_norm]
    exact (dist_triangle_right ..).trans ((add_le_add
      (support_bound (b i) (div_ne_zero_iff.mp hx).1)
      (support_bound (b i) (div_ne_zero_iff.mp hy).1)).trans (by norm_num [b]))
  · intro x hx
    rw [← Finset.sum_div, div_eq_one_iff_eq (hp x).ne']
    dsimp only [D]
    rw [a.one_of_mem_closedBall (show dist x 0 ≤ 2 by rwa [dist_zero_right]),
        sub_self, zero_add]

def stencil : Stencil := Classical.choice stencil_exists

abbrev Spot := Fin stencil.n

def cap : ContDiffBump (0 : Plane) := ⟨1.25, 2, by norm_num, by norm_num⟩

def hollow (cut : Bool) (x : Plane) : ℝ :=
  cap x - if cut then cap ((2:ℝ) • x) else 0

def spot (cut : Bool) (j : Spot) (x : Plane) : ℝ :=
  hollow cut x * stencil.φ j x

lemma cap_one {x : Plane} (h : ‖x‖ ≤ 1.25) : cap x = 1 :=
  cap.one_of_mem_closedBall (show dist x 0 ≤ 1.25 by rwa [dist_zero_right])

lemma cap_support {x : Plane} (h : cap x ≠ 0) : ‖x‖ ≤ 2 :=
  (dist_zero_right x) ▸ support_bound _ h

lemma hollow_bounds (cut : Bool) (x : Plane) :
    0 ≤ hollow cut x ∧ hollow cut x ≤ cap x := by
  unfold hollow
  split
  · refine ⟨sub_nonneg.mpr ?_, sub_le_self _ cap.nonneg⟩
    by_cases h : cap ((2:ℝ) • x) = 0
    · rw [h]
      exact cap.nonneg
    · have hb := cap_support h
      rw [norm_smul, Real.norm_ofNat] at hb
      rw [cap_one (x := x) (by linarith only [hb])]
      exact cap.le_one
  · rw [sub_zero]
    exact ⟨cap.nonneg, le_rfl⟩

lemma hollow_support {cut : Bool} {x : Plane} (h : hollow cut x ≠ 0) :
    ‖x‖ ≤ 2 ∧ (cut → 0.5 ≤ ‖x‖) := by
  obtain ⟨h₁, h₂⟩ := hollow_bounds cut x
  refine ⟨cap_support (((lt_of_le_of_ne h₁ h.symm).trans_le h₂).ne'), ?_⟩
  intro hc
  by_contra! e
  apply h
  have hs : ‖(2:ℝ) • x‖ ≤ 1.25 := by
    rw [norm_smul, Real.norm_ofNat]
    linarith only [e]
  rw [hollow, ite_eq_left hc, cap_one hs, cap_one (by linarith only [e]), sub_self]

lemma sum_spot (cut : Bool) (x : Plane) : ∑ j, spot cut j x = hollow cut x := by
  simp only [spot, ← Finset.mul_sum]
  by_cases h : hollow cut x = 0
  · rw [h, zero_mul]
  · rw [stencil.sum (hollow_support h).1, mul_one]

lemma spot_nonneg (cut : Bool) (j : Spot) (x : Plane) : 0 ≤ spot cut j x :=
  mul_nonneg (hollow_bounds cut x).1 (stencil.nonneg ..)

lemma spot_le (cut : Bool) (j : Spot) (x : Plane) : spot cut j x ≤ 1 := by
  calc
    _ ≤ ∑ i, spot cut i x :=
      Finset.single_le_sum (fun _ _ => spot_nonneg ..) (Finset.mem_univ j)
    _ = _ := sum_spot ..
    _ ≤ _ := (hollow_bounds ..).2.trans cap.le_one

lemma smooth_spot (cut : Bool) (j : Spot) : ContDiff ℝ ∞ (spot cut j) := by
  refine ContDiff.mul (cap.contDiff.sub ?_) (stencil.smooth j)
  cases cut
  · exact contDiff_const
  · exact cap.contDiff.comp (show ContDiff ℝ ∞ (fun x : Plane => (2:ℝ) • x) from
      contDiff_id.const_smul (2:ℝ))

lemma compact_spot (cut : Bool) (j : Spot) : HasCompactSupport (spot cut j) := by
  refine .of_support_subset_isCompact (isCompact_closedBall 0 2) ?_
  intro x h
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (hollow_support (mul_ne_zero_iff.mp h).1).1

/-! ## Shells and weights -/

def half (p : ESU) : ℝ := Real.smoothTransition (0.5 + 2 * ESU.z p)

lemma half_sum (p : ESU) : half p + half (ESU.mirror p) = 1 := by
  have hx (x : ℝ) : Real.smoothTransition x + Real.smoothTransition (1-x) = 1 := by
    rw [Real.smoothTransition, Real.smoothTransition, sub_sub_cancel, add_comm _ (expNegInvGlue x),
      ← add_div, div_self (Real.smoothTransition.pos_denom x).ne']
  rw [half, half, ESU.z_mirror, show 0.5 + 2 * -ESU.z p = 1 - (0.5 + 2 * ESU.z p) by ring, hx]

lemma half_support {p : ESU} (h : half p ≠ 0) : -1/4 ≤ S3.z p.2 := by
  have := mt Real.smoothTransition.zero_of_nonpos h
  change -1/4 ≤ ESU.z p
  linarith only [this]

/-- Square of pane window times hemisphere cutoff times the rescaled stencil. -/
def bump [Period] (i : Pane) (cut : Bool) (j : Spot) (R : ℝ) (p : ESU) : ℝ :=
  tileFn i p.1 * half p * spot cut j (R⁻¹ • coord p)

lemma bump_bounds [PaneAPI] [Period] (i : Pane) (cut : Bool) (j : Spot) (R : ℝ) (p : ESU) :
    0 ≤ bump i cut j R p ∧ bump i cut j R p ≤ 1 := by
  have h₁ : tileFn i p.1 ≤ 1 := (Finset.single_le_sum
    (f := fun i => tileFn i p.1) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans
      (sum_tileFn p.1).le
  have h₂ : 0 ≤ half p := Real.smoothTransition.nonneg _
  exact ⟨mul_nonneg (mul_nonneg (sq_nonneg _) h₂) (spot_nonneg ..),
    (mul_le_of_le_one_left (spot_nonneg ..) ((mul_le_of_le_one_left h₂ h₁).trans (Real.smoothTransition.le_one _))).trans
      (spot_le ..)⟩

structure Shape [Period] (i : Pane) (cut : Bool) (R : ℝ) (p : ESU) : Prop where
  near : arc p.1 (mark i) ≤ 3/4
  coord : ‖coord p‖ ≤ 2 * R
  width : Leak.width p ≤ 4 * R
  annulus : cut → R ≤ 10 * Leak.width p
  pole : R ≤ 0.01 → 1/2 ≤ S3.z p.2

lemma shape [Period] {i : Pane} {cut : Bool} {j : Spot} {R : ℝ} (hR : 0 < R)
    {p : ESU} (h : bump i cut j R p ≠ 0) : Shape i cut R p := by
  simp only [bump, tileFn, spot, mul_ne_zero_iff] at h
  obtain ⟨⟨hw, hz⟩, ha, -⟩ := h
  obtain ⟨hd, hc⟩ := hollow_support ha
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hR).le] at hd hc
  have hd' : ‖coord p‖ ≤ 2 * R := (div_le_iff₀ hR).mp (by rwa [div_eq_inv_mul])
  refine ⟨?_, hd', ?_, ?_, ?_⟩
  · by_contra! he
    exact hw (by rw [window_zero he.le]; norm_num)
  · linarith only [width_le p, hd']
  · intro e
    have h' : 0.5 * R ≤ ‖coord p‖ := (le_div_iff₀ hR).mp (by rw [div_eq_inv_mul]; exact hc e)
    linarith only [(coord_bound (half_support hz)).2, h', hR]
  · intro e
    rw [norm_coord, max_le_iff, max_le_iff] at hd'
    linarith only [hd'.2.2, e]

lemma bump_support [Request] [Design] [Moment] {i : Pane} {cut : Bool} {j : Spot} {R : ℝ}
    (hR : 0 < R) {p q : ESU} (hp : bump i cut j R p ≠ 0) (hq : bump i cut j R q ≠ 0) :
    cdist p q ≤ 0.000001 * R := by
  have ha : arc p.1 q.1 ≤ 1.5 := by
    refine (arc_triangle _ (mark i) _).trans ?_
    rw [arc_comm _ q.1]
    exact (add_le_add (shape hR hp).near (shape hR hq).near).trans (by norm_num)
  simp only [bump, spot, mul_ne_zero_iff] at hp hq
  have hd := stencil.diam _ hp.2.2 hq.2.2
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hR).le,
    ← div_eq_inv_mul, div_le_iff₀ hR] at hd
  linarith only [hd, coord_sep ha, hR]

/-! ## Differential estimates

There is only one factor in a bump with high derivative cost, a
smooth function of the divided coordinates. The undivided ones
are smooth periodic, so in pointwise frame norm of each order the
divided ones still cost only the inverse radius. Then apply the
polynomial bound `comp_bound`.
-/

lemma coord_period (x : S3) : Function.Periodic (fun t => coord (t,x)) (2*π) := by
  intro t
  simp only [coord, Real.sin_add_two_pi, Real.cos_add_two_pi]

lemma bump_per [Request] [Design] [Moment] (i : Pane) (cut : Bool) (j : Spot) (R : ℝ) :
    Per (bump i cut j R) := by
  rintro ⟨t,x⟩
  have he : coord (t + Period.len,x) = _ := extend_period (coord_period x) t
  simp only [bump, ESU.shift, tileFn, he, window_periodic i t]
  rfl

lemma smooth_coord : Cm ESU ∞ coord := by
  have ht := ESU.cm_fst.postcomp (Real.contDiff_sin (n := ∞))
  exact (ht.prodMk (ht.mul (ESU.cm_fst.postcomp Real.contDiff_cos))).prodMk
    ((S3.cm_xyz.comp (cd_snd S3.reg)).prodMk (cm_const.sub ESU.cm_z))

lemma smooth_scaled (s : ℝ) : Cm ESU ∞ (fun p => s • coord p) :=
  smooth_coord.postcomp (contDiff_id.const_smul s)

lemma smooth_half : Cm ESU ∞ half :=
  (cm_const.add (cm_const.mul ESU.cm_z)).postcomp Real.smoothTransition.contDiff

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma lower {f : ESU → E} (hf : Cm ESU ∞ f) (k : ℕ) (p : ESU) : CmAt ESU k f p :=
  (hf p).of_le (WithTop.coe_le_coe.mpr le_top)

lemma eNorm_cyclic {f : ESU → E} (hf : Cm ESU ∞ f)
    (h : ∀ x, Function.Periodic (fun t => f (t,x)) (2*π)) (k : ℕ) :
    ∃ C ≥ 1, ∀ p, eNorm k f p ≤ C := by
  let S : Set ESU := Set.Icc (-π) (-(π) + 2*π) ×ˢ Set.univ
  have hc : IsCompact S := isCompact_Icc.prod isCompact_univ
  refine ⟨max 1 (eSup k f S), le_max_left .., ?_⟩
  rintro ⟨t,x⟩
  obtain ⟨z, hz⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos t (-π)
  have hp : (ESU.shift (z • (2*π)) (t,x)) ∈ S :=
    ⟨Set.Ico_subset_Icc_self hz.1, Set.mem_univ _⟩
  have hb := ESU.isDFrame.frNorm_le_frSup hc (fun p _ => lower hf k p) hp
  change eNorm k f _ ≤ _ at hb
  rw [← eNorm_shift, show (fun p => f (ESU.shift (z • (2*π)) p)) = f from
    funext (fun p => (h p.2).zsmul z p.1)] at hb
  exact hb.trans (le_max_right ..)

/-- Composition by a compactly supported smooth function. The degree
in the input frame norm bound is at most the order. -/
lemma comp_bound {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (k : ℕ) :
    ∃ C ≥ 0, ∀ f : ESU → E, Cm ESU ∞ f → ∀ p B, 1 ≤ B → eNorm k f p ≤ B →
      eNorm k (g ∘ f) p ≤ C * B ^ k := by
  induction k generalizing F with
  | zero =>
    obtain ⟨C, h⟩ := hc.exists_bound_of_continuous hg.continuous
    refine ⟨C, (norm_nonneg _).trans (h 0), fun f _ p B _ _ => ?_⟩
    rw [pow_zero, mul_one, eNorm, frNorm_zero]
    exact h _
  | succ k ih =>
    have hd : ContDiff ℝ ∞ (fderiv ℝ g) := (contDiff_infty_iff_fderiv.mp hg).2
    obtain ⟨C, h⟩ := hc.exists_bound_of_continuous hg.continuous
    obtain ⟨D, hD, he⟩ := ih hd (hc.fderiv ℝ)
    have hC := (norm_nonneg _).trans (h 0)
    refine ⟨max C (2^k * D), hC.trans (le_max_left ..),
      fun f hf p B hB hb => frNorm_succ_le_iff.mpr ⟨?_, ?_⟩⟩
    · exact (h _).trans ((le_mul_of_one_le_right hC (one_le_pow₀ hB)).trans
        (mul_le_mul_of_nonneg_right (le_max_left ..) (pow_nonneg (zero_le_one.trans hB) _)))
    intro i
    have h' := he f hf p B hB ((frNorm_mono (Nat.le_succ k)).trans hb)
    have hid : frD ESU ESU.frame i (g ∘ f) =
        fun x => (fderiv ℝ g ∘ f) x (Ederiv i f x) := by
      funext x
      exact frD_postcomp _ ((hf x).of_le (by simp)) (hg.differentiable (by simp) _) i
    rw [hid]
    refine (ESU.isDFrame.frNorm_clm_apply (lower (hf.postcomp hd) k p)
      (lower (hf.Ederiv i) k p)).trans ?_
    have h0 := zero_le_one.trans hB
    calc
      _ ≤ 2^k * (D * B^k) * B :=
        mul_le_mul (mul_le_mul_of_nonneg_left h' (by positivity))
          (frNorm_frD.trans hb) frNorm_nonneg (by positivity)
      _ = (2^k * D) * B^(k+1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)

end

lemma common_bound {ι : Type} [Finite ι] (C : ι → ℝ) : ∃ D, ∀ i, C i ≤ D := by
  obtain ⟨D, h⟩ := (Set.finite_range C).bddAbove
  exact ⟨D, fun i => h (Set.mem_range_self i)⟩

lemma mul_bound {f g : ESU → ℝ} (hf : Cm ESU ∞ f) (hg : Cm ESU ∞ g)
    {k : ℕ} {p : ESU} {A B : ℝ} (ha : eNorm k f p ≤ A) (hb : eNorm k g p ≤ B) :
    eNorm k (fun x => f x * g x) p ≤ 2^k * A * B :=
  (ESU.isDFrame.frNorm_mul (lower hf k p) (lower hg k p)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left ha (by positivity)) hb frNorm_nonneg
      (mul_nonneg (by positivity) (frNorm_nonneg.trans ha)))

section
variable [PaneAPI]

lemma smooth_window [Period] (i : Pane) : Cm ESU ∞ (fun x => window i x.1) :=
  ESU.cm_fst.postcomp (window_smooth _)

lemma smooth_tileFn [Period] (i : Pane) : Cm ESU ∞ (fun x => tileFn i x.1) := by
  simp only [tileFn, sq]
  exact (smooth_window i).mul (smooth_window i)

lemma window_bound (k : ℕ) : ∃ C, ∀ [Period] (i : Pane) p,
    eNorm k (fun x => window i x.1) p ≤ C := by
  choose B h using window_est
  obtain ⟨C, hC⟩ := common_bound (fun l : Fin (k+1) => B l)
  refine ⟨C, ?_⟩
  rintro _ i ⟨t, x⟩
  refine (ESU.isCylFrame.frNorm_le_iff_slice (lower (smooth_window i) k _)).mpr ?_
  intro l hl
  have he : (fun y => Ederivs (List.replicate l 0) (fun p => window i p.1) (t,y)) =
      fun _ => iteratedDeriv l (window i) t :=
    funext fun _ => Ederivs_time l (lower (smooth_window i) l _)
  change qNorm (k-l) (fun y => Ederivs (List.replicate l 0)
    (fun p => window i p.1) (t,y)) x ≤ C
  rw [he, qNorm, frNorm_const]
  exact (h l i t).trans (hC ⟨l, Nat.lt_succ_of_le hl⟩)

lemma coarse_bound (k : ℕ) : ∃ C, ∀ [Period] (i : Pane) p,
    eNorm k (fun x => tileFn i x.1 * half x) p ≤ C := by
  obtain ⟨A, ha⟩ := window_bound k
  obtain ⟨B, -, hb⟩ := eNorm_cyclic smooth_half (fun _ _ => rfl) k
  refine ⟨2^k * (2^k * A * A) * B, ?_⟩
  intro _ i p
  refine mul_bound (smooth_tileFn i) smooth_half ?_ (hb p)
  simp only [tileFn, sq]
  exact mul_bound (smooth_window i) (smooth_window i) (ha i p) (ha i p)

lemma bump_smooth [Period] (i : Pane) (cut : Bool) (j : Spot) (R : ℝ) :
    Cm ESU ∞ (bump i cut j R) :=
  ((smooth_tileFn i).mul smooth_half).mul ((smooth_scaled _).postcomp (smooth_spot cut j))

lemma bump_bound (w : List (Fin 4)) : ∃ C : ℝ, ∀ [Period] (i : Pane)
    (cut : Bool) (j : Spot) {R : ℝ}, 0 < R → R ≤ 1 →
      ∀ p, |R ^ w.length * Ederivs w (bump i cut j R) p| ≤ C := by
  let k := w.length
  obtain ⟨A, ha⟩ := coarse_bound k
  obtain ⟨B, hB, hb⟩ := eNorm_cyclic smooth_coord coord_period k
  choose C _ hc using fun cut j => comp_bound (smooth_spot cut j) (compact_spot cut j) k
  obtain ⟨D, hd⟩ := common_bound fun s : Bool × Spot => C s.1 s.2
  refine ⟨2^k * A * D * B^k, ?_⟩
  intro _ i cut j R hR hR' p
  have hs : eNorm k (fun x => R⁻¹ • coord x) p ≤ R⁻¹ * B := by
    rw [eNorm, ESU.isDFrame.frNorm_const_smul (lower smooth_coord k p),
      Real.norm_of_nonneg (inv_pos.mpr hR).le]
    exact mul_le_mul_of_nonneg_left (hb p) (by positivity)
  have hm : 1 ≤ R⁻¹ * B := one_le_mul_of_one_le_of_one_le
    ((one_le_inv₀ hR).mpr hR') hB
  have hf := (hc cut j _ (smooth_scaled R⁻¹) p _ hm hs).trans
    (mul_le_mul_of_nonneg_right (hd (cut,j)) (pow_nonneg (zero_le_one.trans hm) _))
  have hg : eNorm k (bump i cut j R) p ≤ 2^k * A * (D * (R⁻¹ * B)^k) :=
    mul_bound ((smooth_tileFn i).mul smooth_half)
      ((smooth_scaled _).postcomp (smooth_spot _ _)) (ha i p) hf
  rw [abs_mul, abs_of_pos (pow_pos hR _)]
  calc
    _ ≤ R^k * (2^k * A * (D * (R⁻¹ * B)^k)) := mul_le_mul_of_nonneg_left
      ((norm_frDs_le_frNorm (is := w) le_rfl).trans hg) (by positivity)
    _ = 2^k * A * D * (R * (R⁻¹ * B))^k := by rw [mul_pow R]; ring
    _ = _ := by rw [mul_inv_cancel_left₀ hR.ne']

end

/-! ## Numerical parameters

At each pane we continuously select a gear estimating `P`; holding
the gear fixed, we partition into dyadic shells. Both the gear index
and the radial index can be taken less than `levels`. -/

open Ultra
open scoped Years.TimePrice

section
open scoped Ultra.Auction
variable [Request] [Design]

section
variable [Moment]

def lo := m ^ (-gam/2)
def hi := m ^ (-1.5 : ℝ)
def levels := ⌈d ^ (-0.1 : ℝ)⌉₊

structure Wide : Prop where
  loHi : lo ≤ hi
  large : N ≤ lo
  largeN : 1 ≤ N
  span : hi < 2 ^ levels
  count : (levels : ℝ) * levels * stencil.n ≤ d⁻¹ / 16
  far : 1 ≤ d ^ (-4 : ℝ)

structure Ready [Tempo] [Horizon] : Prop where
  loP (t : ℝ) : lo ≤ P t
  hiP (t : ℝ) : P t ≤ hi
  large (t : ℝ) : 2 ≤ P t
  drift (s t : ℝ) : arc s t ≤ 3/4 → P s ≤ 2 * P t

end

attribute [local price_def] lo hi levels

lemma wide [Scene] : Ev Wide := by
  have h := Ev.of_forall Wide.mk
  simp only [ev_imp] at h
  apply h
  · price []
  · price []
  · price []
  · have aux : Real.log m ≺ d ^ (-0.1 : ℝ) := by price []
    price [aux]
  · price []
  · price []

lemma ready [Scene] [Pace] [Timing] [Span] [GoodSpan] : Ev Ready := by
  have h := Ev.of_forall Ready.mk
  simp only [ev_imp] at h
  apply h
  · exact ev_forall.mpr fun t => by price [Timing.P_lower t]
  · exact ev_forall.mpr fun t => by price [Timing.P_upper t]
  · exact ev_forall.mpr fun t => by price [Timing.P_lower t]
  · refine ev_forall.mpr fun s => ev_forall.mpr fun t => ev_imp.mpr fun ha => ?_
    exact (Timing.drift s t ((ha.and wide).mono fun h =>
      h.1.trans ((by norm_num : (3:ℝ)/4 ≤ 1).trans h.2.far))).left

end

/-! ## The two dyadic subdivisions -/

/-- Radius. -/
def r (n : ℕ) : ℝ := ((2:ℝ)^n)⁻¹

def cut (F : ℝ) (n : ℕ) : Bool := decide (F ≤ r (n+1))

lemma r_pos (n) : 0 < r n :=
  inv_pos.mpr (pow_pos zero_lt_two _)

lemma r_le (n) : r n ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)

lemma r_step (n) : r n = 2 * r (n+1) := by
  rw [r, r, pow_succ, mul_inv_rev, ← mul_assoc,
    mul_inv_cancel₀ (by norm_num : (2:ℝ) ≠ 0), one_mul]

lemma shell_sum [Period] (i : Pane) {F : ℝ} {l : ℕ} (h : F ≤ 1)
    (hlt : r l < F) (p : ESU) :
    ∑ n ∈ Finset.range l, ∑ j : Spot,
        (if F ≤ r n then bump i (cut F n) j (r n) p else 0)
      = tileFn i p.1 * half p := by
  let A := tileFn i p.1 * half p
  let f (n) := if F ≤ r n then A * cap ((r n)⁻¹ • coord p) else 0
  have step (n) : ∑ j : Spot, (if F ≤ r n then bump i (cut F n) j (r n) p else 0)
      = f n - f (n+1) := by
    by_cases he : F ≤ r n
    · simp only [f, ite_eq_left he, bump, ← Finset.mul_sum, sum_spot, hollow, cut,
        decide_eq_true_eq, mul_sub]
      have hid : (2:ℝ) * (r n)⁻¹ = (r (n+1))⁻¹ := by
        simp only [r, inv_inv, pow_succ']
      rw [smul_smul, hid]
      split
      · rfl
      · rw [mul_zero]
    · have he' : ¬ F ≤ r (n+1) := fun h' =>
        he (h'.trans (by rw [r_step n]; linarith only [r_pos (n+1)]))
      simp only [f, ite_eq_right he, ite_eq_right he', sub_self, Finset.sum_const_zero]
  simp_rw [step]
  have he : r 0 = 1 := by rw [r, pow_zero, inv_one]
  rw [Finset.sum_range_sub']
  simp only [f, ite_eq_right hlt.not_ge, he, ite_eq_left h, inv_one, one_smul, sub_zero, A]
  by_cases hz : half p = 0
  · rw [hz, mul_zero, zero_mul]
  · rw [cap_one (coord_bound (half_support hz)).1, mul_one]

/-- Test whether `x` exceeds threshold `2^n`, with transition width 1. -/
def gate (n : ℕ) (x : ℝ) : ℝ := max 0 (min 1 (x - 2^n))

lemma gate_bounds (n : ℕ) (x : ℝ) :
    0 ≤ gate n x - gate (n+1) x ∧ gate n x - gate (n+1) x ≤ 1 := by
  have h : gate n x ≤ 1 := max_le zero_le_one (min_le_left ..)
  exact ⟨sub_nonneg.mpr (max_le_max le_rfl (min_le_min le_rfl
    (sub_le_sub_left (pow_le_pow_right₀ one_le_two (Nat.le_succ n)) _))),
    (sub_le_self _ (le_max_left ..)).trans h⟩

lemma gate_zero {n : ℕ} {x : ℝ} (h : x ≤ 2^n) : gate n x = 0 :=
  max_eq_left ((min_le_right ..).trans (sub_nonpos.mpr h))

lemma gate_one {n : ℕ} {x : ℝ} (h : 2^n + 1 ≤ x) : gate n x = 1 := by
  rw [gate, min_eq_left (by linarith only [h]), max_eq_right zero_le_one]

lemma gate_supp {n : ℕ} {x : ℝ} (h : gate n x - gate (n+1) x ≠ 0) :
    2^n ≤ x ∧ x ≤ 3 * 2^n := by
  have hp : (1:ℝ) ≤ 2^n := one_le_pow₀ one_le_two
  constructor
  · by_contra! e
    exact h (by rw [gate_zero e.le, gate_zero (by rw [pow_succ]; linarith only [e, hp]), sub_self])
  · by_contra! e
    exact h (by rw [gate_one (by linarith only [e, hp]),
      gate_one (by rw [pow_succ]; linarith only [e, hp]), sub_self])

variable [Request] [Design]

section
variable [Moment]

def gear (n : ℕ) := max lo (min hi (2^n))

def floorAt (k : ℝ) (n : ℕ) := floorRadius (gear n) k

lemma Wide.gear_bounds (w : Wide) (n : ℕ) : lo ≤ gear n ∧ gear n ≤ hi :=
  ⟨le_max_left .., max_le w.loHi (min_le_left ..)⟩

lemma Wide.floor_bounds (w : Wide) (k : ℝ) (n : ℕ) :
    floorAt k n ≤ 1 ∧ r levels < floorAt k n := by
  have hl := w.large.trans (w.gear_bounds n).1
  have hp := zero_lt_one.trans_le (w.largeN.trans hl)
  refine ⟨max_le ((div_le_one hp).mpr hl) (min_le_left ..), ?_⟩
  calc
    r levels < (gear n)⁻¹ := (inv_lt_inv₀ (by positivity) hp).mpr
      ((w.gear_bounds n).2.trans_lt w.span)
    _ ≤ N / gear n := by
      rw [div_eq_mul_inv]
      exact le_mul_of_one_le_left (inv_nonneg.mpr hp.le) w.largeN
    _ ≤ _ := le_max_left ..

variable [Tempo]

def factor (i : Pane) (n : ℕ) (s : ℝ) : ℝ :=
  gate n (along P (s, mark i)) - gate (n+1) (along P (s, mark i))

lemma factor_cont (i : Pane) (n : ℕ) : Continuous (factor i n) := by
  have he : Continuous (fun s => along slow (s, mark i)) := by
    simp only [along, slow, slowLine]
    exact continuous_const.mul (Ramp.step_smooth.continuous.comp
      (((continuous_id.add continuous_const).sub continuous_const).div_const _))
  have hp : Continuous (fun s => along P (s, mark i)) :=
    continuous_const.mul (Real.continuous_exp.comp ((continuous_const.mul continuous_id).sub he))
  have hg (j) : Continuous (fun s => gate j (along P (s, mark i))) :=
    continuous_const.max (continuous_const.min (hp.sub continuous_const))
  exact (hg _).sub (hg _)

variable [Horizon]

lemma Ready.gear_active (h : Ready) {i : Pane} {n : ℕ} {t : ℝ}
    (ha : arc t (mark i) ≤ 3/4) (hne : factor i n tT ≠ 0) :
    P t / 8 ≤ gear n ∧ gear n ≤ 8 * P t := by
  obtain ⟨h₁, h₂⟩ := gate_supp (x := P (mark i)) hne
  have hg : gear n = max lo (2^n) := by
    rw [gear, min_eq_right (h₁.trans (h.hiP _))]
  have h₃ : 2^n ≤ gear n := hg ▸ le_max_right ..
  have h₄ : gear n ≤ P (mark i) := hg ▸ max_le (h.loP _) h₁
  constructor
  · linarith only [h₃, h₂, h.drift _ _ ha, P_pos t]
  · rw [arc_comm] at ha
    linarith only [h₄, h.drift _ _ ha, P_pos t]

lemma Ready.factor_sum (h : Ready) (w : Wide) (i : Pane) :
    ∑ n ∈ Finset.range levels, factor i n tT = 1 := by
  change ∑ n ∈ Finset.range levels, (gate n (P (mark i)) - gate (n+1) (P (mark i))) = 1
  rw [Finset.sum_range_sub' (fun n => gate n (P (mark i))),
    gate_zero ((h.hiP _).trans w.span.le), sub_zero]
  exact gate_one (le_trans (by norm_num) (h.large _))

end

/-! ## Enumerating the tiles -/

section
variable [Moment]

abbrev Code := Pane × ℕ × ℕ × Spot

open scoped Finset

def box (s : Finset Pane) : Finset Code :=
  s ×ˢ (Finset.range levels ×ˢ (Finset.range levels ×ˢ Finset.univ))

lemma card_box (s : Finset Pane) :
    (#(box s) : ℝ) = #s * (levels * levels * (stencil.n : ℝ)) := by
  simp only [box, Finset.card_product, Finset.card_range, Finset.card_univ,
    Spot, Fintype.card_fin, Nat.cast_mul, mul_assoc]

/-- Code coordinates are pane, gear index, radius index, and stencil index. -/
def shapeFn (k : ℝ) : Code → ESU → ℝ
  | (i,n,l,j) => bump i (cut (floorAt k n) l) j (r l)

def Live (k : ℝ) (c : Code) : Prop :=
  floorAt k c.2.1 ≤ r c.2.2.1 ∧ ∃ p, shapeFn k c p ≠ 0

variable [Tempo]

def tile (k : ℝ) (c : Code) : Tile :=
  let x := Classical.epsilon (fun p => shapeFn k c p ≠ 0)
  { center := x
    chart := chart x
    R := r c.2.2.1
    G := gear c.2.1
    bump := shapeFn k c
    factor := factor c.1 c.2.1
    serial := Encodable.encode c }

lemma tile_injective (k : ℝ) : Function.Injective (tile k) :=
  fun _ _ h => Encodable.encode_injective (congrArg Tile.serial h)

open Classical in
public def pieces (k : ℝ) : Finset Tile :=
  ((box Finset.univ).filter (Live k)).image (tile k)

lemma decode {k : ℝ} {e : Tile} (h : e ∈ pieces k) :
    ∃ c ∈ box Finset.univ, Live k c ∧ tile k c = e := by
  classical
  obtain ⟨c, hc, he⟩ := Finset.mem_image.mp h
  obtain ⟨hc₁, hc₂⟩ := Finset.mem_filter.mp hc
  exact ⟨c, hc₁, hc₂, he⟩

lemma Live.hit {k : ℝ} {c : Code} (h : Live k c) :
    shapeFn k c (tile k c).center ≠ 0 :=
  Classical.epsilon_spec h.2

lemma Live.shape {k : ℝ} {c : Code} (h : Live k c) :
    Shape c.1 (cut (floorAt k c.2.1) c.2.2.1) (tile k c).R (tile k c).center :=
  Mosaic.shape (j := c.2.2.2) (r_pos _) h.hit

lemma Wide.shape [PaneAPI] (w : Wide) {k : ℝ} {e : Tile} (h : e ∈ pieces k) :
    e.Shape k ∧ Cm ESU ∞ e.bump := by
  obtain ⟨c, -, hc, rfl⟩ := decode h
  obtain ⟨hl, hr⟩ := w.gear_bounds c.2.1
  have hs := hc.shape
  refine ⟨⟨hl, hr, r_pos _, r_le _, hc.1, hs.width, ?_, chart_spec _, hs.pole,
    bump_per _ _ _ _, bump_bounds _ _ _ _, ?_, factor_cont _ _, fun _ => gate_bounds ..⟩,
    bump_smooth _ _ _ _⟩
  · by_cases hd : floorAt k c.2.1 ≤ r (c.2.2.1+1)
    · exact .inr (hs.annulus (decide_eq_true hd))
    · left
      change r c.2.2.1 ≤ 4 * floorAt k c.2.1
      rw [r_step]
      linarith only [hd, r_pos (c.2.2.1+1)]
  · intro x hx
    exact bump_support (r_pos _) hx hc.hit

lemma chart_pieces {k k' : ℝ} {e e' : Tile}
    (h : e ∈ pieces k) (h' : e' ∈ pieces k')
    (he : e.R ≤ 0.001) (he' : e'.R ≤ 0.001) (hd : cdist e.center e'.center ≤ 0.001) :
    e.chart = e'.chart := by
  obtain ⟨c, -, hc, rfl⟩ := decode h
  obtain ⟨c', -, hc', rfl⟩ := decode h'
  change chart (tile k c).center = chart (tile k' c').center
  refine chart_same ?_ ?_ hd
  · linarith only [hc.shape.coord, he]
  · linarith only [hc'.shape.coord, he']

lemma Wide.count_subset (w : Wide) {k : ℝ} {s : Finset Pane} {t : Finset Tile}
    (h : t ⊆ pieces k)
    (hs : ∀ c, Live k c → tile k c ∈ t → c.1 ∈ s) :
    (#t : ℝ) ≤ #s * (d⁻¹ / 16) := by
  classical
  have ht : t ⊆ (box s).image (tile k) := by
    intro e he
    obtain ⟨c, hc, hl, rfl⟩ := decode (h he)
    exact Finset.mem_image.mpr ⟨c,
      Finset.mem_product.mpr ⟨hs c hl he, (Finset.mem_product.mp hc).2⟩, rfl⟩
  have hd := (Finset.card_le_card ht).trans Finset.card_image_le
  refine (Nat.cast_le (α := ℝ) |>.mpr hd).trans ?_
  rw [card_box]
  exact mul_le_mul_of_nonneg_left w.count (by positivity)

lemma Wide.count_global (w : Wide) (k : ℝ) :
    (#(pieces k) : ℝ) ≤ Yperiod * d⁻¹ := by
  have h := w.count_subset (k := k) (t := pieces k) (Finset.Subset.refl _)
    (fun _ _ _ => Finset.mem_univ _)
  refine h.trans ?_
  rw [Finset.card_univ, Fintype.card_fin, ← mul_div_assoc, ← div_mul_eq_mul_div]
  refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr d_pos.le)
  have hc : (paneCount : ℝ) < Period.len + 1 :=
    Nat.ceil_lt_add_one Period.len_pos.le
  rw [← len_eq]
  linarith only [hc, four_le_len]

lemma Wide.count_local [PaneAPI] (w : Wide) (k t : ℝ) :
    (#((pieces k).filter fun e => arc e.center.1 t ≤ d ^ (-4 : ℝ)) : ℝ) ≤ d ^ (-5 : ℝ) := by
  let A := d ^ (-4 : ℝ)
  let s : Finset Pane := {i | arc t (mark i) ≤ A + 1}
  have ha : 1 ≤ A := w.far
  have hs : (#s : ℝ) ≤ 4 * (A+1) + 1 :=
    mark_count t (by linarith only [ha])
  refine (w.count_subset (s := s) (Finset.filter_subset ..) ?_).trans ?_
  · intro c hc he
    have h := (Finset.mem_filter.mp he).2
    rw [arc_comm] at h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (arc_triangle ..).trans (add_le_add h (hc.shape.near.trans (by norm_num)))⟩
  · rw [← mul_div_assoc, ← div_mul_eq_mul_div,
      show (-5:ℝ) = -4 + -1 by norm_num, Real.rpow_add d_pos,
      Real.rpow_neg_one]
    refine mul_le_mul_of_nonneg_right (show (#s : ℝ) / 16 ≤ A by linarith only [ha, hs])
      (inv_nonneg.mpr d_pos.le)

variable [Horizon]

lemma Ready.tag (h : Ready) {k : ℝ} {e : Tile} (he : e ∈ pieces k)
    (hne : e.factor tT ≠ 0) :
    P e.center.1 / 8 ≤ e.G ∧ e.G ≤ 8 * P e.center.1 := by
  obtain ⟨c, -, hc, rfl⟩ := decode he
  exact h.gear_active hc.shape.near hne

lemma sum_expand (k : ℝ) (p : ESU) :
    ∑ e ∈ pieces k, e.weight p =
      ∑ i : Pane, ∑ n ∈ Finset.range levels,
        factor i n tT * ∑ l ∈ Finset.range levels, ∑ j : Spot,
          (if floorAt k n ≤ r l then shapeFn k (i,n,l,j) p else 0) := by
  classical
  rw [pieces, Finset.sum_image (tile_injective k).injOn, Finset.sum_filter]
  simp only [box, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split
  next h =>
    rw [ite_eq_left h.1]
    rfl
  next h =>
    split
    next he =>
      have hz : shapeFn k (i,n,l,j) p = 0 :=
        not_ne_iff.mp fun h' => h ⟨he, p, h'⟩
      rw [hz, mul_zero]
    · rw [mul_zero]

lemma Ready.sum [PaneAPI] (h : Ready) (w : Wide) (k : ℝ) (p : ESU) :
    ∑ e ∈ pieces k, e.weight p = half p := by
  have hs (i : Pane) (n : ℕ) :=
    shell_sum i (w.floor_bounds k n).1 (w.floor_bounds k n).2 p
  rw [sum_expand]
  simp only [shapeFn, hs, ← Finset.sum_mul, h.factor_sum w, one_mul, sum_tileFn]

end

/-! ## Assembly -/

variable [Scene] [Pace]

@[instance_reducible, expose] public def make : Mosaic :=
  ⟨pieces⟩

attribute [local instance] make

public theorem make_StrongGear [Timing] : StrongGear where
  bounds := ready.mono fun h _ _ _ => h.tag

public theorem make_OK [Timing] [PaneAPI] : MosaicOK where
  shape := wide.mono fun w _ _ _ => w.shape
  bump {k e} _ he w x := by
    obtain ⟨C, hC⟩ := bump_bound w
    refine bound_one_iff.mpr ⟨C, he.mono fun h => ?_⟩
    obtain ⟨c, -, -, he'⟩ := decode h
    rw [← he']
    exact hC _ _ _ (r_pos _) (r_le _) _
  count := wide.mono fun w k _ => w.count_global k
  local_count := wide.mono fun w k _ => w.count_local k
  gear {_ _ k e} _ he hne := by
    have h : Ev (P e.center.1 / 8 ≤ e.G ∧ e.G ≤ 8 * P e.center.1) :=
      ((ready.and he).and hne).mono fun h => h.1.1.tag h.1.2 h.2
    price [h]
  chart := .of_forall (fun _ _ _ _ _ he _ he' => chart_pieces he he')
  partition := (ready.and wide).mono fun h k _ x => by
    change ∑ e ∈ pieces k, _ = 1
    rw [Finset.sum_add_distrib, h.1.sum h.2, h.1.sum h.2, half_sum]

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Null.Mosaic.make
  SmoothBranching.ADS.Null.Mosaic.make_StrongGear
  SmoothBranching.ADS.Null.Mosaic.make_OK

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Mosaic
