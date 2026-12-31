module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APIWeight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APISlotsCuts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.PastSoftCapsGeoStageDuo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Geo.Pump
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Ray.ShortAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Mark
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIKitSizeAPI

/-!
# The band weight in the ray net

Conversion factor `covSize` on signed cones, and the weight of one
band pair of the density. We use it also in the potential symbol.

The weight has size and Lipschitz constant O(p) in phase space
with momenta scaled by p. It is also C¹ on ray segments, with the
same bound. These properties need no losses. For clarity the bounds
are proved for real variables.

Compare ADS Xray.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Diag

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix RealArith

open Ultra RM Years Action Front WGeo Matrix _root_.Filter
open scoped Matrix.Norms.Elementwise Topology _root_.ContDiff ComplexConjugate
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

sb_fix_matrix

open WGeo.Ray _root_.Set

/-! ## Conversion factor -/

theorem rad_dir_eq (s : Sense) (ξ : V 3) :
    rad ξ • (direction s ξ).val = s.val • ξ := by
  have h := sph.rad_smul_incl_toSph (s.val • ξ)
  rwa [rad_smul, Sense.abs_val, one_mul] at h

theorem direction_smul (s : Sense) {r : ℝ} (hr : 0 < r) (ξ : V 3) :
    direction s (r • ξ) = direction s ξ := by
  rw [direction, smul_comm s.val, sph.toSph_smul hr]
  rfl

theorem factor [StagePt] (y : ESU) (s : Sense) (ξ : V 3) :
    rad (rootCov (solderMetric (bothSolder pump y)) s ξ) =
    covSize y (direction s ξ) * rad ξ := by
  rw [covSize, mul_comm, ← abs_of_nonneg (rad_nonneg ξ), ← rad_smul,
    ← rootCov_smul _ _ (rad_nonneg _), rad_dir_eq]
  cases s with
  | pos => rw [show Sense.pos.val = 1 from rfl, one_smul]
  | neg =>
    change _ = rad (rootCov _ (-Sense.neg) ((-1 : ℝ) • ξ))
    rw [neg_one_smul, rootCov_neg, rad_neg]

private theorem cov_ne (G : Mat 4 4) (s : Sense) {u : V 3} (hu : u ≠ 0) : rootCov G s u ≠ 0 :=
  fun h => hu ((space_rootCov ..).symm.trans (congrArg space h))

private def k (x : Mat 4 4 × V 3) := rad (rootCov (solderMetric x.1) .pos x.2)

private theorem rad_comp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → V 4} {x} (hf : ContDiffAt ℝ 1 f x) (hne : f x ≠ 0) :
    ContDiffAt ℝ 1 (fun x => rad (f x)) x :=
  (contDiffAt_rad hne).comp x hf

private theorem packet :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : NNReal,
      let S := Metric.closedBall 1 δ ×ˢ {u | rad u = 1}
      (∀ x ∈ S, k x ∈ Icc 1 2) ∧ LipschitzOnWith C k S := by
  have hs := isCompact_rad_eq (n := 3) 1
  have : ∀ᶠ e in 𝓝 (1 : Mat 4 4), ∀ u ∈ {u | rad u = 1},
      ContDiffAt ℝ 1 k (e, u) ∧ k (e, u) ∈ Ioo 1 2 := by
    apply hs.eventually_forall_of_forall_eventually
    intro u hu
    change rad u = 1 at hu
    have hn := rad_pos_iff.mp (hu.trans_gt zero_lt_one)
    have he : solderMetric 1 = ESU.eta := by
      rw [solderMetric, transpose_one, Matrix.one_mul, Matrix.mul_one]
    have hd : ContDiffAt ℝ 1 k (1, u) := by
      have hg : ContDiff ℝ 1 solderMetric :=
        (contDiff_id.matrix_transpose.matrix_mul contDiff_const).matrix_mul contDiff_id
      have hr : RootOpen (solderMetric 1) := he.symm ▸ eta_reg.base
      have hf := hr.cd_rootCov (x := (1, u)) (A := fun y => solderMetric y.1) .pos
        ((hg.comp contDiff_fst).contDiffAt) contDiffAt_snd hn
      unfold k
      exact rad_comp hf (cov_ne _ _ hn)
    have hk : k (1, u) ∈ Ioo 1 2 := by
      unfold k
      rw [he, rootCov, hroot_eta, hu, rad, dot_vecT, vecT_zero, space_vecT,
        rad_eq_one.mp hu, show Sense.pos.val = 1 from rfl]
      constructor
      · exact Real.lt_sqrt_of_sq_lt (by norm_num)
      · rw [Real.sqrt_lt (by norm_num) (by norm_num)]
        norm_num
    exact (hd.eventually (by decide)).and (hd.continuousAt (isOpen_Ioo.mem_nhds hk))
  obtain ⟨δ, hδ, h⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp this
  obtain ⟨C, hC⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact (f := k)
      ((isCompact_closedBall 1 δ).prod hs) (by
        intro x hx
        obtain ⟨D, s, hn, hd⟩ := (h hx.1 _ hx.2).1.exists_lipschitzOnWith
        exact ⟨D, s, mem_nhdsWithin_of_mem_nhds hn, hd⟩)
  exact ⟨δ, hδ, C, fun _ hx => Ioo_subset_Icc_self (h hx.1 _ hx.2).2, hC⟩

private theorem cov_eq [StagePt] (y a) : covSize y a = k (bothSolder pump y, a.val) := rfl

section
variable [Request] [Design] [Scene] [Stage]

theorem per_bothSolder [StageCost] : Ev (Per (bothSolder pump)) := by
  have h (b) : Ev (Per (splitSolder b)) :=
    (StageCost.solder b).per.mono fun h y => sub_left_inj.mp (h y)
  filter_upwards [h true, h false] with i ht hf
  intro y
  rcases le_or_gt 0 (ESU.z y) with h | h
  · rw [← splitSolder_eq (b := true) (p := ESU.shift ..) h, ht,
      splitSolder_eq (show onSide true y from h)]
  · rw [← splitSolder_eq (b := false) (p := ESU.shift ..) h, hf,
      splitSolder_eq (show onSide false y from h)]

theorem covSizeAPI [StageCost] [StageDuo] : CovSizeAPI := by
  obtain ⟨δ, hδ, C, hS, hL⟩ := packet
  refine ⟨C + 1, by positivity, ?_⟩
  filter_upwards [kitSize_small.lt_mul (lt_min hδ zero_lt_one), StageDuo.bound,
    StageDuo.lip, per_bothSolder] with i hk hb hl hp
  rw [abs_one, mul_one] at hk
  have hk := le_min_iff.mp ((le_abs_self _).trans hk.le)
  have hs (y) (a : S2) :
      (bothSolder pump y, a.val) ∈ Metric.closedBall 1 δ ×ˢ {u | rad u = 1} :=
    ⟨(hb [] (by decide) y).trans hk.1, sph.rad_incl a⟩
  refine ⟨?_, ?_, ?_, factor⟩
  · intro y a
    rw [cov_eq]
    exact hS _ (hs y a)
  · intro y y' a a'
    rw [cov_eq, cov_eq, ← Real.dist_eq]
    refine (hL.dist_le_mul _ (hs y a) _ (hs y' a')).trans
      (mul_le_mul (by exact le_add_of_nonneg_right zero_le_one) ?_
        dist_nonneg (by positivity))
    refine max_le (((hl [] (by decide) y y').trans
      (mul_le_of_le_one_left dist_nonneg hk.2)).trans ?_) ?_
    · exact le_add_of_nonneg_right dist_nonneg
    · exact le_add_of_nonneg_left dist_nonneg
  · intro y
    funext a
    unfold covSize
    rw [hp]

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Null.Diag.covSizeAPI

end

/-! ## Universal profile and its uniform Lipschitz control -/

private def profile (x : ℝ × ℝ × ℝ) : ℝ :=
  let a := x.1
  let n := x.2.1 * x.2.2
  x.2.2 / 2 * bumpBand n * bumpBand (a * n)

private def box := (Icc (0 : ℝ) 4 ×ˢ Icc (1 : ℝ) 2 ×ˢ Icc (0 : ℝ) 2)

namespace Profile
variable [CutAPI]

private theorem lip : ∃ L, LipschitzOnWith L profile box := by
  have hn : ContDiff ℝ ∞ (fun x : ℝ × ℝ × ℝ => x.2.1 * x.2.2) :=
    (contDiff_fst.comp contDiff_snd).mul (contDiff_snd.comp contDiff_snd)
  have hp : ContDiff ℝ ∞ profile :=
    (((contDiff_snd.comp contDiff_snd).div_const _).mul
      (bumpBand_smooth.comp hn)).mul (bumpBand_smooth.comp (contDiff_fst.mul hn))
  exact hp.contDiffOn.exists_lipschitzOnWith (by decide)
    ((convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _)))
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))

private theorem band {x : ℝ} (hx : 0 ≤ x) (hne : bumpBand x ≠ 0) : x ∈ Ioo (1/2) 2 := by
  have h := bumpBand_support zero_lt_one (x := x) (by rwa [div_one])
  rwa [abs_of_nonneg hx, mul_one] at h

variable {a t r : ℝ} (ha : 0 ≤ a) (ht : t ∈ Icc 1 2) (hr : 0 ≤ r)
include ha ht hr

private theorem support (h : profile (a,t,r) ≠ 0) : r ∈ Ioo (1/4) 2 ∧ a < 4 := by
  have hn := mul_nonneg (zero_le_one.trans ht.1) hr
  obtain ⟨hl, hu⟩ := band hn (right_ne_zero_of_mul (left_ne_zero_of_mul h))
  have hq := (band (mul_nonneg ha hn) (right_ne_zero_of_mul h)).2
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rarith [hl, ht.2 * hr]
  · rarith [hu, ht.1 * hr]
  · rarith [hq, ha * hl.le]

private theorem bound : |profile (a,t,r)| ≤ 1 := by
  by_cases h : profile (a,t,r) = 0
  · rw [h, abs_zero]; exact zero_le_one
  have hl := (support ha ht hr h).1.2
  unfold profile
  dsimp only
  have h₁ := bumpBand_mem (t*r)
  have h₂ := bumpBand_mem (a*(t*r))
  rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by positivity) h₁.1) h₂.1)]
  exact (mul_le_of_le_one_left h₂.1 ((mul_le_of_le_one_left h₁.1 (by rarith [hl])).trans h₁.2)).trans h₂.2

omit hr in
private theorem cap : profile (a,t,min r 2) = profile (a,t,r) := by
  rcases le_total r 2 with h|h
  · rw [min_eq_left h]
  · have hz {u} (hu : 2 ≤ u) : profile (a,t,u) = 0 :=
      by_contra fun hn => hu.not_gt (support ha ht (zero_le_two.trans hu) hn).1.2
    rw [min_eq_right h, hz h, hz le_rfl]

end Profile

private theorem rad_three (ξ : V 3) : rad ξ ≤ 2 * ‖ξ‖ := by
  refine (rad_le ξ).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  apply Real.sqrt_le_iff.mpr
  norm_num

theorem direction_lip (s : Sense) {ξ : V 3} (hξ : 1/4 ≤ rad ξ) (η : V 3) :
    dist (direction s ξ) (direction s η) ≤ 12 * ‖ξ - η‖ := by
  let x := (direction s ξ).val
  let y := (direction s η).val
  have hy : ‖y‖ ≤ 1 := (norm_le_rad _).trans (sph.rad_incl _).le
  have h : rad ξ • (x - y) = s.val • (ξ - η) - (rad ξ - rad η) • y := by
    unfold x y
    rw [smul_sub, rad_dir_eq, sub_smul, rad_dir_eq, smul_sub]
    abel
  have hle : 1/4 * ‖x - y‖ ≤ ‖ξ - η‖ + 2 * ‖ξ - η‖ := by
    refine (mul_le_mul_of_nonneg_right hξ (norm_nonneg _)).trans ?_
    rw [← norm_smul_of_nonneg (rad_nonneg _), h]
    refine (norm_sub_le ..).trans ?_
    rw [norm_smul, Real.norm_eq_abs, Sense.abs_val, one_mul, norm_smul]
    exact add_le_add le_rfl ((mul_le_of_le_one_right (norm_nonneg _) hy).trans
      ((abs_rad_sub_rad_le ..).trans (rad_three _)))
  change ‖x - y‖ ≤ _
  rarith [hle]

section
variable [StagePt]

/-- `bandWeight` with rescaled argument. -/
def scaleBand (p q : ℝ) (s : Sense) (y : ESU) (ξ : V 3) :=
  bandWeight p q s y.1 y.2 (p • ξ)

theorem scale_restore {p : ℝ} (hp : p ≠ 0) (q s y ξ) :
    scaleBand p q s y (p⁻¹ • ξ) = bandWeight p q s y.1 y.2 ξ := by
  rw [scaleBand, smul_smul, mul_inv_cancel₀ hp, one_smul]

theorem band_neg (p q s t x ξ) : bandWeight p q (-s) t x (-ξ) = bandWeight p q s t x ξ := by
  simp only [bandWeight, rootCov_neg, rad_neg]

theorem scale_neg (p q s y ξ) : scaleBand p q (-s) y (-ξ) = scaleBand p q s y ξ := by
  rw [scaleBand, smul_neg, band_neg]
  rfl

private theorem scale_eq {p : ℝ} (hp : 0 < p) (q s y ξ) :
    scaleBand p q s y ξ = p * profile (p/q, covSize y (direction s ξ), rad ξ) := by
  unfold scaleBand bandWeight profile
  dsimp only
  rw [factor, direction_smul _ hp, rad_smul, abs_of_pos hp]
  rw [mul_left_comm _ p, mul_div_cancel_left₀ _ hp.ne']
  rw [mul_div_assoc, div_mul_eq_mul_div p q]
  simp only [mul_assoc, Prod.mk.eta]

structure BandLaw [Period] (p q L : ℝ) : Prop where
  per (s) : Per (scaleBand p q s)
  bound (s y ξ) : |scaleBand p q s y ξ| ≤ p
  support {s y ξ} : scaleBand p q s y ξ ≠ 0 → rad ξ ∈ Ioo (1/4) 2
  lip (s y z ξ η) :
    |scaleBand p q s y ξ - scaleBand p q s z η| ≤ L * p * (dist y z + ‖ξ - η‖)

variable [Period]

theorem BandLaw.norm_mem {p q L} (h : BandLaw p q L)
    {s y ξ} (hξ : scaleBand p q s y ξ ≠ 0) : ‖ξ‖ ∈ Icc (1/8) 8 := by
  obtain ⟨h1, h2⟩ := h.support hξ
  constructor
  · rarith [h1, rad_three ξ]
  · exact (norm_le_rad _).trans (h2.le.trans (by norm_num))

private theorem pointLip {C : ℝ} (hc : 0 < C) (h : CovSizeLaw C) (s : Sense)
    (y z : ESU) {ξ : V 3} (hξ : 1/4 ≤ rad ξ) (η : V 3) (a : ℝ) :
    dist (a, covSize y (direction s ξ), min (rad ξ) 2)
      (a, covSize z (direction s η), min (rad η) 2) ≤
        (2 + C*12)*(dist y z + ‖ξ - η‖) := by
  rw [Prod.dist_eq, dist_self, Prod.dist_eq]
  dsimp only
  refine max_le (by positivity) (max_le ((h.lip ..).trans ?_) ?_)
  · refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl (direction_lip s hξ η)) hc.le).trans ?_
    rarith [dist_nonneg (x := y) (y := z), norm_nonneg (ξ - η),
      hc.le * dist_nonneg (x := y) (y := z)]
  · refine (abs_min_sub_min_le_max ..).trans (max_le ((abs_rad_sub_rad_le ..).trans
      ((rad_three _).trans ?_)) ?_)
    · exact mul_le_mul (le_add_of_nonneg_right (by positivity))
        (le_add_of_nonneg_left dist_nonneg) (norm_nonneg _) (by positivity)
    · rw [sub_self, abs_zero]; positivity

private theorem makeBand [CutAPI] {C : ℝ} (hc : 0 < C) (h : CovSizeLaw C)
    {D} (hd : LipschitzOnWith D profile box)
    {p q} (hp : 0 < p) (hq : 0 < q) : BandLaw p q ((D+1:ℝ)*(2 + C*12)) := by
  have ha := (div_pos hp hq).le
  constructor
  · intro s y
    funext ξ
    rw [scale_eq hp, scale_eq hp, h.per]
  · intro s y ξ
    rw [scale_eq hp, abs_mul, abs_of_pos hp]
    exact mul_le_of_le_one_right hp.le (Profile.bound ha (h.bound ..) (rad_nonneg _))
  · intro s y ξ hn
    rw [scale_eq hp] at hn
    exact (Profile.support ha (h.bound ..) (rad_nonneg _) (right_ne_zero_of_mul hn)).1
  · intro s
    have hl (y z : ESU) (ξ η : V 3) (hn : scaleBand p q s y ξ ≠ 0) :
        |scaleBand p q s y ξ - scaleBand p q s z η| ≤
          (D+1:ℝ)*(2 + C*12) * p * (dist y z + ‖ξ - η‖) := by
      rw [scale_eq hp] at hn
      obtain ⟨⟨hξ,_⟩,h4⟩ :=
        Profile.support ha (h.bound ..) (rad_nonneg _) (right_ne_zero_of_mul hn)
      rw [scale_eq hp, scale_eq hp, ← Profile.cap ha (h.bound ..) (r := rad ξ),
        ← Profile.cap ha (h.bound ..) (r := rad η), ← mul_sub, abs_mul, abs_of_pos hp]
      have hmem (y ξ) : (p/q, covSize y (direction s ξ), min (rad ξ) 2) ∈ box :=
        ⟨⟨ha, h4.le⟩, h.bound .., le_min (rad_nonneg _) zero_le_two, min_le_right ..⟩
      rw [mul_comm _ p, mul_assoc p, mul_assoc (D+1:ℝ)]
      refine mul_le_mul_of_nonneg_left ((hd.dist_le_mul _ (hmem y ξ) _ (hmem z η)).trans ?_)
        hp.le
      exact mul_le_mul (le_add_of_nonneg_right zero_le_one)
        (pointLip hc h s _ _ hξ.le η _) dist_nonneg (by positivity)
    intro y z ξ η
    by_cases hn : scaleBand p q s y ξ ≠ 0
    · exact hl _ _ _ _ hn
    by_cases hn' : scaleBand p q s z η ≠ 0
    · rw [abs_sub_comm, dist_comm, norm_sub_rev]
      exact hl _ _ _ _ hn'
    rw [not_ne_iff.mp hn, not_ne_iff.mp hn', sub_zero, abs_zero]; positivity

end

theorem bandLaw_ev [Request] [Design] [Scene] [Stage] [CutAPI] [CovSizeAPI] :
    ∃ L : ℝ, 0 < L ∧ Ev (∀ p q, 0 < p → 0 < q → BandLaw p q L) := by
  obtain ⟨C,hc,h⟩ := CovSizeAPI.law
  obtain ⟨D,hd⟩ := Profile.lip
  exact ⟨(D+1:ℝ)*(2 + C*12), by positivity, h.mono fun h _ _ => makeBand hc h hd⟩

/-! ## Weights on rays -/

/-- Signed ray path, with momentum scale. -/
structure Ride (g : Metric) (s : Sense) (x : ℝ → Point) : Prop where
  ne (t) : (x t).2 ≠ 0
  move (t u) : flow g s t u (x t) = x u

def rideWeight [StagePt] (p q : ℝ) (s : Sense) (x : ℝ → Point) (t : ℝ) : ℝ :=
  bandWeight p q s t (x t).1 (x t).2

structure RideLaw [StagePt] (g : Metric) (p q M : ℝ) : Prop where
  c1 {s x} : Ride g s x → ContDiff ℝ 1 (rideWeight p q s x)
  bound {s x} : Ride g s x → ∀ t, |rideWeight p q s x t| ≤ p
  deriv {s x} : Ride g s x → ∀ t, |deriv (rideWeight p q s x) t| ≤ M * p

namespace Ride

variable [FlowTheory] {g : Metric} (hg : Good g) {s : Sense} {x : ℝ → Point} (hr : Ride g s x)
include hg

theorem of_flow (s : Sense) (a : ℝ) {z : Point} (hz : z.2 ≠ 0) :
    Ride g s (fun t => flow g s a t z) :=
  ⟨fun t => hg.flow_ne s a t hz, fun t u => hg.flow_comp s a t u hz⟩

include hr

theorem rescale {r : ℝ} (h : 0 < r) : Ride g s (fun t => ((x t).1, r • (x t).2)) where
  ne t := smul_ne_zero h.ne' (hr.ne t)
  move t u := by rw [hg.flow_smul s _ _ (hr.ne _) h, hr.move]

theorem flip : Ride g (-s) (fun t => ((x t).1, -(x t).2)) where
  ne t := neg_ne_zero.mpr (hr.ne t)
  move t u := by rw [hg.flow_neg s _ _ (hr.ne _), hr.move]

theorem unsigned : Ride g .pos (fun t => ((x t).1, s.val • (x t).2)) := by
  cases s with
  | pos =>
    simp only [show Sense.pos.val = 1 from rfl, one_smul, Prod.mk.eta]
    exact hr
  | neg =>
    simp only [show Sense.neg.val = -1 from rfl, neg_one_smul]
    exact hr.flip hg

theorem follow (t u : ℝ) :
    let p := x t
    let z := flow g .pos t u (p.1, (direction s p.2).val)
    ((x u).1, direction s (x u).2) = (z.1, sph.toSph z.2) := by
  let q : Point := ((x t).1, (direction s (x t).2).val)
  have h := rad_pos_iff.mpr (hr.ne t)
  have hm := hg.flow_smul .pos t u (p := q) (sph.incl_ne_zero _) h
  have hx : (q.1, rad (x t).2 • q.2) = ((x t).1, s.val • (x t).2) :=
    Prod.ext rfl (rad_dir_eq ..)
  rw [hx, (hr.unsigned hg).move] at hm
  have hq := congrArg Prod.snd hm
  dsimp only at hq
  exact Prod.ext (without_expected_type congrArg Prod.fst hm)
    ((congrArg sph.toSph hq).trans (sph.toSph_smul h _))

theorem cd : ContDiff ℝ 1 (fun t => pack (x t)) := by
  have h : (fun t => pack (x t)) = (fun t => joint g s (0,t,pack (x 0))) := by
    funext t
    rw [joint, liftFlow_pack, hr.move]
  rw [h]
  refine contDiff_iff_contDiffAt.mpr fun t => ?_
  exact (hg.cd_joint s 0 t (pack_valid (hr.ne 0))).comp
    (f := fun t => (0,t,pack (x 0))) t
    (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const))

theorem continuous : Continuous x := by
  have h := (hr.cd hg).continuous
  have hc : Continuous (fun t => (x t).1) := by
    apply (continuous_induced_rng (f := fun x : S3 => x.val)).mpr
    exact h.fst
  exact hc.prodMk h.snd

theorem metric : ContDiff ℝ 1 (fun t => g (t,(x t).1)) := by
  have h : (fun t => g (t,(x t).1)) = Ray.lift g ∘ (fun t => (t,(x t).1.val)) := by
    funext t
    simp only [Function.comp_apply, Ray.lift, unit_of_sphere]
  rw [h]
  have hc : ContDiff ℝ 1 (fun t => (t,(x t).1.val)) :=
    contDiff_id.prodMk (hr.cd hg).fst
  refine contDiff_iff_contDiffAt.mpr fun t =>
    ContDiffAt.comp _ ?_ (hc.contDiffAt)
  exact (hg.cd _ (sph.incl_ne_zero _)).of_le (by decide)

theorem rad_cov : ContDiff ℝ 1 (fun t => rad (rootCov (g (t,(x t).1)) s (x t).2)) := by
  refine contDiff_iff_contDiffAt.mpr fun t => ?_
  have hx : ContDiff ℝ 1 (fun t => (x t).2) := (hr.cd hg).snd
  have hu := (hg.reg (t,(x t).1)).base.cd_rootCov
    (A := fun t => g (t,(x t).1)) s (hr.metric hg).contDiffAt hx.contDiffAt (hr.ne t)
  exact rad_comp hu (cov_ne _ _ (hr.ne t))

private theorem weight_cd [CutAPI] [StagePt]
    (hm : ∀ y, solderMetric (bothSolder pump y) = g y) (p q) :
    ContDiff ℝ 1 (rideWeight p q s x) := by
  have hx : ContDiff ℝ 1 (fun t => (x t).2) := (hr.cd hg).snd
  have hu : ContDiff ℝ 1 (fun t => rad (x t).2) :=
    contDiff_iff_contDiffAt.mpr fun t =>
      ContDiffAt.comp (g := rad) t (contDiffAt_rad (hr.ne t)) hx.contDiffAt
  unfold rideWeight bandWeight
  simp only [hm]
  have hb := bumpBand_smooth.of_le (show 1 ≤ _ by decide)
  have h := hr.rad_cov hg
  exact ((hu.div_const _).mul (hb.comp (h.div_const p))).mul (hb.comp (h.div_const q))

omit [FlowTheory] hg in
private theorem lip_aux {C} (h : Bounds (joint g s) 1 1 (1/4) 2 C)
    {t u : ℝ} (hb : rad (x t).2 ∈ Ioo (1/4) 2) (hu : |t-u| ≤ 1) :
    dist (x t) (x u) ≤ C * |t-u| := by
  have hm {v} (hv : |v-t| ≤ 1) : (t,v,pack (x t)) ∈ legs 1 (1/4) 2 := by
    refine ⟨hv, ?_, Ioo_subset_Icc_self hb⟩
    change rad (sph.incl (x t).1) ∈ Icc _ _
    rw [sph.rad_incl]
    exact ⟨by norm_num, by norm_num⟩
  have hl := h.lip (hm (v := t) (by simp)) (hm (v := u) (by rwa [abs_sub_comm]))
  simp only [joint, liftFlow_pack, hr.move, Prod.mk_sub_mk, sub_self,
    Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _),
    max_eq_right (norm_nonneg _)] at hl
  exact hl

omit [FlowTheory] hg in
private theorem scale_lip [Period] [StagePt] {p q L C : ℝ}
    (hL : 0 < L) (hp : 0 < p) (hb : BandLaw p q L)
    (hc : 0 < C) (h : Bounds (joint g s) 1 1 (1/4) 2 C) :
    let f t := scaleBand p q s (t,(x t).1) (x t).2
    ∀ t u, |t-u| ≤ 1 → |f t - f u| ≤ (L*(1+2*C))*p*|t-u| := by
  intro f
  have hh (t u) (htu : |t-u| ≤ 1) (ht : f t ≠ 0) :
      |f t - f u| ≤ (L*(1+2*C))*p*|t-u| := by
    have hl := hr.lip_aux h (hb.support ht) htu
    rw [Prod.dist_eq, max_le_iff, dist_eq_norm_sub (x t).2] at hl
    calc
      _ ≤ _ := hb.lip s (t,(x t).1) (u,(x u).1) (x t).2 (x u).2
      _ ≤ L*p*((|t-u| + C*|t-u|) + C*|t-u|) := by
        rw [Prod.dist_eq]
        dsimp only
        rw [Real.dist_eq]
        exact mul_le_mul_of_nonneg_left
          (add_le_add (max_le (le_add_of_nonneg_right (by positivity))
            (hl.1.trans (le_add_of_nonneg_left (abs_nonneg _)))) hl.2) (by positivity)
      _ = _ := by rarith
  intro t u ht
  by_cases ht' : f t ≠ 0
  · exact hh _ _ ht ht'
  by_cases hu : f u ≠ 0
  · rw [abs_sub_comm, abs_sub_comm t]
    exact hh _ _ (by rwa [abs_sub_comm]) hu
  rw [not_ne_iff.mp ht', not_ne_iff.mp hu, sub_zero, abs_zero]
  positivity

end Ride

private theorem makeRide [Period] [StagePt] [CutAPI] [FlowTheory]
    {g : Metric} (hg : Good g) (hm : ∀ y, solderMetric (bothSolder pump y) = g y)
    {p q L C : ℝ}
    (hL : 0 < L) (hp : 0 < p) (hb : BandLaw p q L)
    (hc : 0 < C) (h : Estimates g 1 1 (1/4) 2 C 1) :
    RideLaw g p q (L*(1+2*C)) where
  c1 hr := hr.weight_cd hg hm ..
  bound {s x} _ t := by
    rw [rideWeight, ← scale_restore hp.ne' q s (t,(x t).1)]
    exact hb.bound ..
  deriv {s x} hr t := by
    have hr' := hr.rescale hg (inv_pos.mpr hp)
    rw [← Real.norm_eq_abs]
    apply norm_deriv_le_of_lip' (by positivity)
    filter_upwards [Metric.closedBall_mem_nhds t zero_lt_one] with u hu
    rw [rideWeight, rideWeight, ← scale_restore hp.ne' q s (t,(x t).1),
      ← scale_restore hp.ne' q s (u,(x u).1)]
    exact hr'.scale_lip hL hp hb hc (h.flow s) u t hu

theorem rideLaw_ev [Request] [Design] [Scene] [Pace] [Yard] [YardOptics]
    [Stage] [CutAPI] [CovSizeAPI] [Soft.Geo.Match] [FlowTheory] [ShortTheory] :
    ∃ M : ℝ, 0 < M ∧ Ev (∀ p q, 0 < p → 0 < q → RideLaw Yard.dome p q M) := by
  obtain ⟨L, hL, hb⟩ := bandLaw_ev
  have hclose := YardOptics.circ.close
  obtain ⟨C, hc, h⟩ := hclose.short 1 (1/4) 2 (by norm_num)
  refine ⟨L*(1+2*C), by positivity, ?_⟩
  filter_upwards [hclose.good, Soft.Geo.Match.both, hb, h 1 zero_lt_one] with i hg hm hb he
  intro p q hp hq
  exact makeRide hg hm hL hp (hb p q hp hq) hc he

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Diag
