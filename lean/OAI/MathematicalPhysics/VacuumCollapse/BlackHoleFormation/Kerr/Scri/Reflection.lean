module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Scri.Regular
import Mathlib.Analysis.Calculus.FDeriv.Extend

/-!
# The two-point reflection extension
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Scri

set_option autoImplicit false

noncomputable section
open SmoothBranching
open scoped Extensions.Matrix

open Set
open scoped Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

/-!
## Locality of the extension
-/

section

open Filter
open scoped ContDiff Topology

variable {z : V 4} {g f : V 4 → Mat 4 4}

/-- Scale the depth, allowing reflection. -/
def mirror (a : ℝ) (w : V 4) : V 4 := polar (w 0) (a * x w) (ang w)

lemma mirror_eq (a : ℝ) (hz : x z = 0) : mirror a z = z := by
  rw [mirror, show a * x z = x z by rw [hz, mul_zero], polar_repr]

lemma contDiffAt_mirror {j : ℕ∞ω} (a : ℝ) (hz : x z < 2) :
    ContDiffAt ℝ j (mirror a) z :=
  contDiffAt_polar (contDiffAt_apply ..) (contDiffAt_const.mul (contDiffAt_x hz))
    (contDiffAt_ang hz)

lemma tendsto_mirror (a : ℝ) (hz : x z = 0) :
    Tendsto (mirror a) (𝓝 z) (𝓝 z) := by
  have h := (contDiffAt_mirror (j := 0) a (hz.trans_lt zero_lt_two)).continuousAt.tendsto
  rwa [mirror_eq a hz] at h

lemma eventually_mirror {P : V 4 → Prop} {a : ℝ} (ha : a < 0) (hz : x z = 0)
    (h : ∀ᶠ w in 𝓝 z, 0 < x w → P w) :
    ∀ᶠ w in 𝓝 z, x w < 0 → P (mirror a w) := by
  have h₀ : a * x z < 2 := by rw [hz, mul_zero]; exact zero_lt_two
  filter_upwards [(tendsto_mirror a hz).eventually h,
    (continuousAt_const.mul continuous_x.continuousAt).eventually (gt_mem_nhds h₀)]
    with w hw hw' hw''
  change a * x w < 2 at hw'
  apply hw
  rw [mirror, x_polar _ hw' (rad_ang (hw''.trans zero_lt_two))]
  exact mul_pos_of_neg_of_neg ha hw''

lemma extend_neg (g : V 4 → Mat 4 4) (hz : x z < 0) :
    extend g z = (3 : ℝ) • g (mirror (-1) z) - (2 : ℝ) • g (mirror (-2) z) := by
  rw [extend, ite_eq_right hz.not_gt, ite_eq_right hz.ne, mirror, mirror, neg_one_mul]

lemma extend_face (g : V 4 → Mat 4 4) (hz : x z = 0) :
    extend g z = Filter.limUnder (𝓝[{w | 0 < x w}] z) g := by
  rw [extend, ite_eq_right hz.not_gt, ite_eq_left hz]

lemma extend_congr (hz : x z = 0) (h : ∀ᶠ w in 𝓝 z, 0 < x w → g w = f w) :
    extend g =ᶠ[𝓝 z] extend f := by
  filter_upwards [h.eventually_nhds,
    eventually_mirror (a := -1) (by norm_num) hz h,
    eventually_mirror (a := -2) (by norm_num) hz h] with w hw h1 h2
  rcases lt_trichotomy (x w) 0 with hn | he | hp
  · rw [extend_neg _ hn, extend_neg _ hn, h1 hn, h2 hn]
  · rw [extend_face _ he, extend_face _ he]
    exact congrArg Filter.lim (Filter.map_congr (eventually_nhdsWithin_iff.mpr hw))
  · rw [extend_pos _ hp, extend_pos _ hp, hw.self_of_nhds hp]

lemma within_pos_congr (he : ∀ᶠ w in 𝓝 z, 0 < x w → f w = g w) :
    ∀ᶠ w in 𝓝 z, 0 < x w → f =ᶠ[𝓝 w] g :=
  he.eventually_nhds.mono fun _ hw hp =>
    (hw.and (continuous_x.continuousAt.eventually (lt_mem_nhds hp))).mono fun _ hv => hv.1 hv.2

end

/-!
## Calculus of reflection

A continuous extension of the first jet suffices for the reflected metric
to be C¹.
-/

section

open Filter
open scoped Topology ContDiff

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {s t : Set E} {f : E → F} {A B : E → E →L[ℝ] F} {z : E}

private lemma glue_closed (hs : IsClosed s) (ht : IsClosed t) (hc : s ∪ t = univ)
    (ha : ∀ᶠ w in 𝓝 z, w ∈ s → HasFDerivWithinAt f (A w) s w ∧ ContinuousAt A w)
    (hb : ∀ᶠ w in 𝓝 z, w ∈ t → HasFDerivWithinAt f (B w) t w ∧ ContinuousAt B w)
    (he : ∀ᶠ w in 𝓝 z, w ∈ s → w ∈ t → A w = B w) :
    ContDiffAt ℝ 1 f z := by
  classical
  let D w := if w ∈ s then A w else B w
  have h : ∀ᶠ w in 𝓝 z, HasFDerivAt f (D w) w ∧ ContinuousAt D w := by
    filter_upwards [ha, hb, he.eventually_nhds] with w haw hbw hew
    have aux {r} {C : E → E →L[ℝ] F} (hr : IsClosed r)
        (h : w ∈ r → HasFDerivWithinAt f (C w) r w ∧ ContinuousAt C w)
        (e : ∀ᶠ v in 𝓝 w, v ∈ r → D v = C v) :
        HasFDerivWithinAt f (D w) r w ∧ ContinuousWithinAt D r w := by
      by_cases hw : w ∈ r
      · rw [e.self_of_nhds hw]
        exact ⟨(h hw).1, (h hw).2.continuousWithinAt.congr_of_eventuallyEq
          (eventually_nhdsWithin_iff.mpr e) (e.self_of_nhds hw)⟩
      · rw [← hr.closure_eq] at hw
        exact ⟨.of_notMem_closure hw, continuousWithinAt_of_notMem_closure hw⟩
    have ha' := aux hs haw (.of_forall fun _ hv => ite_eq_left hv)
    have hb' := aux ht hbw (hew.mono fun v ev hv => by
      by_cases hv' : v ∈ s
      · exact (ite_eq_left hv').trans (ev hv' hv)
      · exact ite_eq_right hv')
    rw [← hasFDerivWithinAt_univ, ← continuousWithinAt_univ, ← hc]
    exact ⟨ha'.1.union hb'.1, ha'.2.union hb'.2⟩
  exact contDiffAt_one_iff.mpr
    ⟨D, _, h, fun _ hw => hw.2.continuousWithinAt, fun _ hw => hw.1⟩

private lemma deriv_closure (hs : IsOpen s) (hv : Convex ℝ s)
    (h : ∀ᶠ w in 𝓝 z, ContinuousAt f w ∧ ContinuousAt A w ∧
      (w ∈ s → HasFDerivAt f (A w) w)) :
    HasFDerivWithinAt f (A z) (closure s) z := by
  obtain ⟨r, hr, hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  let t := Metric.ball z r ∩ s
  have hd {w} (hw : w ∈ t) : HasFDerivAt f (A w) w :=
    (hr' (Metric.ball_subset_closedBall hw.1)).2.2 hw.2
  have hc : closure t ⊆ Metric.closedBall z r :=
    closure_minimal (fun _ hw => Metric.ball_subset_closedBall hw.1) Metric.isClosed_closedBall
  refine (hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun _ hw => (hd hw).differentiableAt.differentiableWithinAt)
    ((convex_ball _ _).inter hv) (Metric.isOpen_ball.inter hs)
    (fun _ hw => (hr' (hc hw)).1.continuousWithinAt)
    (h.self_of_nhds.2.1.continuousWithinAt.tendsto.congr'
      ((show ∀ᶠ w in 𝓝[t] z, w ∈ t from self_mem_nhdsWithin).mono fun _ hw =>
        (hd hw).fderiv.symm))).mono_of_mem_nhdsWithin
        (mem_of_superset (inter_mem_nhdsWithin _ (Metric.ball_mem_nhds z hr))
          (by rw [inter_comm]; exact Metric.isOpen_ball.inter_closure))

end

variable {z : V 4} {g f : V 4 → Mat 4 4} {A : V 4 → V 4 →L[ℝ] Mat 4 4}

lemma convex_inside : Convex ℝ {z | 0 < x z} := by
  simp only [x, sub_pos]
  intro z hz w hw a b ha hb e
  change rad (sp _) < 2
  rw [sp_add, sp_smul, sp_smul]
  refine (rad_add_le ..).trans_lt ?_
  rw [rad_smul, rad_smul, abs_of_nonneg ha, abs_of_nonneg hb]
  exact convex_Iio (2 : ℝ) hz hw ha hb e

lemma closure_inside (hz : 0 ≤ x z) : z ∈ closure {w | 0 < x w} := by
  rcases hz.eq_or_lt with he|he
  · let c r := polar (z 0) r (ang z)
    have hd : ContDiff ℝ 0 c := contDiff_polar contDiff_const contDiff_id contDiff_const
    have hc := (hd.continuous.tendsto 0).mono_left
      (show 𝓝[>] 0 ≤ _ from nhdsWithin_le_nhds)
    rw [show c 0 = z by rw [he]; exact polar_repr _] at hc
    refine mem_closure_of_tendsto hc ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_two)]
      with r hr hr'
    exact (x_polar _ hr' (rad_ang (he.symm.trans_lt zero_lt_two))).trans_gt hr
  · exact subset_closure he

lemma neBot_inside (hz : 0 ≤ x z) : (𝓝[{w | 0 < x w}] z).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.mp (closure_inside hz)

lemma extend_eq_inside (hz : 0 ≤ x z) (hf : ContinuousAt f z)
    (h : ∀ᶠ w in 𝓝 z, 0 < x w → f w = g w) :
    extend g z = f z := by
  rcases hz.eq_or_lt with hz'|hz'
  · rw [extend_face g hz'.symm]
    have := neBot_inside hz
    have ht : Tendsto g (𝓝[{w | 0 < x w}] z) (𝓝 (f z)) :=
      hf.continuousWithinAt.tendsto.congr' (eventually_nhdsWithin_iff.mpr h)
    exact ht.limUnder_eq
  · exact (extend_pos _ hz').trans (h.self_of_nhds hz').symm

private def GoodSide (s : Set (V 4)) (g : V 4 → Mat 4 4) (A : V 4 → V 4 →L[ℝ] Mat 4 4)
    (z : V 4) : Prop :=
  z ∈ s → HasFDerivWithinAt g (A z) s z ∧ ContinuousAt A z

private theorem plus
    (h : ∀ᶠ w in 𝓝 z, ContinuousAt f w ∧ ContinuousAt A w ∧
      (0 < x w → f w = g w ∧ HasFDerivAt g (A w) w)) :
    GoodSide {w | 0 ≤ x w} (extend g) A z := by
  have he : ∀ᶠ w in 𝓝 z, 0 ≤ x w → extend g w = f w :=
    h.eventually_nhds.mono fun _ hw hw' => extend_eq_inside hw' hw.self_of_nhds.1
      (hw.mono fun _ hv hv' => (hv.2.2 hv').1)
  have hd : HasFDerivWithinAt f (A z) {w | 0 ≤ x w} z := by
    refine (deriv_closure (isOpen_lt continuous_const continuous_x) convex_inside
      ?_).mono (fun _ hw => closure_inside hw)
    filter_upwards [h.eventually_nhds] with w hw
    obtain ⟨h1, h2, h3⟩ := hw.self_of_nhds
    refine ⟨h1, h2, fun hw' => (h3 hw').2.congr_of_eventuallyEq ?_⟩
    exact (hw.and (continuous_x.continuousAt.eventually (lt_mem_nhds hw'))).mono fun _ hv =>
      (hv.1.2.2 hv.2).1
  exact fun hz => ⟨hd.congr_of_eventuallyEq (eventually_nhdsWithin_iff.mpr he) (he.self_of_nhds hz),
    h.self_of_nhds.2.1⟩

private def castBack (A : V 4 → V 4 →L[ℝ] Mat 4 4)
    (a : ℝ) (z : V 4) : V 4 →L[ℝ] Mat 4 4 :=
  (A (mirror a z)).comp (fderiv ℝ (mirror a) z)

private theorem back (hz : x z = 0) {a : ℝ} (ha : a < 0)
    (h : ∀ᶠ w in 𝓝 z, GoodSide {w | 0 ≤ x w} f A w) :
    ∀ᶠ w in 𝓝 z, GoodSide {w | x w ≤ 0} (f ∘ mirror a) (castBack A a) w := by
  have hnear : ∀ᶠ w in 𝓝 z, x w ≤ 0 → 0 ≤ x (mirror a w) := by
    filter_upwards [eventually_mirror ha hz (P := fun w => 0 < x w) (.of_forall fun _ => id)]
      with w hw hw'
    rcases hw'.eq_or_lt with he|he
    · rw [mirror_eq a he, he]
    · exact (hw he).le
  filter_upwards [(tendsto_mirror a hz).eventually h, hnear.eventually_nhds] with w hw hnear hw'
  change x w ≤ 0 at hw'
  have hm : ContDiffAt ℝ 1 (mirror a) w :=
    contDiffAt_mirror _ (hw'.trans_lt zero_lt_two)
  obtain ⟨hd, hc⟩ := hw (hnear.self_of_nhds hw')
  exact ⟨hd.comp_of_tendsto w
    (hm.differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt
    (tendsto_nhdsWithin_iff.mpr ⟨hm.continuousAt.continuousWithinAt,
      eventually_nhdsWithin_iff.mpr hnear⟩),
    (hc.comp hm.continuousAt).clm_comp (hm.continuousAt_fderiv one_ne_zero)⟩

private def B (A : V 4 → V 4 →L[ℝ] Mat 4 4) (w : V 4) : V 4 →L[ℝ] Mat 4 4 :=
  (3:ℝ) • castBack A (-1) w - (2:ℝ) • castBack A (-2) w

private theorem neg (hz : x z = 0)
    (h : ∀ᶠ w in 𝓝 z, GoodSide {w | 0 ≤ x w} (extend g) A w) :
    ∀ᶠ w in 𝓝 z, GoodSide {w | x w ≤ 0} (extend g) (B A) w := by
  have h1 : (-1 : ℝ) < 0 := by norm_num
  have h2 : (-2 : ℝ) < 0 := by norm_num
  have he : ∀ᶠ w in 𝓝 z, x w ≤ 0 → extend g w =
      (3:ℝ) • extend g (mirror (-1) w) - (2:ℝ) • extend g (mirror (-2) w) := by
    have hp : ∀ᶠ w in 𝓝 z, 0 < x w → extend g w = g w := .of_forall fun _ => extend_pos g
    filter_upwards [eventually_mirror h1 hz hp, eventually_mirror h2 hz hp] with w hw1 hw2 hw
    rcases hw.eq_or_lt with he|he
    · rw [mirror_eq _ he, mirror_eq _ he, ← sub_smul, show (3:ℝ)-2 = 1 by norm_num, one_smul]
    · rw [extend_neg _ he, hw1 he, hw2 he]
  filter_upwards [back hz h1 h, back hz h2 h, he.eventually_nhds] with w hw1 hw2 hew hw
  obtain ⟨hd1, hc1⟩ := hw1 hw
  obtain ⟨hd2, hc2⟩ := hw2 hw
  exact ⟨((hd1.const_smul (3:ℝ)).sub (hd2.const_smul (2:ℝ))).congr_of_eventuallyEq
      (eventually_nhdsWithin_iff.mpr hew) (hew.self_of_nhds hw),
    (hc1.const_smul (3:ℝ)).sub (hc2.const_smul (2:ℝ))⟩

private theorem cancel (hz : x z = 0) : B A z = A z := by
  have e (w : V 4) : (3:ℝ) • mirror (-1) w - (2:ℝ) • mirror (-2) w = w := by
    rw [mirror, mirror, polar, polar, ← tx_smul, ← tx_smul, ← tx_sub, smul_smul, smul_smul,
      ← sub_smul, show 3 * w 0 - 2 * w 0 = w 0 by ring,
      show 3 * (2 - -1 * x w) - 2 * (2 - -2 * x w) = 2 - x w by ring]
    exact polar_repr w
  have hd (a : ℝ) := ((contDiffAt_mirror a (hz.trans_lt zero_lt_two)).differentiableAt
    one_ne_zero).hasFDerivAt
  have idm := (((hd (-1)).const_smul (3:ℝ)).sub ((hd (-2)).const_smul (2:ℝ))).unique
    ((hasFDerivAt_id z).congr_of_eventuallyEq (.of_forall e))
  rw [B, castBack, castBack, mirror_eq _ hz, mirror_eq _ hz, ← ContinuousLinearMap.comp_smul,
    ← ContinuousLinearMap.comp_smul, ← ContinuousLinearMap.comp_sub, idm,
    ContinuousLinearMap.comp_id]

lemma reflect_calculus (hz : x z = 0)
    (h : ∀ᶠ w in 𝓝 z, ContinuousAt f w ∧ ContinuousAt A w ∧
      (0 < x w → f w = g w ∧ HasFDerivAt g (A w) w)) :
    ContDiffAt ℝ 1 (extend g) z := by
  have h₁ : ∀ᶠ w in 𝓝 z, GoodSide {w | 0 ≤ x w} (extend g) A w :=
    h.eventually_nhds.mono fun _ => plus
  exact glue_closed (isClosed_le continuous_const continuous_x)
    (isClosed_le continuous_x continuous_const)
    (eq_univ_of_forall fun z => le_total 0 (x z)) h₁ (neg hz h₁)
    (.of_forall fun _ hw hw' => (cancel (le_antisymm hw' hw)).symm)

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Scri
