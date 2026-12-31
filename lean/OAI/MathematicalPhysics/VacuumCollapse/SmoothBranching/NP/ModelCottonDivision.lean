module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.ModelPort
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan.GeometryAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Coord.ManConformalBridge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.RSamples
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.RecoveryBase
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Division.ManDivision
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManHessian
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Dividing Weyl along the marked cone

On `r.K` away from the tip, the cone generators give vanishing Weyl;
divide smoothly by the scale with simple zero there.
Pull back to y and derive the div and curl equations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter Topology Ultra Cartan News
open scoped _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open Alt

namespace CapFields
variable {r : Rig} {A : Conn} {I : V 4 → V 6} (s : CapFields r A I) {x : V 4}
include s

lemma diffI (h : x ∈ r.K) : DifferentiableAt ℝ I x := (s.cdI h).differentiableAt (by decide)
lemma cdO (h : x ∈ r.K) : ContDiffAt ℝ ∞ (omegaOf I) x := cd_omegaOf (s.cdI h)

lemma freq (h : x ∈ r.K) : ∃ᶠ y in 𝓝 x, y ∈ interior r.K :=
  mem_closure_iff_frequently.mp (s.rig.dense_interior h)

lemma ne (h : x ∈ interior r.K) : omegaOf I x ≠ 0 :=
  (s.positive _ ⟨interior_subset h, (s.rig.interior_iff.mp h).2.1⟩).ne'

lemma ricci [GeometryAPI] (hz : x ∈ interior r.K) :
    Coord.ricci (phys (toMetric A) (omegaOf I)) x = 0 := by
  have hv : ∀ᶠ w in 𝓝 x, Vac A I 0 w := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hz] with w hw using s.vac hw
  have zk := interior_subset hz
  rw [ricci_phys ((s.reg zk).of_le (by decide)) ((s.cdI zk).of_le (by decide)) hv
    (s.ne hz), mul_zero, zero_smul]

lemma vacC (h : x ∈ r.K) : x ∈ vacClosure A I 0 := by
  refine closure_mono ((isOpen_interior.subset_interior_iff).mpr ?_) (s.rig.dense_interior h)
  exact fun _ hy => ⟨s.ne hy, s.vac (interior_subset hy)⟩

lemma metric_ok (h : x ∈ r.K) : Coord.IsMetricAt ∞ (toMetric A) x :=
  (s.reg h).isMetricAt

lemma derivative (h : x ∈ scri) :
    fderiv ℝ (omegaOf I) x = fderiv ℝ (omegaOf r.I0) x := by
  have k := s.rig.lower h
  have g := s.rig.sub k
  ext v
  rw [scale_deriv (s.reg k).good (s.diffI k) (s.vac k).parallel,
    scale_deriv (s.rig.regular x g).good ((s.rig.cd_I0 x g).differentiableAt (by decide))
      (s.rig.parallel x g), s.trace h, s.e_eq _ h]

lemma simple (h : x ∈ scri) (hn : x ≠ 0) : fderiv ℝ (omegaOf I) x ≠ 0 := by
  rw [s.derivative h]
  exact s.rig.dΩ _ h hn

lemma radial (h : x ∈ scri) (hn : x ≠ 0) :
    ∃ a : ℝ, a ≠ 0 ∧ Coord.gradUp (toMetric A) (omegaOf I) x = a • x := by
  have k := s.rig.lower h
  have E := s.metric_eq h
  have good := (s.reg k).good
  have v := s.vac k
  have e := Face.grad_radial h hn good (s.sliced k)
    (s.diffI k) v.parallel v.normEq (fun _ => s.zero) (E.symm ▸ s.rig.ruled _ h)

  refine ⟨_, fun he => s.simple h hn ?_, e⟩
  ext w
  rw [← Face.raise good.det, e, he, zero_smul, bil_zero_right]
  rfl

lemma vanishes [GeometryAPI] (h : x ∈ scri) (hn : x ≠ 0) : wCurv A x = 0 := by
  -- Along generators from the vertex, as in Developed.F_shape.
  let γ (t : ℝ) := t • x
  have g t : HasDerivAt γ x t := by simpa using (hasDerivAt_id' t).smul_const x
  have hx t (ht : t ∈ Icc 0 1) : γ t ∈ scri := Face.smul h ht
  have k t ht := s.rig.lower (hx t ht)
  obtain ⟨_, hc, e⟩ := s.rig.I_tip
  rw [show x = γ 1 from (one_smul ℝ x).symm]
  refine (generator_F zero_le_one
    (fun t ht => (s.reg (k t ht)).of_le (by decide))
    (fun t ht => (s.cdI (k t ht)).of_le (by decide))
    (fun t ht => s.vacC (k t ht)) hc.ne' ?_
    (fun _ _ => contDiffAt_id.smul contDiffAt_const)
    (fun t ht => s.zero (hx t ht)) ?_).1
  · simpa only [γ, zero_smul, s.trace Face.apex]
  intro t ht
  obtain ⟨a, ha, E⟩ := s.radial (hx t (Ioc_subset_Icc_self ht)) (smul_ne_zero ht.1.ne' hn)
  refine ⟨(a * t)⁻¹, ?_⟩
  rw [(g t).deriv, E]
  unfold γ
  rw [smul_smul a, inv_smul_smul₀ (mul_ne_zero ha ht.1.ne')]

open SmoothBranching.Division in
lemma locally (h : x ∈ scri) (hn : x ≠ 0) : ∀ᶠ z in 𝓝 x, omegaOf I z = 0 → z ∈ scri := by
  let f (z : V 4) := rad (sp z) - z 0
  have hz : sp x ≠ 0 := rad_pos_iff.mp (h.1.trans_gt (Face.pos h hn))
  have fcd : ContDiffAt ℝ 1 f x := ((contDiffAt_rad hz).comp x contDiff_sp.contDiffAt).sub
    (contDiff_apply ..).contDiffAt
  have fn : fderiv ℝ f x ≠ 0 := by
    let w (t : ℝ) := tx t (sp x)
    have ww : w (x 0) = x := tx_sp ..
    have dw : DifferentiableAt ℝ w (x 0) := differentiableAt_id.tx (differentiableAt_const _)
    have df : DifferentiableAt ℝ f (w (x 0)) := by rw [ww]; exact fcd.differentiableAt one_ne_zero
    have E : f ∘ w = fun t => rad (sp x) - t := by funext; simp [f, w]
    intro h0
    have e := (df.hasFDerivAt.comp_hasDerivAt _ dw.hasDerivAt).deriv
    simp [ww, h0, E] at e
  have e : ∀ᶠ z in 𝓝 x, f z = 0 → z ∈ scri :=
    ((continuous_apply 0).continuousAt.eventually (gt_mem_nhds h.2)).mono fun z ht eq =>
      ⟨sub_eq_zero.mp eq, ht⟩
  have e' : ∀ᶠ z in 𝓝 x, f z = 0 → omegaOf I z = 0 := e.mono fun z ez h => s.zero (ez h)

  have cd : ContDiffAt ℝ 1 (omegaOf I) x := (s.cdO (s.rig.lower h)).of_le (by decide)
  have n : quot f (omegaOf I) x ≠ 0 := fun he => s.simple h hn (by
    rw [fderiv_eq_quot_smul fcd (sub_eq_zero.mpr h.1) fn (cd.differentiableAt one_ne_zero) e',
      he, zero_smul])
  filter_upwards [e, e', (continuousAt_quot fcd cd fn e').eventually_ne n] with z ez ez' nz he
  rw [← quot_mul ez'] at he
  exact ez ((mul_eq_zero.mp he).resolve_left nz)

end CapFields

namespace Alt.Cotton
/-- Divided horizontal tractor curvature. -/
@[no_expose] def sectionsW (A : Conn) (I : V 4 → V 6) : V 4 → T4 4 :=
  SmoothBranching.Division.quot (omegaOf I) (wCurv A)
def pulled (r : Rig) (A : Conn) (I : V 4 → V 6) (y : V 4) : T4 4 :=
  pull4 (sectionsW A I (r.YZ y)) (jacmat r.YZ y)

end Alt.Cotton
open Alt.Cotton

variable {r : Rig} {A : Conn} {I : V 4 → V 6} {x : V 4}

namespace CapFields
open SmoothBranching.Division
variable (s : CapFields r A I) [GeometryAPI]
include s

lemma divide (h : x ∈ r.K) (hn : x ≠ 0) :
    ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (sectionsW A I) y ∧ wCurv A y = omegaOf I y • sectionsW A I y := by
  have hw : ∀ᶠ y in 𝓝 x, omegaOf I y = 0 → y ∈ scri := by
    rcases s.rig.scri_or_inside h with h'|h'
    · exact s.locally h' hn
    · exact ((s.cdO h).continuousAt.eventually_ne (s.positive x ⟨h, h'⟩).ne').mono
        fun _ ne eq => (ne eq).elim
  have van : ∀ᶠ y in 𝓝 x, omegaOf I y = 0 → wCurv A y = 0 := by
    filter_upwards [hw, eventually_ne_nhds hn] with y hy hn e using s.vanishes (hy e) hn
  filter_upwards [s.regular x h, s.cd x h, hw,
    eventually_ne_nhds hn, eventually_eventually_nhds.mpr van] with y ha hi hy hn van
  refine ⟨?_, (smul_quot van.self_of_nhds).symm⟩
  by_cases e : omegaOf I y = 0
  · exact contDiffAt_quot le_rfl (cd_omegaOf hi) (cd_wCurv ha.1.cd) (s.simple (hy e) hn) van
  · exact contDiffAt_quot_of_ne (cd_omegaOf hi) (cd_wCurv ha.1.cd) e

lemma mult (h : x ∈ r.K) (hn : x ≠ 0) : wCurv A x = omegaOf I x • sectionsW A I x :=
  (s.divide h hn).self_of_nhds.2

lemma cdW (h : x ∈ r.K) (hn : x ≠ 0) : ContDiffAt ℝ ∞ (sectionsW A I) x :=
  (s.divide h hn).self_of_nhds.1

private def bottom (A : Conn) (I : V 4 → V 6) (x : V 4) : ℝ := -pair (I x) (Y (A x))

private lemma boundary (h : x ∈ r.K) : wCurv A x = Coord.weyl (toMetric A) x ∧
    Coord.hessian (toMetric A) (omegaOf I) x =
      bottom A I x • toMetric A x - omegaOf I x • Coord.schouten (toMetric A) x ∧
    ∀ i j, F A x i j *ᵥ I x = 0 := by
  have hc : x ∈ closure (interior {z|Vac A I 0 z}) :=
    closure_mono (interior_mono (fun _ h' => h'.2)) (s.vacC h)
  obtain ⟨-, hs, w, e, fi⟩ := vac_boundary ((s.reg h).of_le (by decide))
    ((s.cdI h).of_le (by decide)) hc
  refine ⟨w, ?_, fi⟩
  rw [e, hs, bottom, neg_smul, neg_add, sub_eq_add_neg]
  rfl

lemma weyl_divided (h : x ∈ r.K) (hn : x ≠ 0) :
    Coord.weyl (toMetric A) x = omegaOf I x • sectionsW A I x :=
  (s.boundary h).1.symm.trans (s.mult h hn)

lemma FI (h : x ∈ r.K) : ∀ i j, F A x i j *ᵥ I x = 0 := (s.boundary h).2.2

omit [GeometryAPI] in
private lemma cdBottom (h : x ∈ r.K) : ContDiffAt ℝ ∞ (bottom A I) x :=
  (cd_pair (s.cdI h) (cd_Y (s.reg h).cd (s.reg h).good.det)).neg

end CapFields

namespace Alt.Cotton

section Maxwell
open Coord
variable {g : V 4 → Mat 4 4} {d : V 4 → T4 4}

private lemma scaled [CurvatureAPI] (m : IsMetricAt 2 g x) (t : ℝ) :
    Weyl (g x) (t • weyl g x) where
  skew_left i j k l := by simp only [Pi.smul_apply]; rw [m.weyl_skew_left, smul_neg]
  skew_right i j k l := by simp only [Pi.smul_apply]; rw [m.weyl_skew_right, smul_neg]
  swap i j k l := by simp only [Pi.smul_apply]; rw [m.weyl_swap]
  bianchi i j k l := by simp only [Pi.smul_apply, ← smul_add, m.weyl_bianchi, smul_zero]
  trace j l := by
    rw [Finset.sum_comm, ← mul_zero t, ← m.trace_weyl j l, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun _ _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun _ _ => ?_)
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [m.isSymm.inv.apply, mul_left_comm _ t]

private lemma swap (hd : DifferentiableAt ℝ d x)
    (hw : ∀ᶠ y in 𝓝 x, Weyl (g y) (d y)) (m i j k l : Fin 4) :
    nabla4 g d x m i j k l = nabla4 g d x m k l i j := by
  have e : (fun y => d y i j k l) =ᶠ[𝓝 x] fun y => d y k l i j := hw.mono fun _ h => h.swap ..
  rw [nabla4, nabla4, ← pd_component4 hd, e.pd_eq, pd_component4 hd]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  have s := hw.self_of_nhds.swap
  rw [s a j k l, s i a k l, s i j a l, s i j k a]
  ac_rfl

lemma einstein_maxwell [CurvatureAPI] [BianchiAPI] {u b : V 4 → ℝ}
    (h : EinsteinScaleAt g u b x) (hd : ContDiffAt ℝ ∞ d x)
    (e : d =ᶠ[𝓝 x] fun y => (u y)⁻¹ • weyl g y) (hn : u x ≠ 0) :
    MaxwellAt g d x := by
  have w : ∀ᶠ y in 𝓝 x, Weyl (g y) (d y) := by
    filter_upwards [e, h.metric.eventually (by decide)] with y he m
    rw [he]
    exact scaled (m.of_le (by decide)) _
  refine ⟨hd, w.self_of_nhds, h.div_divided hn e, fun a i j k l => ?_⟩
  have s := swap (hd.differentiableAt (by decide)) w
  rw [s a, s i, s j]
  exact h.closed_divided hn e k l a i j

lemma limit_maxwell (m : IsMetricAt ∞ g x) (hd : ContDiffAt ℝ ∞ d x)
    (f : ∃ᶠ y in 𝓝 x, MaxwellAt g d y) : MaxwellAt g d x := by
  have n := m.nabla4_contDiffAt (t := ∞) le_rfl hd
  have c {p q : V 4 → ℝ} (hp : ContDiffAt ℝ ∞ p x) (hq : ContDiffAt ℝ ∞ q x)
      (he : ∀ y, MaxwellAt g d y → p y = q y) : p x = q x :=
    tendsto_nhds_unique_of_frequently_eq hp.continuousAt hq.continuousAt (f.mono he)

  have w := hd.t4
  have v := m.inv_contDiffAt.matrix_elem
  have b a := (contDiffAt_pi.mp n a).t4
  refine ⟨hd, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact fun i j k l => c (w _ _ _ _) (w _ _ _ _).neg (fun _ h => h.weyl.skew_left ..)
  · exact fun i j k l => c (w _ _ _ _) (w _ _ _ _).neg (fun _ h => h.weyl.skew_right ..)
  · exact fun i j k l => c (w _ _ _ _) (w _ _ _ _) (fun _ h => h.weyl.swap ..)
  · exact fun i j k l => c (((w _ _ _ _).add (w _ _ _ _)).add (w _ _ _ _)) contDiffAt_const
      (fun _ h => h.weyl.bianchi ..)
  · intro j l
    have z : ContDiffAt ℝ ∞ (fun y => ∑ i, ∑ k, (g y)⁻¹ i k * d y i j k l) x :=
      .sum fun _ _ => .sum fun _ _ => (v _ _).mul (w _ _ _ _)
    exact c z contDiffAt_const (fun _ h => h.weyl.trace ..)
  · intro j k l
    have z : ContDiffAt ℝ ∞ (fun y => ∑ a, ∑ i, (g y)⁻¹ a i * nabla4 g d y a i j k l) x :=
      .sum fun _ _ => .sum fun _ _ => (v _ _).mul (b _ _ _ _ _)
    exact c z contDiffAt_const (fun _ h => h.div ..)
  · exact fun a i j k l => c (((b _ _ _ _ _).add (b _ _ _ _ _)).add (b _ _ _ _ _)) contDiffAt_const
      (fun _ h => h.curl ..)

end Maxwell

lemma eval_smul (t : ℝ) (R : T4 4) (a b c d : V 4) :
    eval4 (t • R) a b c d = t * eval4 R a b c d := by
  simp only [eval4, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, mul_assoc]

lemma smul_pull4 (t : ℝ) (R : T4 4) (m : Mat 4 4) :
    pull4 (t • R) m = t • pull4 R m := by
  funext i j k l
  exact eval_smul ..

end Alt.Cotton

namespace CapFields
open Coord
variable (s : CapFields r A I) {y : V 4}
include s

lemma nonzero (b : y ∈ r.buffer) : r.YZ y ≠ 0 := by
  have pos : 0 < r.YZ y 0 := sub_pos.mpr (b.2.trans s.rig.margin.2)
  exact fun e => pos.ne' (congrFun e 0)

lemma yMet (b : y ∈ r.buffer) (h : r.YZ y ∈ r.K) : IsMetricAt ∞ (yMetric r A) y :=
  (s.metric_ok h).pullback (s.rig.cd_YZ _ b) (s.rig.det_YZ _ b)

variable [GeometryAPI]

private lemma cdPulled (b : y ∈ r.buffer) (h : r.YZ y ∈ r.K) :
    ContDiffAt ℝ ∞ (pulled r A I) y := by
  have c := s.rig.cd_YZ _ b
  have d := ((s.cdW h (s.nonzero b)).comp y c)
  have m : ContDiffAt ℝ ∞ (jacmat r.YZ) y := c.jacmat le_rfl
  simp only [pulled, pull4, eval4, contDiffAt_pi]

  intro i j k l
  iterate 4 apply ContDiffAt.sum; intro _ _
  have el := m.matrix_elem
  exact ((((d.t4 _ _ _ _).mul (el _ i)).mul (el _ j)).mul (el _ k)).mul (el _ l)

variable [CurvatureAPI]

private lemma y_div (b : y ∈ r.buffer) (h : r.YZ y ∈ r.K) :
    weyl (yMetric r A) y = yScale r I y • pulled r A I y := by
  have m := s.metric_ok h
  have E := (m.of_le (by decide)).weyl_pullback
    ((s.rig.cd_YZ _ b).of_le (by decide)) (s.rig.det_YZ _ b)
  rw [s.weyl_divided h (s.nonzero b), smul_pull4] at E
  exact E

private lemma y_hessian (b : y ∈ r.buffer) (h : r.YZ y ∈ r.K) :
    hessian (yMetric r A) (yScale r I) y =
      bottom A I (r.YZ y) • yMetric r A y - yScale r I y • schouten (yMetric r A) y := by
  change hessian (Coord.pullback r.YZ (toMetric A)) (omegaOf I ∘ r.YZ) y =
      _ - _ • schouten (Coord.pullback r.YZ (toMetric A)) y
  have c := s.rig.cd_YZ _ b
  have n := s.rig.det_YZ _ b
  have m := s.metric_ok h
  rw [(m.of_le (by decide)).hessian_pullback (c.of_le (by decide)) n
    ((s.cdO h).of_le (by decide)),
    (m.of_le (by decide)).schouten_pullback (c.of_le (by decide)) n,
    (s.boundary h).2.1, sub_pull, smul_pull, smul_pull]
  rfl

variable [BianchiAPI]

private lemma y_maxwell (b : y ∈ r.buffer) (h : r.YZ y ∈ interior r.K) :
    MaxwellAt (yMetric r A) (pulled r A I) y := by
  have k := interior_subset h
  have c := s.rig.cd_YZ _ b
  have e : ∀ᶠ w in 𝓝 y, w ∈ r.buffer ∧ r.YZ w ∈ interior r.K :=
    (r.isOpen_buffer.eventually_mem b).and
      (c.continuousAt.eventually (isOpen_interior.eventually_mem h))
  have g : EinsteinScaleAt (yMetric r A) (yScale r I) (bottom A I ∘ r.YZ) y :=
    ⟨(s.yMet b k).of_le (by decide), ((s.cdO k).comp y c).of_le (by decide),
      ((s.cdBottom k).comp y c).of_le (by decide),
      e.mono fun w hw => s.y_hessian hw.1 (interior_subset hw.2)⟩
  refine einstein_maxwell g (s.cdPulled b k) ?_ (s.ne h)
  filter_upwards [e] with w hw
  rw [s.y_div hw.1 (interior_subset hw.2), inv_smul_smul₀]
  exact s.ne hw.2

open _root_.Matrix in
lemma division : Division r A I (pulled r A I) := by
  have b := s.rig.sector_wall.trans s.rig.sector_subset
  refine ⟨?_, fun y h => s.y_div (b h) (s.rig.YZ_K h)⟩
  intro y h
  have k := s.rig.YZ_K h
  have c := s.rig.cd_YZ _ (b h)
  refine limit_maxwell (s.yMet (b h) k) (s.cdPulled (b h) k) ?_

  have eq : Filter.map r.YZ (𝓝 y) = 𝓝 (r.YZ y) := by
    apply (c.hasStrictFDerivAt (by decide)).map_nhds_eq_of_surj
    rw [LinearMap.range_eq_top]
    intro v
    change ∃ w, fderiv ℝ r.YZ y w = v
    simp_rw [← jacmat_mulVec]
    exact (mulVec_surjective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr (s.rig.det_YZ _ (b h))))) v
  have f := s.freq k
  rw [← eq, frequently_map] at f
  exact (f.and_eventually (r.isOpen_buffer.eventually_mem (b h))).mono
    (fun _ he => s.y_maxwell he.2 he.1)

end CapFields

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP
