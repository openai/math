module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAxis
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PathEst -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCholesky -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Smooth -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Hamilton -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorJacExtra

-- internal

/-!
# Sky point, shot and axis API

Coordinate-time normalized frame, contact at variable endpoints,
canonical normal axes through smooth points and their coordinate charts.
-/

public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

open scoped Accelerate FastAdditive
set_option autoImplicit false

open Extensions

open Ray _root_.Filter Topology Set

namespace Ray
variable {n : ℕ} {g : Mat (n+1)}

lemma mom_same_dir (hg : Temporal g) {p q : X n} (hp : p ≠ 0) (hq : q ≠ 0)
    (h : g.inv.bil (cov g 0 p) (cov g 0 q) = 0) :
    ∃ r > (0 : ℝ), q = r • p := /-impl-/ by
  have a := lightlike_vel hg hp
  have b := lightlike_vel hg hq
  obtain ⟨r, hr, he⟩ := hg.bil_eq_zero a.future b.future a.ne
    ((hg.isMetric.bil_inv_mv ..).trans h)
  refine ⟨r, hr.lt_of_ne (fun h => b.ne (by rw [he, ← h, zero_smul])), ?_⟩
  have f := congrArg (fun v => X.tail (g.mv v)) he
  simpa only [Mat.mv_smul, mv_vel hg, cov, X.tail_smul, X.tail_cons] using f

lemma phase_same_dir (hg : Temporal g) {z w : Phase n} (hz : z.2 ≠ 0) (hw : w.2 ≠ 0)
    {t : ℝ} (he : event t z = event t w) (h : cov g 0 w.2 ⬝ᵥ vel g 0 z.2 = 0) :
    ∃ r > (0 : ℝ), w = dil r z := /-impl-/ by
  obtain ⟨r, hr, e⟩ := mom_same_dir hg hz hw
    (by rw [hg.isMetric.symm.inv.bil, Mat.bil_eq_dot]; exact h)
  exact ⟨r, hr, Prod.ext (by
    simpa only [dil, event, X.tail_cons] using congrArg X.tail he.symm) e⟩

end Ray

namespace StageRay

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {d : ℕ} {k : ℕ∞}

lemma c_cons {f : E → ℝ} {g : E → X d} (hf : CAt k f x) (hg : CAt k g x) :
    CAt k (fun y => X.cons (f y) (g y)) x := /-impl-/
  hf.xcons hg

lemma c_tail {f : E → X (d + 1)} (hf : CAt k f x) : CAt k (fun y => X.tail (f y)) x := /-impl-/
  hf.xtail

lemma c_head {f : E → X (d + 1)} (hf : CAt k f x) : CAt k (fun y => f y 0) x := /-impl-/
  contDiffAt_pi.mp hf 0

end StageRay
open StageRay

namespace Oriented
variable {g : Mat 4} (hg : Temporal g) {d v : X 3}
include hg

open Mat

lemma skyFrame_reg : CAt ⊤ Mat.skyFrame g := /-impl-/ by
  exact hg.lapse_reg.smul (hg.coframe_reg.matInv hg.det_coframe_pos.ne')

lemma skyFrame_det : 0 < g.skyFrame.det := /-impl-/ by
  rw [skyFrame, det_smul, det_inv]
  exact mul_pos (pow_pos hg.lapse_pos _) (inv_pos.mpr hg.det_coframe_pos)

lemma skyFrame_time : g.skyFrame 0 = dtCov := /-impl-/ by
  funext i
  have h := congrFun (mv_inv_mv hg.det_coframe_pos.ne' (axis _ i)) 0
  change g.coframe 0 ⬝ᵥ _ = _ at h
  rw [coframe_zero, smul_dotProduct, dtCov_dot, mv_axis_apply] at h
  refine h.trans ?_
  change (Pi.single i 1 : X 4) 0 = _
  simp [dtCov, Pi.single_apply, eq_comm]

omit hg in
private lemma det_of_row {A : Mat 4} (h : A 0 = dtCov) : A.det = A.slice.det := /-impl-/ by
  rw [det, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove_zero]
  simp [h, dtCov]
  rfl

lemma skyFrame_slice : 0 < g.skyFrame.slice.det := /-impl-/ by
  rw [← det_of_row hg.skyFrame_time]
  exact hg.skyFrame_det

private lemma skyFrame_norm : g.skyFrame.mv dtCov = g.lapse • g.normal := /-impl-/ by
  rw [skyFrame, smul_mv, ← hg.coframe_normal, inv_mv_mv hg.det_coframe_pos.ne']

lemma skyFrame_normal :
    g.skyFrame.mv dtCov = X.cons 1 (-g.shift) := /-impl-/ by
  rw [skyFrame_norm hg]
  apply X.ext_tail
  · simp [hg.normal_zero, hg.lapse_pos.ne']
  · simp [hg.normal_tail, smul_smul, hg.lapse_pos.ne']

lemma skyFrame_mv (t : ℝ) (p : X 3) :
    g.skyFrame.mv (X.cons t p) =
      X.cons t (g.skyFrame.slice.mv p - t • g.shift) := /-impl-/ by
  apply X.ext_tail
  · change g.skyFrame 0 ⬝ᵥ _ = _
    rw [hg.skyFrame_time, dtCov_dot, X.cons_zero, X.cons_zero]
  · have he : g.skyFrame.tp 0 = X.cons 1 (-g.shift) := by
      rw [← hg.skyFrame_normal]
      exact funext fun i => (mv_axis_apply g.skyFrame 0 i).symm
    rw [mv_tail_split, he]
    simp [sub_eq_neg_add]

lemma skyFrame_pull : g.pull g.skyFrame = g.lapse^2 • mink 3 := /-impl-/ by
  rw [← hg.pull_coframe_inv]
  simp only [skyFrame, Mat.pull, tp_smul, mm_smul, smul_mm, smul_smul, sq]

lemma skyFrame_smul {a : ℝ} (ha : 0 < a) : (a • g).skyFrame = g.skyFrame := /-impl-/ by
  rw [skyFrame, skyFrame, Mat.lapse_smul ha, hg.coframe_smul ha, Mat.inv_smul, smul_smul]
  congr 1
  field_simp

lemma skyQ_frame (d : X 3) :
    g.skyFrame.tp.mv (g.skyQ d) = X.cons 1 (-d) := /-impl-/ by
  rw [Mat.skyQ, tp_inv, mv_inv_mv]
  exact (det_tp _).trans_ne hg.skyFrame_det.ne'

private lemma slice_tp : g.skyFrame.slice.tp.det ≠ 0 := /-impl-/
  (det_tp _).trans_ne hg.skyFrame_slice.ne'

lemma skyMom (d : X 3) :
    g.skyMom d = g.skyFrame.slice.inv.tp.mv d := /-impl-/ by
  rw [tp_inv]
  apply mv_injective (slice_tp hg)
  rw [mv_inv_mv (slice_tp hg)]
  have h := congrArg X.tail (hg.skyQ_frame d)
  rw [mv_tail_split, tp_tp, hg.skyFrame_time, show X.tail dtCov = (0 : X 3) by
    funext i; simp [X.tail_apply, dtCov]] at h
  rw [Mat.skyMom, X.tail_neg]
  simpa using! congrArg Neg.neg h

private lemma frame_skyMom (d : X 3) : g.skyFrame.slice.tp.mv (g.skyMom d) = d := /-impl-/ by
  rw [skyMom hg, tp_inv, mv_inv_mv (slice_tp hg)]

lemma skyMom_ne (hd : d ≠ 0) : g.skyMom d ≠ 0 := /-impl-/ by
  intro h
  exact hd (by rw [← frame_skyMom hg d, h, mv_zero])

lemma skyQ_reg (d : X 3) :
    CAt ⊤ (fun p : Mat 4 × X 3 => p.1.skyQ p.2) (g, d) := /-impl-/ by
  have hf : CAt ⊤ (fun p : Mat 4 × X 3 => p.1.skyFrame) (g, d) :=
    hg.skyFrame_reg.comp (f := Prod.fst) (g, d) contDiffAt_fst
  apply ((hf.matInv hg.skyFrame_det.ne').tp.mv)
  exact c_cons contDiffAt_const contDiffAt_snd.neg

lemma skyMom_reg (d : X 3) :
    CAt ⊤ (fun p : Mat 4 × X 3 => p.1.skyMom p.2) (g, d) := /-impl-/ by
  exact (hg.skyQ_reg d).neg.xtail

lemma raw_mem (hd : d ≠ 0) : Sky.raw g d ∈ shell 3 := /-impl-/
  ang_mem (hg.skyMom_ne hd)

private lemma tp_ne (hv : v ≠ 0) : g.skyFrame.slice.tp.mv v ≠ 0 := /-impl-/
  fun h => hv (mv_injective (slice_tp hg) (h.trans (mv_zero _).symm))

lemma label_mem (hv : v ≠ 0) : Sky.label g v ∈ shell 3 := /-impl-/
  ang_mem (tp_ne hg hv)

lemma label_skyMom (d : X 3) : Sky.label g (g.skyMom d) = ang d := /-impl-/ by
  rw [Sky.label, frame_skyMom hg]

lemma skyMom_label (v : X 3) : g.skyMom (Sky.label g v) =
    (len (g.skyFrame.slice.tp.mv v))⁻¹ • v := /-impl-/ by
  rw [Sky.label, ang, skyMom hg, mv_smul, tp_inv, inv_mv_mv (slice_tp hg)]

lemma raw_label (v : X 3) : Sky.raw g (Sky.label g v) = ang v := /-impl-/ by
  rw [Sky.raw, skyMom_label hg]
  by_cases hv : v = 0
  · simp [hv]
  exact ang_smul (inv_pos.mpr (len_pos.mpr (tp_ne hg hv))) _

lemma label_raw (d : X 3) : Sky.label g (Sky.raw g d) = ang d := /-impl-/ by
  rw [Sky.raw, ang, Sky.label, mv_smul, frame_skyMom hg]
  by_cases hd : d = 0
  · simp [hd]
  exact ang_smul (inv_pos.mpr (len_pos.mpr (hg.skyMom_ne hd))) _

lemma raw_reg (hd : d ≠ 0) :
    CAt ⊤ (fun p => Sky.raw p.1 p.2) (g, d) := /-impl-/
  (hg.skyMom_reg d).thenPost (contDiffAt_ang (hg.skyMom_ne hd))

lemma label_reg (hv : v ≠ 0) :
    CAt ⊤ (fun p => Sky.label p.1 p.2) (g, v) := /-impl-/ by
  have hf : CAt ⊤ (fun p : Mat 4 × X 3 => p.1.skyFrame.slice) (g, v) :=
    (slice_reg _).comp _ (hg.skyFrame_reg.comp (f := Prod.fst) (g, v) contDiffAt_fst)
  exact (hf.tp.mv contDiffAt_snd).thenPost (contDiffAt_ang (tp_ne hg hv))

lemma skyVec_time (d : X 3) : g.skyVec d 0 = 1 := /-impl-/ by
  rw [Mat.skyVec, hg.skyFrame_mv, X.cons_zero]

lemma skyVec_lightlike (hd : d ∈ shell 3) :
    Lightlike g dtCov (g.skyVec d) := /-impl-/ by
  refine ⟨?_, by rw [dtCov_dot, hg.skyVec_time]; exact zero_lt_one⟩
  rw [Mat.skyVec, ← pull_bil, hg.skyFrame_pull, smul_bil, mink_bil]
  simp [← len_sq_dot, show len d = 1 from hd]

lemma skyQ_normal (d : X 3) : g.skyQ d ⬝ᵥ X.cons 1 (-g.shift) = 1 := /-impl-/ by
  rw [← hg.skyFrame_normal, ← dot_tp_mv, hg.skyQ_frame, dtCov_dot, X.cons_zero]

lemma skyQ_ne (d : X 3) : g.skyQ d ≠ 0 := /-impl-/ by
  intro h
  have he := hg.skyQ_normal d
  rw [h, zero_dotProduct] at he
  exact zero_ne_one he

lemma skyQ_raise (d : X 3) : g.inv.mv (g.skyQ d) =
    (-(g.lapse^2)⁻¹) • g.skyVec d := /-impl-/ by
  apply mv_injective hg.lorentz.det
  apply mv_injective ((det_tp _).trans_ne hg.skyFrame_det.ne')
  rw [mv_inv_mv hg.lorentz.det, hg.skyQ_frame, mv_smul, mv_smul, skyVec, ← mm_mv g, ← mm_mv, ← Mat.pull,
    hg.skyFrame_pull, smul_mv, mink_mv, X.cons_zero, X.tail_cons]
  rw [smul_smul, neg_mul, inv_mul_cancel₀ (pow_ne_zero _ hg.lapse_pos.ne'), neg_smul, one_smul]
  simp [← X.cons_neg]

lemma skyQ_null (hd : d ∈ shell 3) : g.inv.bil (g.skyQ d) (g.skyQ d) = 0 := /-impl-/ by
  rw [bil_eq_dot, hg.skyQ_raise, dotProduct_smul, skyVec, ← dot_tp_mv, hg.skyQ_frame, X.dot_cons]
  simp [← len_sq_dot, show len d = 1 from hd]

lemma skyQ_pos (hd : d ∈ shell 3) {w : X 4} (hw : Timelike g dtCov w) :
    0 < g.skyQ d ⬝ᵥ w := /-impl-/ by
  have h := hg.skyVec_lightlike hd
  rw [dotProduct_comm, ← hg.lorentz.isMetric.bil_inv_mv_right, hg.skyQ_raise, bil_smul_right]
  exact mul_pos_of_neg_of_neg
    (neg_lt_zero.mpr (inv_pos.mpr (pow_pos hg.lapse_pos _)))
    (hg.bil_neg hw h.future h.ne)

lemma cov_skyMom (hd : d ∈ shell 3) :
    cov g 0 (g.skyMom d) = -g.skyQ d := /-impl-/ by
  apply cov_tail hg
  · simp [hg.skyQ_null hd]
  · simp [hg.skyQ_raise, hg.skyVec_time]
    exact sq_nonneg _

lemma clock_skyMom (hd : d ∈ shell 3) :
    clock g 0 (g.skyMom d) = g.lapse^2 := /-impl-/ by
  rw [clock_eq hg, vel, hg.cov_skyMom hd, mv_neg, hg.skyQ_raise]
  simp [hg.skyVec_time]

lemma skyVec_eq (hd : d ∈ shell 3) :
    g.skyVec d = clock g 0 (g.skyMom d) • vel g 0 (g.skyMom d) := /-impl-/ by
  rw [hg.clock_skyMom hd, vel, hg.cov_skyMom hd, mv_neg, hg.skyQ_raise, smul_neg, smul_smul,
    mul_neg, mul_inv_cancel₀ (pow_ne_zero _ hg.lapse_pos.ne'), neg_smul, one_smul, neg_neg]

end Oriented

variable {k : ℕ∞} {G : X 4 → Mat 4} {p : X 4} {d : X 3} {t : ℝ}

namespace StageRay

lemma ray_deriv {s : ℝ} {z : Phase 3} (h : Flows G 0 s t z) :
    let w := flow G 0 s t z
    let g := G (event t w)
    HasDerivAt (fun u => event u (flow G 0 s u z)) (clock g 0 w.2 • vel g 0 w.2) t := /-impl-/ by
  have hd : HasDerivAt (fun u => event u (flow G 0 s u z))
      (event 1 (rhs G 0 t (flow G 0 s t z))) t :=
    (hasDerivAt_id _).xcons h.hasDerivAt.fst
  rw [h.good.base] at hd
  exact hd

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s r : E → ℝ} {z : E → Phase 3} {x : E}

/-- Contact identity for families with both start and observation times moving. -/
lemma ray_contact (hs : DifferentiableAt ℝ s x) (hr : DifferentiableAt ℝ r x)
    (hz : DifferentiableAt ℝ z x) (h : Flows G 0 (s x) (r x) (z x)) (v : E) :
    let w := fun y => flow G 0 (s y) (r y) (z y)
    cov (G (event (r x) (w x))) 0 (w x).2 ⬝ᵥ fderiv ℝ (fun y => event (r y) (w y)) x v =
      cov (G (event (s x) (z x))) 0 (z x).2 ⬝ᵥ fderiv ℝ (fun y => event (s y) (z y)) x v := /-impl-/ by
  intro w
  obtain ⟨hw, c⟩ := flow_theta hs hr hz h
  exact (momentum_event G hr hw v).trans ((c v).trans (momentum_event G hs hz v).symm)

end StageRay

namespace Sky

lemma event_phase (G : X 4 → Mat 4) (p : X 4) (d : X 3) :
    event (p 0) (phase G p d) = p := /-impl-/ X.cons_tail _

lemma phase_label {z : Phase 3} (hg : Temporal (G (event t z))) (hz : z.2 ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ phase G (event t z) (label (G (event t z)) z.2) = Ray.dil r z := /-impl-/
  ⟨_, inv_pos.mpr (len_pos.mpr (Oriented.tp_ne hg hz)),
    Prod.ext (X.tail_cons t z.1) (hg.skyMom_label _)⟩

lemma phase_reg (hg : TemporalAt k G p) (d : X 3) :
    CAt k (fun y => phase G y.1 y.2) (p, d) := /-impl-/ by
  have t := hg.temporal
  have h₁ : CAt k (fun y : X 4 × X 3 => G y.1) (p, d) :=
    hg.1.comp (f := Prod.fst) (p, d) contDiffAt_fst
  exact (c_tail contDiffAt_fst).prodMk
    (CAt.thenPost (h₁.prodMk contDiffAt_snd) ((t.skyMom_reg d).lower le_top))

section
variable (hg : TemporalAt 2 G p) (hd : d ∈ shell 3)
include hg hd

lemma good : Ray.Good G 0 (p 0) (phase G p d) := /-impl-/ by
  rw [good_null, event_phase]
  exact ⟨hg, hg.temporal.skyMom_ne (ne_zero_of_mem_shell hd)⟩

set_option linter.unusedSectionVars false in -- uniform API; does not need hg hd
lemma ride_self : ride G p d (p 0) = phase G p d := /-impl-/ flow_self

lemma hit_self : hit G p d (p 0) = p := /-impl-/ by
  rw [hit, ride_self hg hd, event_phase]

lemma q_self : q G p d (p 0) = (G p).skyQ d := /-impl-/ by
  rw [q, hit_self hg hd, ride_self hg hd, phase, hg.temporal.cov_skyMom hd, neg_neg]

lemma tangent : HasDerivAt (hit G p d) ((G p).skyVec d) (p 0) := /-impl-/ by
  have h := ray_deriv (good hg hd).flows
  dsimp only at h
  rw [flow_self, event_phase] at h
  rw [hg.temporal.skyVec_eq hd]
  exact h
end

variable (hf : Flows G 0 (p 0) t (phase G p d))
include hf

lemma metric : TemporalAt 2 G (hit G p d t) := /-impl-/ hf.good.metric

lemma q_sign : (G (hit G p d t)).inv.mv (q G p d t) 0 < 0 := /-impl-/ by
  rw [q, Mat.mv_neg, Pi.neg_apply]
  exact neg_lt_zero.mpr hf.good.velocity_pos

lemma q_ne : q G p d t ≠ 0 := /-impl-/ by
  intro h
  have ht := q_sign hf
  rw [h, Mat.mv_zero] at ht
  exact (lt_irrefl _) ht

lemma q_null :
    (G (hit G p d t)).inv.bil (q G p d t) (q G p d t) = 0 := /-impl-/ by
  rw [q, Mat.bil_neg_left, Mat.bil_neg_right, neg_neg]
  have he := inv_bil_cov hf.good.metric.2.self_of_nhds hf.good.rad.le
  exact he.trans (neg_zero)

private lemma depart : TemporalAt 2 G p := /-impl-/ by
  simpa only [event_phase] using hf.start.metric

omit hf in
private lemma send_reg (hp : TemporalAt k G p) :
    CAt k (fun y : X 4 × X 3 × ℝ => phase G y.1 y.2.1) (p, d, t) := /-impl-/
  (phase_reg hp d).comp (f := fun y => (y.1, y.2.1)) (p, d, t)
    (contDiffAt_fst.prodMk contDiffAt_snd.fst)

lemma contact (hd : d ∈ shell 3) (v : X 4 × X 3 × ℝ) :
    q G p d t ⬝ᵥ fderiv ℝ (fun y => hit G y.1 y.2.1 y.2.2) (p, d, t) v =
      (G p).skyQ d ⬝ᵥ v.1 := /-impl-/ by
  have hp := depart hf
  have hs : CAt 1 (fun y : X 4 × X 3 × ℝ => y.1 0) (p, d, t) := c_head contDiffAt_fst
  have he := ray_contact hs.diff1 differentiableAt_snd.snd
    (send_reg (hp.of_le (by decide))).diff1 hf v
  dsimp only at he
  simp only [event_phase] at he
  rw [q, neg_dotProduct]
  refine (congrArg Neg.neg he).trans ?_
  rw [phase, hp.temporal.cov_skyMom hd, neg_dotProduct, neg_neg, fderiv_fst]
  rfl

variable (hk : ∀ u ∈ uIcc (p 0) t, CAt (k + 1) G (hit G p d u))
include hk

lemma ride_reg :
    CAt k (fun y => ride G y.1 y.2.1 y.2.2) (p, d, t) := /-impl-/ by
  have hp := hk _ left_mem_uIcc
  rw [hit, ride, flow_self, event_phase] at hp
  have hp' : TemporalAt k G p := ⟨hp.lower le_self_add, (depart hf).2⟩
  exact CAt.thenPost
    ((c_head contDiffAt_fst).prodMk (contDiffAt_snd.snd.prodMk (send_reg hp')))
    (hf.reg_of hk (fun _ _ => contDiffAt_const))

lemma hit_reg :
    CAt k (fun y => hit G y.1 y.2.1 y.2.2) (p, d, t) := /-impl-/
  c_cons contDiffAt_snd.snd (ride_reg hf hk).fst

lemma q_reg :
    CAt k (fun y => q G y.1 y.2.1 y.2.2) (p, d, t) := /-impl-/ by
  have hr := (hit_reg hf hk).thenPost ((hk _ right_mem_uIcc).lower le_self_add)
  exact (CAt.thenPost (hr.prodMk ((CAt.const 0).prodMk (ride_reg hf hk).snd))
    ((cov_reg hf.good.metric.temporal hf.good.rad).lower le_top)).neg

end Sky

namespace Axis

section
variable (a : Axis)

lemma pos_time (t : ℝ) : a.pos t 0 = t := /-impl-/ rfl

lemma lab_time (x : X 4) : a.lab x 0 = x 0 := /-impl-/ rfl

lemma localize_time (x : X 4) : a.localize x 0 = x 0 := /-impl-/ rfl

lemma lab_zero (t : ℝ) : a.lab (X.cons t 0) = a.pos t := /-impl-/ by
  simp [lab, pos]

lemma localize_pos (t : ℝ) : a.localize (a.pos t) = X.cons t 0 := /-impl-/ by
  simp [localize, pos]

end

set_option linter.unusedVariables false in -- preserve API; no regularity needed
lemma pos_atPoint (hg : TemporalAt 2 G p) : (atPoint G p).pos (p 0) = p := /-impl-/ by
  simp [atPoint, pos]

-- begin internal

private def vector (G : X 4 → Mat 4) (t : ℝ) (x : X 3) := -(G (X.cons t x)).shift

private lemma vector_reg {x : X 3} (hg : TemporalAt ⊤ G (X.cons t x)) :
    CAt ⊤ (Function.uncurry (vector G)) (t, x) :=
  ((c_cons contDiffAt_fst contDiffAt_snd).thenPost hg.1 |>.thenPost hg.temporal.shift_reg).neg

private lemma vector_flow {x : X 3} (hg : TemporalAt ⊤ G (X.cons t x)) :
    Ode.Flows (vector G) t t x :=
  (Ode.regular_of_contDiffAt (vector_reg hg) (by decide)).flows

-- end internal

lemma good_atPoint (hg : ∀ᶠ x in 𝓝 p, TemporalAt ⊤ G x) :
    (atPoint G p).GoodAt G (p 0) := /-impl-/ by
  have hp := hg.self_of_nhds
  have hf := vector_flow ((X.cons_tail p).symm ▸ hp)
  constructor
  · rwa [pos_atPoint (hp.of_le le_top)]
  · exact (Ode.isOpen_flows.eventually_mem hf).mono fun _ hu => Ode.Flows.hasDerivAt hu
  · exact .of_forall fun _ => rfl

namespace GoodAt
variable {a : Axis}

section
variable (ha : a.GoodAt G t)
include ha

lemma at_pos : TemporalAt ⊤ G (a.pos t) := /-impl-/ ha.metric.self_of_nhds

lemma vel :
    HasDerivAt a.pos (X.cons 1 (-(G (a.pos t)).shift)) t := /-impl-/
  (hasDerivAt_id _).xcons ha.path.self_of_nhds

lemma near : ∀ᶠ u in 𝓝 t, a.GoodAt G u := /-impl-/ by
  filter_upwards [ha.vel.continuousAt.eventually (eventually_eventually_nhds.mpr ha.metric),
    eventually_eventually_nhds.mpr ha.path, eventually_eventually_nhds.mpr ha.frame]
  exact fun _ hm hp hf => ⟨hm, hp, hf⟩

-- begin internal

private lemma path_eq : a.path =ᶠ[𝓝 t] (fun u => Ode.flow (vector G) t u (a.path t)) := by
  have hf := vector_flow ha.at_pos
  obtain ⟨lo, hi, ht, he⟩ := mem_nhds_iff_exists_Ioo_subset.mp ha.path
  filter_upwards [Ode.isOpen_flows.eventually_mem hf, isOpen_Ioo.eventually_mem ht] with u hu hu'
  exact (Ode.Flows.flow_of_sol hu
    (fun v hv => (he (OrdConnected.uIcc_subset inferInstance ht hu' hv)).hasDerivWithinAt) rfl).symm

-- end internal

lemma path_reg : CAt ⊤ a.path t := /-impl-/ by
  have hf := vector_flow ha.at_pos
  have hr := hf.contDiffAt (k := ⊤) (by simpa using vector_reg ha.at_pos)
  have he : CAt ⊤ (fun u => Ode.flow (vector G) t u (a.path t)) t :=
    CAt.thenPost (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const) :
      CAt ⊤ (fun u => (t, u, a.path t)) t) hr
  exact he.congr_of_eventuallyEq ha.path_eq

lemma pos_reg : CAt ⊤ a.pos t := /-impl-/ c_cons contDiffAt_id ha.path_reg

lemma frame_reg : CAt ⊤ a.frame t := /-impl-/ by
  have hg := ha.at_pos
  have hr := ((ha.pos_reg.thenPost hg.1).thenPost hg.temporal.skyFrame_reg).thenPost (Mat.slice_reg _)
  exact hr.congr_of_eventuallyEq ha.frame

lemma frame_det : 0 < (a.frame t).det := /-impl-/ by
  rw [ha.frame.self_of_nhds]
  exact ha.at_pos.temporal.skyFrame_slice

lemma timelike :
    Timelike (G (a.pos t)) dtCov (deriv a.pos t) := /-impl-/ by
  have hg := ha.at_pos.temporal
  rw [ha.vel.deriv, ← hg.skyFrame_normal, Oriented.skyFrame_norm hg]
  exact hg.normal_timelike.smul hg.lapse_pos

/-- Any axis through that vertex has the same germ. -/
lemma germ {b : Axis} (hb : b.GoodAt G t) (he : a.pos t = b.pos t) :
    a.path =ᶠ[𝓝 t] b.path ∧ a.frame =ᶠ[𝓝 t] b.frame := /-impl-/ by
  have e : a.path t = b.path t := by simpa [pos] using congrArg X.tail he
  have hp := ha.path_eq
  rw [e] at hp
  have h := hp.trans hb.path_eq.symm
  refine ⟨h, ?_⟩
  filter_upwards [h, ha.frame, hb.frame] with u hu h₁ h₂
  rw [h₁, h₂, pos, pos, hu]

end

section
variable {x : X 4} (ha : a.GoodAt G (x 0))
include ha

-- begin internal

omit ha in
private lemma head : CAt ⊤ (fun y => y 0) x := c_head contDiffAt_id

-- end internal

lemma lab_reg : CAt ⊤ a.lab x := /-impl-/ by
  exact c_cons head ((head.thenPost ha.path_reg).add
    ((head.thenPost ha.frame_reg).mv X.contDiff_tail.contDiffAt))

lemma localize_reg : CAt ⊤ a.localize x := /-impl-/ by
  exact c_cons head (((head.thenPost ha.frame_reg).matInv ha.frame_det.ne').mv
    (X.contDiff_tail.contDiffAt.sub (head.thenPost ha.path_reg)))

lemma lab_localize : a.lab (a.localize x) = x := /-impl-/ by
  simp [lab, localize, Mat.mv_inv_mv ha.frame_det.ne']

lemma localize_lab : a.localize (a.lab x) = x := /-impl-/ by
  simp [lab, localize, Mat.inv_mv_mv ha.frame_det.ne']

lemma lab_comp : a.lab ∘ a.localize =ᶠ[𝓝 x] id := /-impl-/
  (head.continuousAt.eventually ha.near).mono fun _ hu => lab_localize hu

lemma lab_map : (𝓝 x).map a.lab = 𝓝 (a.lab x) := /-impl-/ by
  have hb : a.GoodAt G (a.lab x 0) := ha
  exact le_antisymm ha.lab_reg.continuousAt (le_map_of_right_inverse hb.lab_comp
    (by simpa only [ha.localize_lab] using hb.localize_reg.continuousAt.tendsto))

lemma jac_pair :
    (jac a.lab (a.localize x)).mm (jac a.localize x) = Mat.one 4 := /-impl-/
  have hb : a.GoodAt G (a.localize x 0) := ha
  jac_left_inv (hb.lab_reg.diff le_top) (ha.localize_reg.diff le_top) ha.lab_comp

end

variable (ha : a.GoodAt G t)
include ha

lemma jac_lab : jac a.lab (X.cons t 0) = (G (a.pos t)).skyFrame := /-impl-/ by
  apply Mat.ext_mv
  intro v
  have m := Moves.id (X.cons t (0 : X 3)) v
  have h := m.apply 0
  rw [X.cons_zero] at h
  have mF := h.trans (.of_diff (ha.frame_reg.diff le_top))
  have mp := h.deriv ha.path.self_of_nhds
  unfold lab
  rw [jac_mv, (h.cons (mp.add (PathEst.moves_mv mF m.tail))).velocity,
    X.tail_cons, Mat.mv_zero, add_zero, ha.frame.self_of_nhds]
  simpa [smul_neg, sub_eq_neg_add] using
    (ha.at_pos.temporal.skyFrame_mv (v 0) v.tail).symm

lemma jac_localize :
    jac a.localize (a.pos t) = (G (a.pos t)).skyFrame.inv := /-impl-/ by
  have hb : a.GoodAt G (a.pos t 0) := ha
  simpa only [localize_pos, ha.jac_lab] using (Mat.inv_eq_right_inv hb.jac_pair).symm

end GoodAt

lemma mem_lab {a : Axis} {s : Set (X 4)} (h : ∀ x ∈ s, a.GoodAt G (x 0)) :
    p ∈ a.lab '' s ↔ a.localize p ∈ s := /-impl-/ by
  constructor
  · rintro ⟨x, hx, rfl⟩; rwa [(h x hx).localize_lab]
  · intro hp
    have ha : a.GoodAt G (p 0) := h (a.localize p) hp
    exact ⟨_, hp, ha.lab_localize⟩

end Axis

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
