module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Train.Train
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Probe -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinLocality -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Train.Proof.Carriage -- internal
import Mathlib.MeasureTheory.Function.L2Space -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereArea -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import Mathlib.Analysis.Convex.Measure -- internal
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric

-- internal

/-!
# Exterior tube estimate ([V] N4.1)

Main result `retarded`.
We bootstrap the a priori constant in weighted L², using density and
one step of Neumann series once we have the parametrix. No completeness
or actual construction of solutions in energy spaces is needed.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Train

set_option autoImplicit false
open scoped Accelerate FastAdditive

open Extensions

open ER Wave Set MeasureTheory

-- begin internal

namespace Proof
open _root_.Filter
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem scalar {a b d t : ℝ} (ha : 0 < a) (hd : 0 ≤ d) (h : 1 ≤ d^2 * (2*a)) (ht : 0 ≤ t) :
    norm2 (volume.restrict (Ioc 0 t)) (fun r => Real.exp (a*r+b)) ≤ d * Real.exp (a*t+b) := by
  have deriv (x : ℝ) :
      HasDerivAt (fun r => Real.exp (a*r+b)^2 / (2*a)) (Real.exp (a*x+b)^2) x := by
    refine (((((hasDerivAt_id' x).const_mul a).add_const b).exp.pow 2).div_const
      (2*a)).congr_deriv ?_
    norm_num
    field_simp
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [norm2_sq]
  simp only [Real.norm_eq_abs, sq_abs, ← intervalIntegral.integral_of_le ht]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => deriv x)
    ((by fun_prop : Continuous _).intervalIntegrable ..)]
  apply le_trans (sub_le_self _ (by positivity))
  rw [div_le_iff₀ (by positivity), mul_pow]
  rw [mul_right_comm]
  exact le_mul_of_one_le_left (sq_nonneg _) h

theorem compact (R t) : IsCompact (cylinder R t) := room_compact ..

section
variable {R T : ℝ} {u v : TenF}

theorem outer (hu : Candidate R T u) (hT : 0 < T) {x}
    (hx : x ∈ slab T) (ho : x ∉ Cyl.tube R) (g : TenF) :
    first u x = 0 ∧ princ g u x = 0 :=
  first_off hT (fun y hy ho => hu.support y hy (not_le.mp ho)) hx ho (hu.reg x hx) g

theorem slice_first (hu : Candidate R T u) (hT : 0 < T) {t} (ht : t ∈ Icc 0 T) :
    Continuous (slice (first u) t) ∧ MemLp (slice (first u) t) 2 := by
  have hc : Continuous (slice (first u) t) :=
    (first_continuousOn (hu.reg.lower (by decide))).comp_continuous
      (X.continuous_cons.comp (continuous_const.prodMk continuous_id')) (fun _ => ht)
  refine ⟨hc, hc.memLp_of_hasCompactSupport ?_⟩
  refine HasCompactSupport.of_support_subset_isCompact (Cyl.ball_compact R) fun y hy => ?_
  by_contra hr
  exact hy (outer hu hT (x := X.cons t y) ht hr 0).1

theorem first_add {x} (hu : CAt 2 u x) (hv : CAt 2 v x) :
    first (u+v) x = first u x + first v x :=
  (jet_congr .rfl (pd_add _ (hu.diff (by decide)) (hv.diff (by decide)))).trans
    (jet_add (hu.lower (by decide)) (hv.lower (by decide)) ..)

theorem first_mul {x} (hu : CAt 2 u x) (c : ℝ) :
    first (c • u) x = c • first u x :=
  let L := c • ContinuousLinearMap.id ℝ (Ten ℝ)
  (jet_congr .rfl (pd_clm _ L (hu.diff (by decide)))).trans (jet_clm L (hu.lower (by decide)) _)

theorem cand_add (hT : 0 < T) (hu : Candidate R T u) (hv : Candidate R T v) :
    Candidate R T (u+v) where
  reg x hx := (hu.reg x hx).add (hv.reg x hx)
  support x hx hr := by rw [Pi.add_apply, hu.support x hx hr, hv.support x hx hr, add_zero]
  data x hx := by
    have hi : x ∈ slab T := show x 0 ∈ Icc 0 T by rw [hx]; exact left_mem_Icc.mpr hT.le
    change first (u+v) x none = 0 ∧ first (u+v) x (some 0) = 0
    rw [first_add (hu.reg x hi) (hv.reg x hi)]
    simp [first, hu.data x hx, hv.data x hx]

theorem cand_mul (hT : 0 < T) (hu : Candidate R T u) (c : ℝ) :
    Candidate R T (c • u) where
  reg x hx := contDiffAt_const.smul (hu.reg x hx)
  support x hx hr := by rw [Pi.smul_apply, hu.support x hx hr, smul_zero]
  data x hx := by
    have hi : x ∈ slab T := show x 0 ∈ Icc 0 T by rw [hx]; exact left_mem_Icc.mpr hT.le
    change first (c • u) x none = 0 ∧ first (c • u) x (some 0) = 0
    rw [first_mul (hu.reg x hi)]
    simp [first, hu.data x hx]

end

structure Problem where
  H : ℝ
  T : ℝ
  R : ℝ
  b : TenF
  g : TenF
  r : Frozen
  s : Frozen
  P : TenF → TenF
  ps : Finset Packet

namespace Problem
variable (p : Problem)

abbrev D := cylinder p.R p.T
abbrev Try := Candidate p.R p.T

def Q := comparison p.P p.b p.g p.r p.s
def diff (u : TenF) := pot p.r p.b u - pot p.s p.g u

theorem compare (u) : p.Q u = p.P u + -(p.diff u) := by
  unfold Q comparison diff
  abel

def A (x : X 4) := (wp (p.g x)).ell
def w : Weight := ⟨-p.H⁻¹, -p.T/p.H⟩
abbrev N (f : X 4 → E) := p.w.N p.D f
def factor (t : ℝ) := Real.exp (p.H⁻¹ * t + -p.T/p.H)

theorem factor_pos (t) : 0 < p.factor t := Real.exp_pos _
theorem last : p.factor p.T = 1 := by
  unfold factor
  rw [show _ + -p.T/p.H = (0 : ℝ) by ring, Real.exp_zero]

theorem slide (t) (f : X 4 → E) :
    p.factor t * normWT p.R t p.H f = p.w.N (cylinder p.R t) f := by
  have e (x : X 4) : p.factor t * Real.exp ((x 0 - t) / p.H) = p.w.val x := by
    rw [factor, Weight.val, w, ← Real.exp_add]
    congr 1
    dsimp
    ring
  simpa only [normWT, Weight.N, Retarded.wn, smul_smul, e, Real.norm_of_nonneg (p.factor_pos _).le] using
    (norm2_const_smul (μ := volume.restrict (cylinder p.R t))
      (f := fun x => Real.exp ((x 0 - t) / p.H) • f x) (p.factor t)).symm

theorem terminal (f : X 4 → E) : normWT p.R p.T p.H f = p.N f := by
  simpa only [p.last, one_mul] using p.slide p.T f

theorem sub {t} (ht : t ≤ p.T) : cylinder p.R t ⊆ p.D :=
  inter_subset_inter (fun _ hx => Icc_subset_Icc_right ht hx) Subset.rfl

/-- Pay for the spacetime norm from a slice bound growing
exponentially at any rate. -/
theorem sliced {f : X 4 → E} (hf : ContinuousOn f p.D)
    {a b d t M : ℝ} (ha : 0 < a) (hd : 0 ≤ d) (hc : 1 ≤ d^2 * (2*a))
    (hm : 0 ≤ M) (ht : t ∈ Icc 0 p.T)
    (h : ∀ r ∈ Ioc 0 p.T,
      p.factor r * norm2 (volume.restrict (Cyl.ball p.R)) (slice f r) ≤ M * Real.exp (a*r+b)) :
    p.w.N (cylinder p.R t) f ≤ M * (d * Real.exp (a*t+b)) := by
  have keep : MeasurePreserving (fun x : ℝ × X 3 => X.cons x.1 x.2)
      ((volume.restrict (Ioc 0 t)).prod (volume.restrict (Cyl.ball p.R)))
      (volume.restrict (cylinder p.R t)) := by
    rw [restrict_Ioc_eq_restrict_Icc, Measure.prod_restrict]
    exact (volume_cons 3).restrict_preimage (compact ..).measurableSet
  have hl := p.w.lp (compact ..) (hf.mono (p.sub ht.2))
  rw [Weight.N, Retarded.wn, ← norm2_comp keep hl.aestronglyMeasurable]
  refine (norm2_prod (hl.comp_measurePreserving keep)).trans_le ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (scalar ha hd hc ht.1) hm)
  refine norm2_le_mul_ae hm ?_ ?_
  · rw [restrict_Ioc_eq_restrict_Icc]
    exact memLp_compact isCompact_Icc (by fun_prop)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have e y : p.w.val (X.cons r y) = p.factor r := by simp [w, Weight.val, factor]
    rw [Real.norm_of_nonneg (norm2_nonneg ..), Real.norm_of_nonneg (Real.exp_pos _).le]
    simp only [Function.comp_apply, e, norm2_const_smul, Real.norm_of_nonneg (p.factor_pos _).le]
    exact h r ⟨hr.1, hr.2.trans ht.2⟩

abbrev hall (k : ℝ) := cylinder (p.R+100/k) p.T

def desk (v : TenF) : Desk where
  toScene := ⟨0, p.T, p.R, p.A, v⟩
  w := p.w
  D := p.D
  b := p.b
  g := p.g
  r := p.r
  s := p.s
  H := p.H
  shore := True
  e := p.diff v

def main (v : TenF) (x : X 4) := principal (p.A x) v x

structure Base (k : ℝ) : Prop extends Supported k p.H p.R p.T p.b p.g p.r p.s p.P p.ps where
  large : 1 ≤ k
  overhead : 1 ≤ p.H

structure Cert (k : ℝ) : Prop extends p.Base k where
  ample : 8*p.H^2 ≤ k
  cost : ∀ u, ∀ x ∈ p.D, ‖p.diff u x‖ ≤ k * ‖u x‖
  cheap : ∀ u, ∀ x ∈ p.D, (∀ q ∈ p.ps, x ∉ q.image) →
    ‖p.diff u x‖ ≤ gain k * ‖u x‖

structure Source (f : TenF) : Prop where
  smooth : Cpt f
  support : tsupport f ⊆ interior p.D
  bound : p.N f ≤ 1

def Parametrix (k : ℝ) :=
  ∀ f, p.Source f → ∃ u, p.Try u ∧ p.N (first u) ≤ k ∧ p.N (p.P u - f) ≤ 1/10

variable {p} {u v f : TenF} {k : ℝ}

namespace Base
variable (h : p.Base k)
include h

theorem pos : 0 < p.H := zero_lt_one.trans_le h.overhead
theorem kpos : 0 < k := zero_lt_one.trans_le h.large

theorem include_hall : p.D ⊆ p.hall k :=
  (p.desk 0).inclusion h.kpos

theorem safe (x) (hx : x ∈ p.D) : Safe (p.g x) p.H := (h.buffer x (h.include_hall hx)).2

theorem reference : Well p.b p.r p.D :=
  ⟨fun x hx => (h.ref x hx).1.smooth, fun x hx => (h.ref x hx).2.temporal, h.settings.1⟩

theorem well : Well p.g p.s p.D :=
  ⟨h.reg, fun x hx => (h.safe x hx).temporal, h.settings.2⟩

theorem regular : COn 1 p.A (p.hall k) := by
  intro x hx
  obtain ⟨ha, hb⟩ := h.buffer x hx
  exact ((WP.cAt_ell _).lower le_top).comp _
    (((wp_cAt hb.temporal).lower le_top).comp _ ha.smooth)

theorem diff_cts (hu : p.Try u) : ContinuousOn (p.diff u) p.D :=
  have hc : ContinuousOn u p.D := hu.reg.continuousOn.mono inter_subset_left
  (h.reference.pot_cts hc).sub (h.well.pot_cts hc)

omit h in
theorem cts (hu : p.Try u) : ContinuousOn (first u) p.D :=
  (first_continuousOn (hu.reg.lower (by decide))).mono inter_subset_left

theorem add (hu : p.Try u) (hv : p.Try v) :
    EqOn (p.P (u+v)) (p.P u + p.P v) p.D := by
  intro x hx
  apply (sub_eq_iff_eq_add).mp
  rw [← Pi.sub_apply, ← h.sub _ _ (cand_add h.time hu hv) hv hx, add_sub_cancel_right]

omit h in
theorem pay_add (hu : p.Try u) (hv : p.Try v) :
    p.N (first (u+v)) ≤ p.N (first u) + p.N (first v) :=
  (p.w.congr (compact ..) (fun _ hx => first_add (hu.reg _ hx.1) (hv.reg _ hx.1))).trans_le
    (p.w.add_le (compact ..) (cts hu) (cts hv))

/-- Rescale an estimate from the half-unit ball. -/
theorem scaling (hu : p.Try u) {d c : ℝ} (hd : 0 < d) (hb : p.N (p.P u) ≤ d/2)
    (hbound : ∀ v, p.Try v → p.N (p.P v) ≤ 1/2 → p.N (first v) ≤ c) :
    p.N (first u) ≤ d * c := by
  rw [← inv_mul_le_iff₀ hd]
  have he := abs_of_pos (inv_pos.mpr hd)
  unfold N
  rw [← he, ← p.w.smul]
  have e := p.w.congr (compact p.R _) (fun _ hx => first_mul (hu.reg _ hx.1) d⁻¹)
  rw [← e]
  apply hbound _ (cand_mul h.time hu _)
  unfold N
  rw [p.w.congr (compact ..) (h.smul _ hu _)]
  refine (p.w.smul _).trans_le ?_
  rw [he, inv_mul_le_iff₀ hd, ← mul_div_assoc, mul_one]
  exact hb

theorem trace (hu : p.Try u) {t} (ht : t ∈ Ioc 0 p.T) :
    p.factor t * n2 (slice (first u) t) ≤ p.H * p.w.N (cylinder p.R t) (p.Q u) := by
  rw [← p.slide, mul_left_comm p.H]
  exact mul_le_mul_of_nonneg_left (h.control.trace u hu t ht) (p.factor_pos _).le

theorem late_solve (hv : p.Try v) (hf : p.Source f) (he : EqOn (p.Q v) f p.D) :
    late 0 (p.hall k) v := by
  have pos (x) (hx : x ∈ tsupport f) : 0 < x 0 := by
    have hi : x ∈ interior ((fun x : X 4 => x 0) ⁻¹' Icc 0 p.T) :=
      interior_mono inter_subset_left (hf.support hx)
    have hm : IsOpenMap (fun x : X 4 => x 0) := isOpenMap_eval _
    rw [← hm.preimage_interior_eq_interior_preimage (continuous_apply _), interior_Icc] at hi
    exact hi.1
  obtain ⟨a, ha, ha'⟩ := IsCompact.exists_forall_le' hf.smooth.supp (continuous_apply 0).continuousOn pos
  obtain ⟨b, hb, hba⟩ := exists_between ha
  refine ⟨b, hb, fun x hx ht => ?_⟩
  obtain h₀|h₀ := hx.1.1.eq_or_lt
  · exact (hv.data x h₀.symm).1
  have he₀ : EqOn (p.Q v) 0 (cylinder p.R (x 0)) := by
    intro y hy
    rw [he (p.sub hx.1.2 hy)]
    exact image_eq_zero_of_notMem_tsupport (fun hs =>
      (lt_of_le_of_lt (hy.1.2.trans ht) hba).not_ge (ha' y hs))
  have htr := h.trace hv ⟨h₀, hx.1.2⟩
  rw [p.w.congr (compact ..) he₀,
    show p.w.N _ (0 : TenF) = 0 from Retarded.wn_zero .., mul_zero] at htr
  have hz : norm2 volume (slice (first v) (x 0)) = 0 := by
    apply le_antisymm _ (norm2_nonneg ..)
    rwa [← mul_le_mul_iff_right₀ (p.factor_pos (x 0)), mul_zero]
  obtain ⟨hc, hl⟩ := slice_first hv h.time hx.1
  have e : slice (first v) (x 0) = 0 := by
    rw [norm2_eq_lpNorm hl.aestronglyMeasurable, lpNorm_eq_zero hl (by norm_num)] at hz
    exact (hc.ae_eq_iff_eq volume continuous_const).mp hz
  rw [← X.cons_tail x]
  exact congrFun (congrFun e (X.tail x)) none

end Base

/-! ## Parametrix scaffolding -/

structure Stage (p : Problem) (k : ℝ) (f v : TenF) : Prop extends p.Cert k where
  source : p.Source f
  candidate : p.Try v
  solves : EqOn (p.Q v) f p.D

namespace Stage
variable (h : p.Stage k f v)
include h

theorem wave : COn 2 v (p.hall k) := fun _ hx => h.candidate.reg _ hx.1

theorem charge :
    p.w.N (p.hall k) (first v) ≤ p.H ∧ p.w.N (p.hall k) (p.main v) ≤ p.H := by
  have hz (x) (hx : x ∈ p.hall k) (hn : x ∉ p.D) :=
    outer h.candidate h.time hx.1 (fun hr => hn ⟨hx.1, hr⟩) p.g
  have hq : normWT p.R p.T p.H (first v) + normWT p.R p.T p.H (princ p.g v)
      ≤ p.H * normWT p.R p.T p.H (p.Q v) := h.control.estimate v h.candidate
  have e : EqOn (princ p.g v) (p.main v) (p.hall k) :=
    fun _ hx => acc_principal _ (h.candidate.reg _ hx.1)
  simp only [p.terminal, N] at hq
  rw [p.w.congr (compact ..) h.solves] at hq
  have ht := hq.trans (mul_le_of_le_one_right h.pos.le h.source.bound)
  have hm : MeasurableSet (p.hall k) := (compact ..).measurableSet
  rw [← p.w.congr (compact ..) e,
    ← p.w.shrink hm h.include_hall (fun x hx hn => (hz x hx hn).1),
    ← p.w.shrink hm h.include_hall (fun x hx hn => (hz x hx hn).2)]
  exact ⟨(le_add_of_nonneg_right (p.w.nonneg ..)).trans ht,
    (le_add_of_nonneg_left (p.w.nonneg ..)).trans ht⟩

theorem valid : (p.desk v).ListOK k p.ps where
  kpos := h.kpos
  overhead := h.overhead
  rate := ⟨le_rfl, (neg_nonpos.mpr (inv_nonneg.mpr h.pos.le)).trans h.pos.le⟩
  input := ⟨h.time, h.radius, h.regular, h.wave, h.late_solve h.candidate h.source h.solves⟩
  shore _ := h.candidate.support
  compact := compact ..
  area := Subset.rfl
  ref := h.ref
  small := h.small
  well := h.well
  safe := h.safe
  residual := h.diff_cts h.candidate
  line q hq := ⟨(h.tubes q hq).1, fun _ => (h.tubes q hq).2,
    fun h => (h trivial).elim, fun _ _ => rfl⟩
  disjoint := h.disjoint
  outside := h.cheap v
  trial := h.charge.1
  main := h.charge.2

theorem param (fix : (p.desk v).Fixed k p.ps) :
    ∃ u, p.Try u ∧ p.N (first u) ≤ k ∧ p.N (p.P u - f) ≤ 1/10 := by
  obtain ⟨y, hy, hl, hc, hr⟩ := fix
  change p.N (first y) ≤ k/2 at hc
  change p.N (p.s.linF p.g y + p.diff v) ≤ 1/10 at hr
  have hv := h.candidate
  have rim := hy.rim trivial
  have hy' : p.Try y := by
    refine ⟨fun x hx => ?_, fun x hx he => (rim x hx.2 he.le).eq_of_nhds, fun x hx => ?_⟩
    · obtain hi|ho := le_total (Cyl.rad x) p.R
      · exact hy.reg x ⟨hx, hi⟩
      · exact contDiffAt_const.congr_of_eventuallyEq (rim x hx.2 ho)
    · have e := hy.early x (hx.trans_le h.time.le)
        (show x 0 < 0 + k⁻¹ by rw [hx, zero_add]; exact inv_pos.mpr h.kpos)
      exact ⟨e.eq_of_nhds, (pd_congr _ e).trans (pd_const ..)⟩
  refine ⟨v+y, cand_add h.time hv hy', (Base.pay_add hv hy').trans ?_, ?_⟩
  · refine (add_le_add (show p.N (first v) ≤ p.H from h.valid.first_bound) hc).trans ?_
    nlinarith only [h.ample, h.overhead]
  · refine (p.w.congr (compact ..) ?_).trans_le hr
    intro x hx
    rw [Pi.sub_apply, h.add hv hy' hx, Pi.add_apply, h.packet _ hy' hl hx,
      ← h.solves hx, p.compare, Pi.add_apply, Pi.neg_apply, Pi.add_apply]
    abel

end Stage

/-! ## Closing the estimate -/

theorem bootstrap (P : ℝ → Prop) (mono : Monotone P)
    (start : ∃ c, 0 ≤ c ∧ P c) {d : ℝ} (hd : 0 < d)
    (step : ∀ c, 0 ≤ c → P c → P (d + c/2)) : P (3*d) := by
  let S := {c | 0 ≤ c ∧ P c}
  have hb : BddBelow S := ⟨0, fun _ hc => hc.1⟩
  obtain ⟨c, hc, hlt⟩ := exists_lt_of_csInf_lt (s := S) start (lt_add_of_pos_right _ hd)
  have he : d+c/2 ∈ S := ⟨by linarith [hc.1], step c hc.1 hc.2⟩
  exact mono (by linarith [csInf_le hb he]) he.2

namespace Cert
variable (h : p.Cert k)
include h

theorem weak (hu : p.Try u) {t} (ht : t ∈ Ioc 0 p.T) :
    p.factor t * n2 (slice (first u) t) ≤
      p.H * (p.N (p.P u) + k * p.w.N (cylinder p.R t) (first u)) := by
  have sub := p.sub ht.2
  have cp := h.continuous _ hu
  refine (h.trace hu ht).trans (mul_le_mul_of_nonneg_left ?_ h.pos.le)
  rw [p.compare]
  refine (p.w.add_le (compact ..) (cp.mono sub) ((h.diff_cts hu).mono sub).neg).trans
    (add_le_add (p.w.subdomain (compact ..) cp sub) ?_)
  rw [p.w.neg]
  exact p.w.scale (compact ..) ((Base.cts hu).mono sub) h.kpos.le (fun x hx =>
    (h.cost u x (sub hx)).trans
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm (first u x) none) h.kpos.le))

/-- First get a bound depending on the length of the slab, to
ensure finiteness of the constant we're bootstrapping. -/
theorem coarse : ∃ c, 0 ≤ c ∧ ∀ u, p.Try u → p.N (p.P u) ≤ 1/2 → p.N (first u) ≤ c := by
  have hh := h.pos
  have hk := h.kpos
  let d := (2*p.H*k)⁻¹
  have hd : 0 < d := by unfold d; positivity
  let a := (d^2)⁻¹
  have ha : 0 < a := by unfold a; positivity
  have hda : 1 ≤ d^2 * (2*a) := by unfold a; field_simp; norm_num
  let E (t : ℝ) := Real.exp (a*t+0)
  have he (t) (ht : t ∈ Ioc 0 p.T) : 1 ≤ E t := Real.one_le_exp (by have := ht.1; positivity)
  refine ⟨(3*p.H) * (d * E p.T), by unfold E; positivity, ?_⟩
  intro u hu hb
  let P (c : ℝ) := ∀ t ∈ Ioc 0 p.T, p.factor t * n2 (slice (first u) t) ≤ c * E t
  have sliced {c} (hc : 0 ≤ c) (hbound : P c) {t} (ht : t ∈ Ioc 0 p.T) :
      p.w.N (cylinder p.R t) (first u) ≤ c * (d * E t) :=
    p.sliced (Base.cts hu) ha hd.le hda hc (Ioc_subset_Icc_self ht) fun r hr =>
      le_trans (mul_le_mul_of_nonneg_left (norm2_restrict_le
        (slice_first hu h.time (Ioc_subset_Icc_self hr)).2 _) (p.factor_pos _).le) (hbound r hr)
  apply sliced (by positivity) _ ⟨h.time, le_rfl⟩
  refine bootstrap P (fun _ _ le hb t ht =>
    (hb t ht).trans (mul_le_mul_of_nonneg_right le (Real.exp_pos _).le)) ?_ hh ?_
  · have hc : 0 ≤ p.H * (1/2 + k * p.N (first u)) :=
      mul_nonneg hh.le (add_nonneg (by norm_num) (mul_nonneg hk.le (p.w.nonneg ..)))
    refine ⟨_, hc, fun t ht => (h.weak hu ht).trans (le_trans ?_ (le_mul_of_one_le_right hc (he t ht)))⟩
    gcongr
    exact p.w.subdomain (compact ..) (Base.cts hu) (p.sub ht.2)
  · intro c hc hbound t ht
    refine (h.weak hu ht).trans ?_
    rw [mul_add, add_mul]
    refine add_le_add (mul_le_mul_of_nonneg_left (hb.trans ((by norm_num : (1 : ℝ)/2 ≤ 1).trans
      (he t ht))) hh.le) ?_
    calc
      _ ≤ p.H * (k * (c * (d * E t))) := by gcongr; exact sliced hc hbound ht
      _ = _ := by unfold d; field_simp

theorem improved (hp : p.Parametrix k) :
    ∀ u, p.Try u → p.N (p.P u) ≤ 1/2 → p.N (first u) ≤ 3*k := by
  refine bootstrap (fun c => ∀ u, p.Try u → p.N (p.P u) ≤ 1/2 → p.N (first u) ≤ c)
    (fun _ _ le hb _ hu h => (hb _ hu h).trans le) h.coarse h.kpos ?_
  intro c _ hbound u hu hb
  have hs : IsCompact p.D := compact ..
  have cp := h.continuous u hu
  have ae : ∀ᵐ x ∂(volume.restrict p.D), x ∈ interior p.D := by
    have hn : ∀ᵐ x ∂volume, x ∉ frontier p.D :=
      compl_mem_ae_iff.mpr ((room_convex ..).addHaar_frontier volume)
    filter_upwards [ae_restrict_mem hs.measurableSet, ae_restrict_of_ae hn] with x hx hn
    exact not_not.mp fun hi => hn ⟨subset_closure hx, hi⟩
  obtain ⟨f, hf, hi, he⟩ := (p.w.region hs).smooth (f := p.P u)
    (by rwa [hs.isClosed.closure_eq]) ae (by norm_num : (0 : ℝ) < 1/10)
  change p.w.N _ _ < _ at he
  have cf := hf.smooth.continuous.continuousOn (s := p.D)
  have hn : p.w.N p.D f ≤ 1 := by
    rw [← sub_add_cancel f (p.P u)]
    exact (p.w.add_le hs (cf.sub cp) cp).trans ((add_le_add he.le hb).trans (by norm_num))
  obtain ⟨v, hv, hc, hr⟩ := hp f ⟨hf, hi, hn⟩
  have hw : p.Try (u-v) := by
    rw [sub_eq_add_neg, ← neg_one_smul ℝ v]
    exact cand_add h.time hu (cand_mul h.time hv _)
  rw [← sub_add_cancel u v, add_comm k]
  refine (Base.pay_add hw hv).trans (add_le_add ?_ hc)
  rw [show c/2 = (1/2)*c by ring]
  refine h.scaling hw (by norm_num) ?_ hbound
  unfold N
  rw [p.w.congr hs (h.sub _ _ hu hv),
    show p.P u - p.P v = -((f-p.P u)+(p.P v-f)) by abel, p.w.neg]
  exact (p.w.add_le hs (cf.sub cp) ((h.continuous v hv).sub cf)).trans
    ((add_le_add he.le hr).trans (by norm_num))

end Cert

def Target (p : Problem) (k : ℝ) :=
  ∀ u, p.Try u → ∀ M : ℝ, 0 < M →
    (∀ t ∈ Icc 0 p.T, norm2 (volume.restrict (Cyl.ball p.R)) (slice (p.P u) t) ≤ M) →
    n2 (slice (first u) p.T) ≤ k ^ 3 * M

theorem Cert.target (h : p.Cert k) (hp : p.Parametrix k) : p.Target k := by
  intro u hu M hM hb
  have hh := h.pos
  have hk := h.kpos
  have hpu : p.N (p.P u) ≤ M * p.H := by
    nth_rw 1 [← mul_one p.H, ← p.last]
    apply p.sliced (h.continuous _ hu) (by positivity) hh.le _ hM.le (right_mem_Icc.mpr h.time.le)
    · intro t ht
      rw [mul_comm M]
      exact mul_le_mul_of_nonneg_left (hb t (Ioc_subset_Icc_self ht)) (p.factor_pos _).le
    · field_simp; nlinarith only [h.overhead]
  have hfu : p.N (first u) ≤ (M*p.H*2) * (3*k) :=
    h.scaling hu (by positivity) (hpu.trans (by simp)) (h.improved hp)
  have hw := h.weak hu ⟨h.time, le_rfl⟩
  rw [p.last, one_mul] at hw
  calc
    _ ≤ p.H * (M*p.H + k * ((M*p.H*2) * (3*k))) := hw.trans (by gcongr)
    _ = (1+6*k^2) * p.H^2 * M := by ring
    _ ≤ (8*k^2) * p.H^2 * M := by gcongr; nlinarith only [h.large]
    _ = k^2 * (8*p.H^2) * M := by ring
    _ ≤ k^2 * k * M := by gcongr; exact h.ample
    _ = _ := by ring

end Problem

/-! ## Uniformity -/

variable {K : Scale}

structure Run (K : Scale) (p : ℋ Problem) : Prop where
  base : Ev (p.Base K.val)
  dom : K.g.Dom p.H 1

namespace Run
open scoped Dominance
variable {p : ℋ Problem} (h : Run K p)
  {x : ℋ (X 4)} {q : ℋ Packet}
include h

theorem over : Overhead K p.H := ⟨h.base.mono (·.overhead), h.dom⟩

theorem back (hx : Ev (x ∈ p.D)) :
    Backdrop K p.H p.b p.g p.r p.s x where
  toOverhead := h.over
  refJets := by evt [h.base, hx] with h hx; exact (h.ref x hx).1
  refSafe := by evt [h.base, hx] with h hx; exact (h.ref x hx).2
  small := by evt [h.base, hx] with h hx; exact h.small x hx
  safe := by evt [h.base, hx] with h hx; exact h.safe x hx

theorem flash (hq : Ev (q ∈ p.ps)) (hx : Ev (x ∈ p.D ∩ q.image)) :
    Flash K p.H p.b p.g p.r p.s q x := by
  refine flash_models (h.back (hx.mono (·.1))) ?_ hx
  evt [h.base, hq] with h hq; exact (h.tubes q hq).1

theorem cert : Ev (p.Cert K.val) := by
  have ample : Ev (8*p.H^2 ≤ K.val) := by dominance only [h.dom]
  have hg : Ev (gain K.val ≤ 1) := by dominance only [gainMag K]
  have cheap : Ev (∀ u, ∀ x ∈ p.D, (∀ q ∈ p.ps, x ∉ q.image) →
      ‖p.diff u x‖ ≤ gain K.val * ‖u x‖) := by
    refine Ev.forall_iff.mpr fun u => Ev.forall_iff.mpr fun x =>
      Ev.imp_iff.mpr fun hx => Ev.imp_iff.mpr fun ho =>
      saved (Ev.all (norm_nonneg _)) ((h.back hx).outside ?_)
    evt [h.base, hx, ho] with h hx ho; exact h.outside x hx ho
  have tube : Ev (∀ q ∈ p.ps, ∀ x ∈ p.D ∩ q.image, ∀ u, ‖p.diff u x‖ ≤ K.val * ‖u x‖) := by
    refine Ev.forall_iff.mpr fun q => Ev.imp_iff.mpr fun hq =>
      Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => Ev.forall_iff.mpr fun u => ?_
    have hm : Ev (0 ≤ K.val * ‖u x‖) := Ev.all (mul_nonneg K.pos.le (norm_nonneg _))
    have hp := (h.flash hq hx).pot_cost (v := u)
    simp only [mul_assoc] at hp
    evt [saved hm hp, hg, hm] with hp hg hm
    exact hp.trans (mul_le_of_le_one_left hm hg)
  evt [h.base, ample, hg, cheap, tube] with h ample hg cheap tube
  refine ⟨h, ample, fun u x hx => ?_, cheap⟩
  by_cases ho : ∀ q ∈ p.ps, x ∉ q.image
  · exact (cheap u x hx ho).trans (by gcongr; exact hg.trans h.large)
  push Not at ho
  obtain ⟨q, hq, hxq⟩ := ho
  exact tube q hq x ⟨hx, hxq⟩ u

theorem symbol (hx : Ev (x ∈ p.hall K.val)) : K.g.Sym 1 p.A x 1 1 := by
  have hb := (h.base.and hx).mono fun h => h.1.buffer x h.2
  have hg := jet_sym (hb.mono (·.1)) h.dom
  have ha := adm_safe hg.val (hb.mono (·.2)) h.dom
  exact (twin_ell (tw_wp hg.twin ha ha)).left

theorem parametrix : Ev (p.Parametrix K.val) := by
  refine Ev.forall_iff.mpr fun f => Ev.imp_iff.mpr fun hf => ?_
  have hex : Ev (∃ v, p.Stage K.val f v) := by
    evt [h.cert, hf] with h hf
    obtain ⟨v, hv, he⟩ := h.control.solve f hf.smooth.smooth hf.support
    exact ⟨v, h, hf, hv, he⟩
  obtain ⟨v, hs⟩ := Ev.exists_iff.mp hex
  have hr := fix (hs.mono (·.valid)) h.dom (fun _ => h.symbol) fun _ hq _ hx =>
    (h.flash hq hx).cone_close.neg.congr (Ev.all (neg_sub ..))
  evt [hs, hr]
  exact hs.param hr

theorem target : Ev (p.Target K.val) := by
  evt [h.cert, h.parametrix] with h hp
  exact h.target hp

end Run

end Proof

open Proof

-- end internal

/-- Solver-free statement of the retarded estimate. For a universal
small loss exponent, safe inputs at that loss or better yield a fixed
polynomial bound. Note arbitrarily long (finite) slabs and no bound on
the total number of tubes meeting the slab. -/
public theorem retarded :
    ∃ δ > (0 : ℝ), ∃ k₀ : ℝ, ∀ k ≥ k₀, ∀ H ∈ Icc 2 (k ^ δ),
      ∀ {R T : ℝ} {b g : TenF} {r s : Frozen} {P : TenF → TenF}
        {ps : Finset Packet}, Supported k H R T b g r s P ps →
      ∀ u, Candidate R T u → ∀ A > (0 : ℝ),
        (∀ t ∈ Icc 0 T, norm2 (volume.restrict (Cyl.ball R)) (slice (P u) t) ≤ A) →
        n2 (slice (first u) T) ≤ k ^ 3 * A := /-impl-/ by
  apply uniform
  intro K H h
  have ht : Ev (∀ p : Problem, H = p.H → p.Base K.val → p.Target K.val) :=
    Ev.forall_iff.mpr fun p => Ev.imp_iff.mpr fun he => Ev.imp_iff.mpr fun hb =>
      Run.target ⟨hb, h.dom.congr he⟩
  evt [ht, h.one] with ht hH
  intro R T b g r s P ps h
  exact ht ⟨H, T, R, b, g, r, s, P, ps⟩ rfl ⟨h, K.one_lt.le, hH⟩

-- begin internal

open _root_.Filter
open scoped Topology
open ER.Probe

-- A parameter displacement k gives field variation B.

private theorem packet_test (p : Packet) {k : ℝ} (hk : 0 < k)
    {x : X 4} (hs : CAt 3 p.slow x) (hp : CAt 3 p.φ x)
    (hv : CAt 3 p.V (x, k * p.φ x)) :
    Carries 2 k x (p.wave k) (p.wave k 0) (p.B k) := by
  have hf : CAt 3 (Function.uncurry (p.wave k)) (0, x) :=
    (hs.comp _ contDiffAt_snd).add ((CAt.const k⁻¹).smul (ContDiffAt.comp _
      (by simpa using! hv) (contDiffAt_snd.prodMk
        (((CAt.const k).mul (hp.comp _ contDiffAt_snd)).add contDiffAt_fst))))
  refine ⟨hf, .refl (hf.right.lower (by decide)), .of_eq (variation_reg hf k) ?_⟩
  filter_upwards [(continuousAt_id.prodMk (hp.continuousAt.const_mul k)).eventually
    (hv.ev (by decide))] with y h
  have a : HasDerivAt (fun r => p.V (y, k*p.φ y+r)) (p.B k y) 0 := by
    refine .comp_const_add (f := fun r => p.V (y, r)) _ _ ?_
    rw [add_zero]
    exact (h.diff (by decide)).along_right
  have e := ((a.const_smul k⁻¹).const_add (p.slow y)).deriv
  change deriv (fun r => p.wave k r y) 0 = _ at e
  rw [variation, fderiv_eq_smul_deriv, e, smul_inv_smul₀ hk.ne']

-- end internal

/-- Checking the tube-residual hypothesis via a circle derivative. -/
public theorem residue (p : Packet) {k : ℝ} (hk : 0 < k) (s : Frozen)
    {g : TenF} {x : X 4} (hs : CAt 3 p.slow x) (hp : CAt 3 p.φ x)
    (hv : CAt 3 p.V (x, k * p.φ x)) (ht : Temporal (tensor g x))
    (he : ∀ w : List (Fin 4), w.length ≤ 2 → pds w g x = pds w (p.wave k 0) x) :
    s.linF g (p.B k) x = k • deriv (fun δ => s.F (p.wave k δ) x) 0 := /-impl-/ by
  have h := (packet_test p hk hs hp hv).withData (a := s.data x) (b := (0 : Frozen).data x)
    (aux := fun _ _ => s.data x)
    (by rw [Frozen.data_zero]; exact .fixed (CAt.const _))
  change Tracks _ _ _ (s.input _ x) _ at h
  rw [← Frozen.input_eq_of_jets (g := g)
    (fun w hw => he w (by exact_mod_cast hw)) rfl] at h
  have good := Inp.good_of_temporal (j := s.input g x) ht
  have e := (h.post ((Inp.localF_cAt good).lower le_top)).var
  rw [Inp.fderiv_localF good, variation, fderiv_eq_smul_deriv] at e
  exact e.symm

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Train
