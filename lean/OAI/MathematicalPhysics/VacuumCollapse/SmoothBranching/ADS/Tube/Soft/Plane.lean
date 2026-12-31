module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.ProfileRays
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Env
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# A transverse primitive

A physical space primitive used in ADS, for
the elliptic Maxwell slot in the sheet transverse variables.
We need a primitive J of order −1 such that, in the two transverse
variables with contravariant metric g (frozen on the sheet),

* curl J = 0;
* div (g J) = Id up to a smoothing tail.

We would also like good localization. We give a simple construction.
The approximation to the identity is averaging over translations rv
in the transverse plane where the averaging kernel depends only on
vᵀg⁻¹v. To pass from Id to the tail, integrate in r from 0 to L.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Soft.Plane

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open CEFE Ultra
open scoped ContDiff
open scoped FastInstances FastInstances.Normed Fleet

open SmoothBranching.Extensions
open _root_.Filter Topology MeasureTheory

/-! ## Kernel -/

abbrev Gram := ℝ × ℝ × ℝ

namespace Gram

def det (g : Gram) := g.1 * g.2.2 - g.2.1^2

/-- Quadratic form of adjugate -/
def quad (g : Gram) (v : V 2) :=
  (g.2.2 * v 0 - g.2.1 * v 1) * v 0 + (g.1 * v 1 - g.2.1 * v 0) * v 1

def Good (g : Gram) (t : ℝ) : Prop :=
  t ≤ g.det ∧ ∀ v, 1/2 ≤ ‖v‖ → t ≤ g.quad v

lemma det_cd : ContDiff ℝ ∞ det := by unfold det; fun_prop

lemma quad_cd :
    ContDiff ℝ ∞ (fun p : Gram × V 2 => p.1.quad p.2) := by
  unfold quad
  fun_prop

end Gram

structure BoundLow where
  t : ℝ
  pos : 0 < t

def ball : Set (V 2) := Metric.closedBall 0 2

lemma ball_compact : IsCompact ball := isCompact_closedBall _ _

lemma mem_ball {v : V 2} : v ∈ ball ↔ ‖v‖ ≤ 2 :=
  Metric.mem_closedBall.trans (by rw [dist_zero_right])

structure Test where
  k : Gram → V 2 → ℝ
  cd : ContDiff ℝ ∞ (fun p : Gram × V 2 => k p.1 p.2)
  van {v : V 2} (g : Gram) : 1 ≤ ‖v‖ → k g v = 0

lemma Test.cont (K : Test) (g : Gram) : Continuous (K.k g) :=
  K.cd.continuous.comp (continuous_const.prodMk continuous_id)

namespace BoundLow

variable (p : BoundLow)

def recv (d : ℝ) := d / (d^2 + Real.smoothTransition (p.t - d))

lemma recv_cd : ContDiff ℝ ∞ p.recv := by
  apply contDiff_id.div
  · exact (contDiff_id.pow _).add
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))
  · intro x
    by_cases hx : x = 0
    · subst x
      simpa using (Real.smoothTransition.pos_of_pos p.pos).ne'
    exact (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (Real.smoothTransition.nonneg _)).ne'

lemma mul_recv {d : ℝ} (hd : p.t ≤ d) : d * p.recv d = 1 := by
  rw [recv, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hd),
    add_zero, ← mul_div_assoc, ← sq, div_self (pow_ne_zero _ (p.pos.trans_le hd).ne')]

def cut : ContDiffBump (0 : V 2) := ⟨1/2, 1, by norm_num, by norm_num⟩

def raw : Test where
  k g v := Real.smoothTransition (p.t - g.quad v) * cut v
  cd := (Real.smoothTransition.contDiff.comp (contDiff_const.sub Gram.quad_cd)).mul
    (cut.contDiff.comp contDiff_snd)
  van g hv := by rw [cut.zero_of_le_dist (by rwa [dist_zero_right]), mul_zero]

def mass (g : Gram) := ∫ v in ball, p.raw.k g v

lemma mass_pos (g : Gram) : 0 < p.mass g := by
  have h : ∀ v ∉ ball, p.raw.k g v = 0 := fun v hv =>
    p.raw.van g (le_trans (by norm_num) (not_le.mp (mt mem_ball.mpr hv)).le)
  have hc := p.raw.cont g
  rw [mass, setIntegral_eq_integral_of_forall_compl_eq_zero h]
  apply integral_pos_of_integrable_nonneg_nonzero (x := 0) hc
  · rw [← integrableOn_iff_integrable_of_support_subset (s := ball)
      (fun v hv => by_contra fun hv' => hv (h v hv'))]
    exact hc.continuousOn.integrableOn_compact ball_compact
  · exact fun _ => mul_nonneg (Real.smoothTransition.nonneg _) cut.nonneg
  · have e := cut.one_of_mem_closedBall
      (Metric.mem_closedBall_self (x := 0) cut.rIn_pos.le)
    simpa [raw, Gram.quad, e] using p.pos

lemma mass_cd : ContDiff ℝ ∞ p.mass :=
  contDiff_iff_contDiffAt.mpr fun _ =>
    contDiffAt_setIntegral_compact ball_compact (fun _ _ => p.raw.cd.contDiffAt) (by simp)

def phi : Test where
  k g v := (p.mass g)⁻¹ * p.raw.k g v
  cd := ((p.mass_cd.inv (fun g => (p.mass_pos g).ne')).comp contDiff_fst).mul p.raw.cd
  van g hv := by rw [p.raw.van g hv, mul_zero]

lemma phi_mass (g : Gram) : ∫ v in ball, p.phi.k g v = 1 := by
  dsimp only [phi]
  rw [integral_const_mul]
  exact inv_mul_cancel₀ (p.mass_pos g).ne'

def X : Test where
  k g v := (g.2.2 * v 0 - g.2.1 * v 1) * (p.recv g.det * p.phi.k g v)
  cd := ContDiff.mul (by fun_prop)
    ((p.recv_cd.comp (Gram.det_cd.comp contDiff_fst)).mul p.phi.cd)
  van g hv := by rw [p.phi.van g hv, mul_zero, mul_zero]

def Y : Test where
  k g v := (g.1 * v 1 - g.2.1 * v 0) * (p.recv g.det * p.phi.k g v)
  cd := ContDiff.mul (by fun_prop)
    ((p.recv_cd.comp (Gram.det_cd.comp contDiff_fst)).mul p.phi.cd)
  van g hv := by rw [p.phi.van g hv, mul_zero, mul_zero]

variable {g : Gram}

lemma div_XY (hg : g.Good p.t) (v : V 2) :
    g.1 * p.X.k g v + g.2.1 * p.Y.k g v = v 0 * p.phi.k g v ∧
    g.2.1 * p.X.k g v + g.2.2 * p.Y.k g v = v 1 * p.phi.k g v := by
  have h := p.mul_recv hg.1
  change (g.1 * g.2.2 - g.2.1^2) * p.recv g.det = 1 at h
  dsimp only [X, Y]
  constructor
  · linear_combination (v 0 * p.phi.k g v) * h
  · linear_combination (v 1 * p.phi.k g v) * h

private lemma raw_eq (hg : g.Good p.t) (v : V 2) :
    p.raw.k g v = Real.smoothTransition (p.t - g.quad v) := by
  dsimp only [raw]
  rcases le_total ‖v‖ (1/2) with h | h
  · rw [cut.one_of_mem_closedBall (Metric.mem_closedBall.mpr (by rwa [dist_zero_right])),
      mul_one]
  · rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr (hg.2 _ h)), zero_mul]

private lemma pd_quad (i : Fin 2) (v : V 2) :
    pd i g.quad v = 2 * (if i = 0 then g.2.2 * v 0 - g.2.1 * v 1
      else g.1 * v 1 - g.2.1 * v 0) := by
  unfold Gram.quad
  simp (disch := fun_prop) only [pd_fun_add, pd_fun_mul, pd_const, pd_fun_sub,
    pd_proj, zero_mul, zero_add]
  fin_cases i <;> simp <;> ring

private lemma curls {R : ℝ → ℝ} (hR : Differentiable ℝ R) (v : V 2) :
    pd 1 (fun u => (g.2.2 * u 0 - g.2.1 * u 1) * R (g.quad u)) v =
    pd 0 (fun u => (g.1 * u 1 - g.2.1 * u 0) * R (g.quad u)) v := by
  have hq : DifferentiableAt ℝ g.quad v := by unfold Gram.quad; fun_prop
  have h : DifferentiableAt ℝ (fun x => R (g.quad x)) v := (hR _).comp v hq
  rw [pd_fun_mul (by fun_prop) h, pd_fun_mul (by fun_prop) h]
  simp only [pd_fun_comp (hR _) hq, fderiv_eq_smul_deriv, smul_eq_mul]
  simp +decide (disch := fun_prop) only [pd_fun_sub, pd_const_mul, pd_proj, ite_true,
    ite_false, pd_quad]
  ring

lemma curl_XY (hg : g.Good p.t) (v : V 2) :
    pd 1 (p.X.k g) v = pd 0 (p.Y.k g) v := by
  dsimp only [X, Y, phi]
  rw [show p.raw.k g = _ from funext (p.raw_eq hg)]
  apply curls (R := fun s =>
    p.recv g.det * ((p.mass g)⁻¹ * Real.smoothTransition (p.t - s)))
  apply ContDiff.differentiable (n := ∞) _ (by simp)
  exact contDiff_const.mul (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)))

end BoundLow

/-! ## Transverse primitive, fixed metric -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Test

variable (K : Test) (g : Gram)

def app (r : ℝ) (f : V 2 → E) (y : V 2) : E :=
  ∫ v in ball, K.k g v • f (y - r • v)

def prim (L : ℝ) (f : V 2 → E) (y : V 2) : E :=
  ∫ r in Set.Icc 0 L, K.app g r f y

lemma shift {u : V 2} (hu : ‖u‖ ≤ 1) (F : V 2 → E) :
    ∫ v in ball, K.k g v • F v =
    ∫ v in ball, K.k g (v+u) • F (v+u) := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero,
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact (integral_add_right_eq_self (fun x => K.k g x • F x) u).symm
  · intro x hx
    have hx' := not_le.mp (mt mem_ball.mpr hx)
    have h := norm_sub_le (x+u) u
    rw [add_sub_cancel_right] at h
    rw [K.van g (by linarith), zero_smul]
  · intro x hx
    have hx' := not_le.mp (mt mem_ball.mpr hx)
    rw [K.van g (by linarith), zero_smul]

lemma cd_k : ContDiff ℝ ∞ (K.k g) :=
  K.cd.comp (contDiff_const.prodMk contDiff_id)

variable {f : V 2 → E} (hf : ContDiff ℝ ∞ f)

include hf

lemma cd_app : ContDiff ℝ ∞ (fun p : V 2 × ℝ => K.app g p.2 f p.1) :=
  contDiff_iff_contDiffAt.mpr fun _ =>
    contDiffAt_setIntegral_compact ball_compact (fun _ _ =>
      (((K.cd_k g).comp contDiff_snd).smul
        (hf.comp (contDiff_fst.fst.sub (contDiff_fst.snd.smul contDiff_snd)))).contDiffAt)
      (by simp)

lemma pd_prim (L : ℝ) (i : Fin 2) (y : V 2) :
    pd i (K.prim g L f) y =
      ∫ r in Set.Icc 0 L, pd i (K.app g r f) y :=
  pd_setIntegral_compact isCompact_Icc
    (fun _ _ => (K.cd_app g hf).contDiffAt.of_le (by simp)) i

lemma pd_app (r : ℝ) (i : Fin 2) (y : V 2) :
    pd i (K.app g r f) y = K.app g r (pd i f) y := by
  unfold app
  rw [pd_setIntegral_compact ball_compact]
  · apply setIntegral_congr_fun ball_compact.measurableSet
    intro v _
    dsimp only
    rw [pd_fun_const_smul]
    simp only [pd, sub_eq_add_neg, fderiv_comp_add_right]
  · intro _ _
    refine ContDiff.contDiffAt (ContDiff.of_le (n := ∞) ?_ (by simp))
    unfold Function.uncurry
    have := K.cd_k g
    fun_prop

lemma pd_app_shift {r : ℝ} (hr : r ≠ 0) (i : Fin 2) (y : V 2) :
    pd i (K.app g r f) y =
      ∫ v in ball, (r⁻¹ * pd i (K.k g) v) • f (y - r • v) := by
  have e : K.app g r f =ᶠ[𝓝 y]
      fun x => ∫ v in ball, K.k g (v + r⁻¹ • (x-y)) • f (y - r • v) := by
    have h : ContinuousAt (fun x => ‖r⁻¹ • (x-y)‖) y := by fun_prop
    filter_upwards [h.eventually_le_const (by simp : _ < (1:ℝ))] with x hx
    rw [app, K.shift g hx (fun v => f (x - r • v))]
    have t v : x - r • (v + r⁻¹ • (x-y)) = y - r • v := by
      rw [smul_add, smul_inv_smul₀ hr]; abel
    simp only [t]
  rw [e.pd_eq, pd_setIntegral_compact ball_compact]
  · apply setIntegral_congr_fun ball_compact.measurableSet
    intro v _
    dsimp only
    have h : DifferentiableAt ℝ (fun x => v + r⁻¹ • (x-y)) y := by fun_prop
    have d := (K.cd_k g).differentiable (by simp)
    rw [pd_smul_const, pd_fun_comp (d _) h, pd_const_add, pd_fun_const_smul,
      pd_sub_const, show (fun x : V 2 => x) = id from rfl, pd_id,
      map_smul, sub_self, smul_zero, add_zero]
    · rfl
    · exact (d _).comp _ h
  · intro _ _
    refine ContDiff.contDiffAt (ContDiff.of_le (n := ∞) ?_ (by simp))
    unfold Function.uncurry
    have := K.cd_k g
    fun_prop

lemma deriv_app (y : V 2) (r : ℝ) :
    - deriv (fun s => K.app g s f y) r =
      ∫ v in ball, K.k g v • fderiv ℝ f (y - r • v) v := by
  unfold app
  rw [(hasDerivAt_setIntegral_compact ball_compact _).deriv, ← integral_neg]
  · apply setIntegral_congr_fun ball_compact.measurableSet
    intro v _
    have h : HasDerivAt (fun s : ℝ => y - s • v) (-v) r := by
      simpa using ((hasDerivAt_id r).smul_const v).const_sub y
    have d := ((((hf.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt r h).const_smul
      (K.k g v)).deriv
    rw [map_neg, smul_neg] at d
    exact neg_eq_iff_eq_neg.mpr d
  · intro _ _
    refine ContDiff.contDiffAt (ContDiff.of_le (n := ∞) ?_ (by simp))
    have := K.cd_k g
    fun_prop

lemma cont_app (y : V 2) : ContDiff ℝ ∞ (fun r => K.app g r f y) :=
  (K.cd_app g hf).comp (contDiff_const.prodMk contDiff_id)

end Test

/-- Contraction by the metric -/
def Gram.tr (g : Gram) (a b c d : E) :=
  g.1 • a + g.2.1 • b + (g.2.1 • c + g.2.2 • d)

private lemma tr_int {A : Type} [TopologicalSpace A] [MeasurableSpace A] [OpensMeasurableSpace A]
    [T2Space A] {μ : Measure A} [IsFiniteMeasureOnCompacts μ]
    {K : Set A} (hK : IsCompact K) (g : Gram)
    {a b c d : A → E}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hd : Continuous d) :
    g.tr (∫ x in K, a x ∂μ) (∫ x in K, b x ∂μ) (∫ x in K, c x ∂μ) (∫ x in K, d x ∂μ) =
      ∫ x in K, g.tr (a x) (b x) (c x) (d x) ∂μ := by
  simp only [Gram.tr]
  rw [integral_add, integral_add, integral_add, integral_smul, integral_smul,
    integral_smul, integral_smul]
  all_goals
    apply ContinuousOn.integrableOn_compact hK
    apply Continuous.continuousOn
    fun_prop

namespace BoundLow

variable (p : BoundLow) {g : Gram} {f : V 2 → E} {L : ℝ}
variable (hg : g.Good p.t) (hf : ContDiff ℝ ∞ f)

include hg hf

lemma curl (y : V 2) :
    pd 1 (p.X.prim g L f) y = pd 0 (p.Y.prim g L f) y := by
  rw [Test.pd_prim _ _ hf, Test.pd_prim _ _ hf,
    integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r hr
  dsimp only
  simp only [Test.pd_app_shift _ _ hf hr.1.ne', p.curl_XY hg]

private lemma div_app (r : ℝ) (y : V 2) :
    g.tr
      (p.X.app g r (pd 0 f) y) (p.Y.app g r (pd 0 f) y)
      (p.X.app g r (pd 1 f) y) (p.Y.app g r (pd 1 f) y) =
    - deriv (fun s => p.phi.app g s f y) r := by
  have c K i : Continuous fun v => Test.k K g v • pd i f (y - r • v) :=
    (K.cont g).smul ((hf.pd i (m := ∞) le_rfl).continuous.comp (by fun_prop))
  rw [Test.deriv_app _ _ hf]
  unfold Test.app
  rw [tr_int ball_compact _ (c _ _) (c _ _) (c _ _) (c _ _)]
  apply setIntegral_congr_fun ball_compact.measurableSet
  intro v _
  obtain ⟨a,b⟩ := p.div_XY hg v
  simp only [Gram.tr, smul_smul, ← add_smul, a, b, fderiv_apply_eq_sum_pd,
    Fin.sum_univ_two, smul_add]
  rw [mul_comm (v 0), mul_comm (v 1)]

lemma div [CompleteSpace E] (hL : 0 ≤ L) (y : V 2) :
    g.tr
      (pd 0 (p.X.prim g L f) y) (pd 0 (p.Y.prim g L f) y)
      (pd 1 (p.X.prim g L f) y) (pd 1 (p.Y.prim g L f) y) =
    f y - p.phi.app g L f y := by
  have e : p.phi.app g 0 f y = f y := by
    simp only [Test.app, zero_smul, sub_zero, integral_smul_const, phi_mass, one_smul]
  simp only [Test.pd_prim _ _ hf, Test.pd_app _ _ hf]
  have c K i := (Test.cont_app K g (hf.pd i le_rfl) y).continuous
  rw [tr_int isCompact_Icc _ (c _ _) (c _ _) (c _ _) (c _ _)]
  simp only [p.div_app hg hf]
  have h := p.phi.cont_app g hf y
  rw [integral_neg, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL,
    intervalIntegral.integral_deriv_eq_sub, e, neg_sub]
  · exact fun _ _ => h.differentiable (by simp) _
  · exact (h.continuous_deriv (by simp)).intervalIntegrable _ _

end BoundLow

/-! ## Spacetime version in sheet coordinates

The two transverse variables are the last two coordinates.
For the differential identities we will require that the Gram
parameter does not depend on these last two coordinates.
-/

def N : V 2 →L[ℝ] V 4 :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v => ![0,0,v 0,v 1]
    map_add' := by intro x y; ext i; fin_cases i <;> simp
    map_smul' := by intro x y; ext i; fin_cases i <;> simp
  }

lemma N_def (v : V 2) : N v = ![0,0,v 0,v 1] := rfl

lemma N_e0 : N (Pi.single 0 1) = Pi.single 2 1 := by
  ext; rename_i i; fin_cases i <;> rfl

lemma N_e1 : N (Pi.single 1 1) = Pi.single 3 1 := by
  ext; rename_i i; fin_cases i <;> rfl

namespace Test

variable (K : Test) (g : Fld Gram) (f : Fld E)

def apply (r : ℝ) (z : V 4) : E :=
  ∫ v in ball, K.k (g z) v • f (z - r • N v)

def stack (L : ℝ) (z : V 4) : E :=
  ∫ r in Set.Icc 0 L, K.apply g f r z

variable {g f}

lemma applied (hg : ContDiff ℝ ∞ g) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun p : V 4 × ℝ => K.apply g f p.2 p.1) := by
  refine contDiff_iff_contDiffAt.mpr fun _ =>
    contDiffAt_setIntegral_compact ball_compact (fun _ _ => ContDiff.contDiffAt ?_) (by simp)
  exact (K.cd.comp ((hg.comp contDiff_fst.fst).prodMk contDiff_snd)).smul
    (hf.comp (contDiff_fst.fst.sub (contDiff_fst.snd.smul
      (N.contDiff.comp contDiff_snd))))

lemma apply_cd (hg : ContDiff ℝ ∞ g) (hf : ContDiff ℝ ∞ f) (r : ℝ) :
    ContDiff ℝ ∞ (K.apply g f r) :=
  (K.applied hg hf).comp (contDiff_id.prodMk contDiff_const)

lemma stack_cd (hg : ContDiff ℝ ∞ g) (hf : ContDiff ℝ ∞ f) (L : ℝ) :
    ContDiff ℝ ∞ (K.stack g f L) :=
  contDiff_iff_contDiffAt.mpr fun _ => contDiffAt_setIntegral_compact isCompact_Icc
    (fun _ _ => (K.applied hg hf).contDiffAt) (by simp)

lemma apply_per (hg : RayPer g) (hf : RayPer f) (r : ℝ) :
    RayPer (K.apply g f r) := by
  intro z k
  unfold apply
  apply setIntegral_congr_fun ball_compact.measurableSet
  intro v _
  dsimp only
  rw [hg, add_sub_right_comm, hf]

lemma stack_per (hg : RayPer g) (hf : RayPer f) (L : ℝ) :
    RayPer (K.stack g f L) := by
  intro z k
  unfold stack
  apply setIntegral_congr_fun measurableSet_Icc
  exact fun _ _ => K.apply_per hg hf _ z k

lemma apply_van {z : V 4} {r : ℝ}
    (h : ∀ v ∈ ball, f (z - r • N v) = 0) :
    K.apply g f r z = 0 := by
  unfold apply
  exact setIntegral_eq_zero_of_forall_eq_zero (fun v hv => by rw [h v hv, smul_zero])

lemma stack_van {z : V 4} {L : ℝ}
    (h : ∀ r ∈ Set.Icc 0 L, ∀ v ∈ ball, f (z - r • N v) = 0) :
    K.stack g f L z = 0 :=
  setIntegral_eq_zero_of_forall_eq_zero fun r hr => K.apply_van (h r hr)

lemma apply_zero (r : ℝ) (z : V 4) :
    K.app (g z) r (fun y => f (z + N y)) 0 = K.apply g f r z := by
  simp only [app, apply, zero_add, map_neg, map_smul, sub_eq_add_neg]

lemma prim_pd (hg : ContDiff ℝ ∞ g) (hf : ContDiff ℝ ∞ f) (L : ℝ)
    (z : V 4) (he : ∀ y, g (z + N y) = g z) {i : Fin 2} {j : Fin 4}
    (hij : N (Pi.single i 1) = Pi.single j 1) :
    pd i (K.prim (g z) L (fun y => f (z + N y))) 0 = pd j (K.stack g f L) z := by
  have e : K.prim (g z) L (fun y => f (z + N y)) =
      fun y => K.stack g f L (z + N y) := by
    funext y
    simp only [prim, stack, app, apply, map_sub, map_smul, he, ← add_sub_assoc]
  rw [e, pd_fun_comp, pd_const_add, pd_clm, hij, map_zero, add_zero]
  · rfl
  · exact (K.stack_cd hg hf L).differentiable (by simp) _
  · exact (N.differentiableAt.const_add _)

end Test

lemma BoundLow.id [CompleteSpace E] (p : BoundLow) {g : Fld Gram} {f : Fld E}
    (hg : ContDiff ℝ ∞ g) (hf : ContDiff ℝ ∞ f) {L : ℝ} (hL : 0 ≤ L)
    {z : V 4} (hm : (g z).Good p.t) (he : ∀ y, g (z + N y) = g z) :
    pd 3 (p.X.stack g f L) z = pd 2 (p.Y.stack g f L) z ∧
    (g z).tr
      (pd 2 (p.X.stack g f L) z) (pd 2 (p.Y.stack g f L) z)
      (pd 3 (p.X.stack g f L) z) (pd 3 (p.Y.stack g f L) z) =
      f z - p.phi.apply g f L z := by
  have c : ContDiff ℝ ∞ (fun y => f (z + N y)) :=
    hf.comp (contDiff_const.add N.contDiff)
  simp only [← Test.prim_pd _ hg hf L z he N_e0, ← Test.prim_pd _ hg hf L z he N_e1]
  refine ⟨p.curl hm c 0, ?_⟩
  rw [p.div hm c hL, Test.apply_zero, map_zero, add_zero]

/-! ## Profile estimates

The estimates are local: smooth input with good estimates in a
neighborhood of the output point. The basic bound is at a single
scale r. Away from the sheet (r less than the distance), all
derivatives can be taken on the input. For output nearer the sheet
we translate the kernel in the velocity variable, taking normal
derivatives on the kernel instead. We pay subpower for a logarithmic
integral. Taking r from 0 to L then gains one power of distance for
J; taking r=L gives smooth estimates at scale L for the tail.
-/

variable [Setup]

/-- Effective distance. -/
def d [UIdx] (z : V 4) := w + ‖transverse z‖

/-- Tangential rate fixed; normal rates D⁻¹. -/
def fee [UIdx] (D : ℝ) (i : Fin 4) :=
  if i < 2 then w ^ (-q) else D⁻¹

lemma dpos [UIdx] (z : V 4) : 0 < d z :=
  add_pos_of_pos_of_nonneg wpos (norm_nonneg _)

lemma fee_nz [UIdx] {D : ℝ} (h : 0 < D) (i : Fin 4) : fee D i ≠ 0 := by
  unfold fee
  split
  · exact (wppos _).ne'
  · exact (inv_pos.mpr h).ne'

lemma fee_mono {D D' : Hy ℝ} {β : Budget} (h : D⁻¹ ≲[β] D'⁻¹) (i : Fin 4) :
    fee D i ≲[β] fee D' i := by
  by_cases hi : i < 2
  · simp only [fee, ite_eq_left hi]
    exact .refl _
  · simpa only [fee, ite_eq_right hi]

private lemma kernel (K : Test) {R z : Hy (V 4)} {g : HF Gram} {v : HF (V 2)}
    (hg : TiltAt Budget.base 1 R g z) (hv : TiltAt Budget.base 1 R v z) :
    TiltAt loss 1 R (fun x => K.k (g x) (v x)) z := by
  have h := hg.prodMk hv
  obtain ⟨C, _, hC⟩ := Budget.bound_base.mp h.val
  simp only [abs_one, mul_one, abs_norm] at hC
  obtain ⟨_, he⟩ := exists_near_of_norm_le hC
  exact (h.post_smooth K.cd.contDiffAt he).mono_budget loss.base_le

omit [Setup] in
private lemma v_const {R z : Hy (V 4)} {v : Hy (V 2)} (h : Ev (∀ i, R i ≠ 0))
    (hv : Ev (v ∈ ball)) :
    TiltAt Budget.base 1 R (fun _ => v) z :=
  .const h (.trans (.of_le (.of_forall (norm_nonneg _)) (hv.mono fun h => mem_ball.mp h))
    (.const _))

/-- Local input data for estimating through scale L at z. -/
structure Data (L A : Hy ℝ) (g : HF Gram) (f : HF E) (z : Hy (V 4)) : Prop where
  loc : Ev (L ∈ Set.Ioc 0 1)
  cdg : Ev (ContDiff ℝ ∞ g)
  cdf : Ev (ContDiff ℝ ∞ f)
  bg : TiltAt Budget.base 1 (fee (d z + L)) g z
  est {t : Hy ℝ} {v : Hy (V 2)} (ht : Ev (t ∈ Set.Icc 0 L)) (hv : Ev (v ∈ ball)) :
    TiltAt loss (A * (d (z - t • N v))⁻¹ ^ 2)
      (fee (d (z - t • N v))) f (z - t • N v)

variable {L A : Hy ℝ} {g : HF Gram} {f : HF E} {z : Hy (V 4)}

namespace Data

variable (h : Data L A g f z) (K : Test)
variable {t : Hy ℝ} (ht : Ev (t ∈ Set.Icc 0 L))

include h ht in
private lemma gt :
    TiltAt Budget.base 1 (fee (d z + t)) g z := by
  refine h.bg.mono_rate (fee_mono (.of_abs_le ?_))
  filter_upwards [ht] with i ht
  have hp : 0 < d z + t := add_pos_of_pos_of_nonneg (dpos _) ht.1
  have he : d z + t ≤ d z + L := by gcongr; exact ht.2
  rwa [abs_of_pos (inv_pos.mpr (hp.trans_le he)), abs_of_pos (inv_pos.mpr hp),
    inv_le_inv₀ (hp.trans_le he) hp]

omit [Setup] in
lemma transverse_shift (z : V 4) (v : V 2) (t : ℝ) :
    transverse (z - t • N v) = transverse z - t • v := by
  ext i; fin_cases i <;> rfl

/-! ### Small scales -/

omit [Setup] in
private lemma inv_rel {β : Budget} {D D' : Hy ℝ} (C : ℝ)
    (he : Ev (0 < D ∧ 0 < D' ∧ D' ≤ C * D)) :
    D⁻¹ ≲[β] D'⁻¹ := by
  apply β.of_at (β.const C)
  filter_upwards [he] with i hi
  rw [abs_of_pos (inv_pos.mpr hi.1), abs_of_pos (inv_pos.mpr hi.2.1),
    ← div_eq_mul_inv, le_div_iff₀ hi.2.1, inv_mul_le_iff₀ hi.1, mul_comm]
  exact hi.2.2

include ht in
private lemma near_d {v : Hy (V 2)} (hn : Ev (4*t ≤ d z)) (hv : Ev (v ∈ ball)) :
    (d (z - t • N v))⁻¹ ≲[loss] (d z + t)⁻¹ := by
  apply inv_rel 3
  filter_upwards [ht, hn, hv] with i ht hn hv
  refine ⟨dpos _, add_pos_of_pos_of_nonneg (dpos _) ht.1, ?_⟩
  have h := norm_add_le (transverse z - t • v) (t • v)
  rw [sub_add_cancel, norm_smul, Real.norm_of_nonneg ht.1] at h
  have he := mul_le_mul_of_nonneg_left (mem_ball.mp hv) ht.1
  unfold d at hn ⊢
  rw [transverse_shift]
  linarith [ht.1]

include h ht in
private lemma near (hn : Ev (4*t ≤ d z)) :
    TiltAt loss (A * (d z + t)⁻¹ ^ 2) (fee (d z + t))
      (K.apply g f t) z := by
  unfold Test.apply
  refine (Env.unweighted ball_compact).tilt_one (.of_forall (by intro; exact ball_compact))
    (gt h ht).nz ?_ ?_
  · filter_upwards [h.cdg, h.cdf] with i hg hf
    exact (K.cd.comp ((hg.comp contDiff_fst).prodMk contDiff_snd)).smul
      (hf.comp (contDiff_fst.sub ((contDiff_const (c := t)).smul (N.contDiff.comp contDiff_snd))))
  intro v hv
  simp only [mul_one]
  have kern := kernel K (gt h ht) (v_const (gt h ht).nz hv)
  have a := near_d ht hn hv
  have b := (h.est ht hv).mono_rate (fee_mono a)
  have shifted : TiltAt loss (A * (d z + t)⁻¹ ^ 2) (fee (d z + t))
      (fun x => f (x - t • N v)) z := by
    simp only [sub_eq_neg_add]
    apply TiltAt.translate
    exact (b.congr_point (.of_forall (sub_eq_neg_add _ _))).mono (.mul (.refl _) (a.pow _))
  simpa only [one_mul] using kern.smul shifted

/-! ### Larger scales -/

section

variable (hf : Ev (d z ≤ 4*t)) (v : Hy (V 2))

include hf

private lemma pos : Ev (0 < t) := by
  filter_upwards [hf] with i hi
  linarith [dpos z]

private lemma far_p : Ev (‖t⁻¹ • transverse z‖ ≤ 4) := by
  filter_upwards [hf, pos hf] with i hi hp
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hp).le, inv_mul_le_iff₀ hp, mul_comm]
  exact le_trans (le_add_of_nonneg_left wpos.le) hi

include h ht in
private lemma far_d :
    (d (z - t • N v))⁻¹ ^ 2 ≲[loss]
      (d z + t)⁻¹ ^ 2 * (w + ‖v - t⁻¹ • transverse z‖)⁻¹ ^ 2 := by
  simp only [← mul_pow, ← mul_inv]
  refine (inv_rel 5 ?_).pow _
  filter_upwards [h.loc, ht, hf, pos hf] with i hl ht hi hp
  have hn := add_pos_of_pos_of_nonneg wpos (norm_nonneg (v - t⁻¹ • transverse z))
  refine ⟨dpos _, mul_pos (add_pos (dpos _) hp) hn, ?_⟩
  refine (mul_le_mul_of_nonneg_right (show d z + t ≤ 5*t by linarith) hn.le).trans ?_
  rw [mul_assoc]
  gcongr
  rw [mul_add, norm_sub_rev, ← Real.norm_of_nonneg hp.le, ← norm_smul]
  rw [Real.norm_of_nonneg hp.le, smul_sub, smul_inv_smul₀ hp.ne', d, transverse_shift]
  gcongr
  exact mul_le_of_le_one_left wpos.le (ht.2.trans hl.2)

end

private def hor (u : V 4) := u - N (transverse u)

omit [Setup] in
private lemma transverse_cd : ContDiff ℝ ∞ transverse := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact contDiff_apply ℝ ℝ 2
  · exact contDiff_apply ℝ ℝ 3

omit [Setup] in
private lemma hor_cd : ContDiff ℝ ∞ hor :=
  contDiff_id.sub (N.contDiff.comp transverse_cd)

omit [Setup] in
private lemma hor_apply (u : V 4) (i : Fin 4) :
    hor u i = if i < 2 then u i else 0 := by
  fin_cases i
  · exact sub_zero _
  · exact sub_zero _
  · exact sub_self _
  · exact sub_self _

omit [Setup] in
private lemma hor_zero : hor 0 = 0 :=
  funext fun i => by simp [hor_apply]

private lemma hor_tilt {D R : Hy ℝ} {y : Hy (V 4)}
    (he : TiltAt loss A (fee D) f y)
    (hn : Ev (∀ i, fee R i ≠ 0)) :
    TiltAt loss A (fee R) (fun x => f (y + hor (x-z))) z := by
  apply (he.congr_point _).comp_coord (f := fun x => y + hor (x-z)) hn
  · intro i
    simp only [sub_self, hor_zero, add_zero, Pi.add_apply, add_sub_cancel_left, hor_apply,
      Pi.sub_apply, Pi.zero_apply]
    by_cases hi : i < 2
    · have hc := TiltAt.coord (b := loss) (x := z) hn i
      simp only [fee, ite_eq_left hi] at hc ⊢
      exact hc
    · simp only [ite_eq_right hi]
      exact .zero hn
  · simp only [sub_self, hor_zero, add_zero]
    exact .of_forall trivial

private lemma trans_tilt {R : Hy ℝ} (hn : Ev (∀ i, fee R i ≠ 0)) :
    TiltAt Budget.base R (fee R) (fun x => transverse (x-z)) z := by
  have h (i : Fin 4) (hi : ¬ i < 2) :
      TiltAt Budget.base R (fee R) (fun x => (x-z) i) z := by
    simpa only [fee, ite_eq_right hi, inv_inv, Pi.sub_apply] using
      TiltAt.coord (x := z) (b := Budget.base) hn i
  apply TiltAt.pi hn
  intro i
  fin_cases i
  · exact h 2 (by decide)
  · exact h 3 (by decide)

private lemma addv_tilt (hf : Ev (d z ≤ 4*t)) {v : Hy (V 2)} (hv : Ev (v ∈ ball))
    (hn : Ev (∀ i, fee (d z + t) i ≠ 0)) :
    TiltAt Budget.base 1 (fee (d z + t))
      (fun x => v + t⁻¹ • transverse (x-z)) z := by
  refine (v_const hn hv).add (((trans_tilt hn).const_smul (.refl _)).mono ?_)
  apply Budget.base.of_at (Budget.base.const 5)
  filter_upwards [hf, pos hf] with i hi hp
  rw [abs_of_pos (mul_pos (inv_pos.mpr hp) (add_pos (dpos _) hp)),
    abs_one, mul_one, inv_mul_le_iff₀ hp]
  linarith

section
omit [Setup]

variable (g : Fld Gram) (f : Fld E) (z : V 4) (t : ℝ)

private def farFrame (x : V 4) (v : V 2) :=
  K.k (g x) (v + t⁻¹ • transverse (x-z)) •
    f (z - t • N v + hor (x-z))

private lemma far_cd (hg : ContDiff ℝ ∞ g) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (Function.uncurry (farFrame K g f z t)) := by
  have s : ContDiff ℝ ∞ (fun p : V 4 × V 2 => p.1 - z) :=
    contDiff_fst.sub contDiff_const
  exact (K.cd.comp ((hg.comp contDiff_fst).prodMk
    (contDiff_snd.add ((contDiff_const (c := t⁻¹)).smul (transverse_cd.comp s))))).smul
    (hf.comp ((contDiff_const.sub ((contDiff_const (c := t)).smul
      (N.contDiff.comp contDiff_snd))).add (hor_cd.comp s)))

private lemma far_rep (hp : 0 < t) :
    K.apply g f t =ᶠ[𝓝 z] fun x => ∫ v in ball, farFrame K g f z t x v := by
  have c : ContinuousAt (fun x => ‖t⁻¹ • transverse (x-z)‖) z :=
    ((continuous_const (y := t⁻¹)).smul (transverse_cd.continuous.comp
      (continuous_id.sub (continuous_const (y := z))))).norm.continuousAt
  have zero : transverse 0 = 0 := rfl
  filter_upwards [c.eventually_le_const (by simp [zero] : _ < (1:ℝ))] with x hx
  rw [Test.apply, K.shift _ hx (fun v => f (x - t • N v))]
  apply setIntegral_congr_fun ball_compact.measurableSet
  intro v _
  dsimp only [farFrame, hor]
  rw [map_add, map_smul, smul_add, smul_inv_smul₀ hp.ne']
  congr 2
  abel

end

include h ht

private lemma far (hf : Ev (d z ≤ 4*t)) :
    TiltAt loss (A * (d z + t)⁻¹ ^ 2) (fee (d z + t))
      (K.apply g f t) z := by
  have i := (Env.density_sub _ ball_compact _ (far_p hf))
  refine (i.tilt_one (f := farFrame K g f z t)
    (.of_forall (by intro; exact ball_compact)) (gt h ht).nz ?_ ?_).congr ?_
  · filter_upwards [h.cdg, h.cdf] with i hg hf
    exact far_cd K _ _ _ _ hg hf
  · intro v hv
    have a := kernel K (gt h ht) (addv_tilt hf hv (gt h ht).nz)
    have b := hor_tilt (z := z) (h.est ht hv) (gt h ht).nz
    refine (a.smul b).mono ?_
    simp only [one_mul, mul_assoc]
    exact .mul (.refl _) (far_d h ht hf _)
  · exact (pos hf).mono fun hp => far_rep K g f z t hp

lemma apply_tilt :
    TiltAt loss (A * (d z + t)⁻¹ ^ 2) (fee (d z + t))
      (K.apply g f t) z := by
  by_cases hn : Ev (4*t ≤ d z)
  · exact near h K ht hn
  · exact far h K ht ((ev_not.mpr hn).mono fun n => le_of_not_ge n)

omit ht

lemma stack_tilt :
    TiltAt loss (A * (d z)⁻¹) (fee (d z))
      (K.stack g f L) z := by
  refine (Env.travel loss (D := d z) (.of_forall (dpos _))
    (h.loc.mono fun he => he.1.le)).tilt (.of_forall ?_)
      (.of_forall (fee_nz (dpos _))) ?_ ?_
  · intro; exact isCompact_Icc
  · filter_upwards [h.cdg,h.cdf] with i hg hf
    exact fun _ _ => (K.applied hg hf).contDiffAt
  · intro t ht
    refine (apply_tilt h K ht).mono_rate (fee_mono (inv_rel 1 ?_))
    filter_upwards [ht] with i ht
    exact ⟨add_pos_of_pos_of_nonneg (dpos _) ht.1, dpos _,
      by simpa only [one_mul] using le_add_of_nonneg_right ht.1⟩

end Data

/-! ### Application to short profiles -/

lemma tiny_cost [UIdx] {z : V 4} (h : d z ≤ w^q) :
    rate q z = (d z)⁻¹ ∧ cost q z = fee (d z) := by
  have e : rate q z = (d z)⁻¹ := max_eq_right (by
    rw [Real.rpow_neg wpos.le]
    exact (inv_le_inv₀ (wppos q) (dpos z)).mpr h)
  refine ⟨e, ?_⟩
  funext i
  simp only [cost, fee, e]

/-- Input bounds on a ray-coordinate function. -/
structure Local (L : Hy ℝ) (a : ℝ) (g : HF Gram) (f : HF E) (z : Hy (V 4)) : Prop where
  loc : Ev (L ∈ Set.Ioc 0 1)
  tiny : Ev (d z + 2 * L ≤ w^q)
  cdg : Ev (ContDiff ℝ ∞ g)
  cdf : Ev (ContDiff ℝ ∞ f)
  slabZ : Ev (z ∈ slab)
  bg : TiltAt Budget.base 1 (fun _ => w ^ (-q)) g z
  est {y : Hy (V 4)} : Ev (y ∈ slab ∩ disc r) →
    TiltAt loss (w ^ a * rate q y ^ 2) (cost q y) f y

namespace Local

variable {a : ℝ} (h : Local L a g f z)

include h

private lemma tiny' : Ev (d z ≤ w^q) := by
  filter_upwards [h.tiny, h.loc] with i ht hl
  linarith [hl.1]

omit [Setup] h in
private lemma swap {S T x : Hy (V 4)} {A B : Hy ℝ} {β : Budget}
    (hf : TiltAt β A S f x) (h : Ev (A = B ∧ S = T)) :
    TiltAt β B T f x :=
  (hf.mono (.of_abs_le (h.mono fun e => by rw [e.1]))).mono_rate fun _ =>
    .of_abs_le (h.mono fun e => by rw [e.2])

private lemma data : Data L (w ^ a) g f z := by
  refine ⟨h.loc, h.cdg, h.cdf, h.bg.mono_rate ?_, ?_⟩
  · intro i
    refine .of_le (.of_forall (wppos _).le) ?_
    filter_upwards [h.tiny, h.loc] with j ht hl
    unfold fee
    split
    · exact le_rfl
    · rw [Real.rpow_neg wpos.le]
      exact (inv_le_inv₀ (wppos q) (add_pos (dpos z) hl.1)).mpr (by linarith [hl.1])
  intro t v ht hv
  have hd : Ev (d (z - t • N v) ≤ w^q) := by
    filter_upwards [h.tiny, ht, hv] with i hd ht hv
    rw [d, Data.transverse_shift]
    refine (add_le_add le_rfl (norm_sub_le _ _)).trans (le_trans ?_ hd)
    rw [norm_smul, Real.norm_of_nonneg ht.1, ← add_assoc]
    apply add_le_add le_rfl
    rw [mul_comm 2 L]
    exact mul_le_mul ht.2 (mem_ball.mp hv) (norm_nonneg _) (ht.1.trans ht.2)
  refine swap (h.est ?_) ?_
  · filter_upwards [h.slabZ, hd, wp_lt (a := q) (by norm_num [q]) Setup.r_pos]
      with i hz hd hr
    constructor
    · change z 0 - t * 0 ∈ Set.Icc _ _
      rw [mul_zero, sub_zero]
      exact hz
    · exact (le_add_of_nonneg_left wpos.le).trans_lt (hd.trans_lt hr)
  · exact hd.mono fun hd => ⟨by rw [(tiny_cost hd).1], (tiny_cost hd).2⟩

variable (K : Test)

lemma primitive :
    TiltAt loss (w ^ a * rate q z ^ 1) (cost q z) (K.stack g f L) z :=
  swap (h.data.stack_tilt K)
    (h.tiny'.mono fun hd => ⟨by rw [pow_one, (tiny_cost hd).1], (tiny_cost hd).2.symm⟩)

lemma tail :
    TiltAt loss (w ^ a * rate q z ^ 2) (cost q z) (K.apply g f L) z := by
  have hm : (d z + L)⁻¹ ≲[loss] (d z)⁻¹ :=
    Data.inv_rel 1 (h.loc.mono fun e => ⟨add_pos (dpos _) e.1, dpos _, by
      simpa only [one_mul] using le_add_of_nonneg_right e.1.le⟩)
  have hl : Ev (L ∈ Set.Icc 0 L) := h.loc.mono fun e => ⟨e.1.le, le_rfl⟩
  exact swap (((h.data.apply_tilt K hl).mono_rate (fee_mono hm)).mono
    (.mul (.refl _) (hm.pow _))) (h.tiny'.mono fun hd =>
      ⟨by rw [(tiny_cost hd).1], (tiny_cost hd).2.symm⟩)

omit h in
lemma tail_smooth {α : ℝ} (hα : q ≤ α) (h : Local (w^α) a g f z) :
    TiltAt loss (w ^ (a - 2*α)) (fun _ => w ^ (-α))
      (K.apply g f (w^α)) z := by
  have hm : (d z + w^α)⁻¹ ≲[loss] w ^ (-α) :=
    .of_le (.of_forall (inv_pos.mpr (add_pos (dpos _) (wppos _))).le)
      (.of_forall (by
        intro
        rw [Real.rpow_neg wpos.le, inv_le_inv₀ (add_pos (dpos _) (wppos _)) (wppos _)]
        exact le_add_of_nonneg_left (dpos _).le))
  have hl : Ev (w^α ∈ Set.Icc 0 (w^α)) := .of_forall ⟨(wppos _).le, le_rfl⟩
  simp only [show a - 2*α = a + (-α + -α) by ring, wp_add, ← sq]
  refine ((h.data.apply_tilt K hl).mono (.mul (.refl _) (hm.pow 2))).mono_rate fun i => ?_
  by_cases hi : i < 2
  · simpa only [fee, ite_eq_left hi] using wp_bound (neg_le_neg hα)
  · simpa only [fee, ite_eq_right hi]

end Local

/-! ## Choosing the transverse kernel with a uniform ellipticity margin -/
namespace Gram
omit [Setup]

variable {m : ℝ} {g : Gram}

lemma quad_all (he : ∀ v, ‖v‖ = 1 → m ≤ g.quad v) (v : V 2) :
    m * ‖v‖ ^ 2 ≤ g.quad v := by
  by_cases hv : v = 0
  · subst v; simp [quad]
  let u := ‖v‖⁻¹ • v
  have hn := norm_pos_iff.mpr hv
  have hu : ‖u‖ = 1 := by
    rw [show u = _ from rfl, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hn).le,
      inv_mul_cancel₀ hn.ne']
  refine (mul_le_mul_of_nonneg_right (he u hu) (sq_nonneg _)).trans ?_
  have a : g.quad u * ‖v‖ ^ 2 = g.quad (‖v‖ • u) := by
    simp only [quad, Pi.smul_apply, smul_eq_mul]
    ring
  rw [a, show ‖v‖ • u = v from smul_inv_smul₀ hn.ne' v]

lemma good (hm : 0 < m) (he : ∀ v, ‖v‖ = 1 → m ≤ g.quad v) :
    g.Good (min (m*m) (m/4)) := by
  constructor
  · apply (min_le_left _ _).trans
    have ha : m ≤ g.1 := by
      simpa [quad] using he (Pi.single 1 1) (by rw [Pi.norm_single, norm_one])
    have hp := hm.trans_le ha
    apply le_of_mul_le_mul_left _ hp
    let u : V 2 := ![g.1, g.2.1]
    have hu : g.1 ≤ ‖u‖ := (le_abs_self _).trans (norm_le_pi_norm u 0)
    calc
      _ = m * (g.1 * m) := mul_left_comm ..
      _ ≤ m * ‖u‖ ^ 2 := by
        rw [sq]; gcongr; exact ha.trans hu
      _ ≤ g.quad u := quad_all he u
      _ = _ := by
        simp [quad, det, u]
        ring
  · intro v hv
    apply (min_le_right _ _).trans
    rw [show m/4 = m * (1/2)^2 by ring]
    refine le_trans ?_ (quad_all he v)
    gcongr

lemma floor {X : Type} {g : Hy (X → Gram)} {s : Hy (Set X)}
    (h : ∀ (x : Hy X) (v : Hy (V 2)), Ev (x ∈ s ∧ ‖v‖ = 1) →
      ∃ c : ℝ, 0 < c ∧ Ev (c ≤ (g x).quad v)) :
    ∃ p : BoundLow, Ev (∀ x ∈ s, (g x).Good p.t) := by
  suffices ∃ n : ℕ, Ev (∀ y : X × V 2, y.1 ∈ s ∧ ‖y.2‖ = 1 →
      1/(n+1:ℝ) ≤ (g y.1).quad y.2) by
    obtain ⟨n,hn⟩ := this
    let m := 1/(n+1:ℝ)
    have hm : 0 < m := by unfold m; positivity
    refine ⟨⟨min (m*m) (m/4), by positivity⟩, ?_⟩
    filter_upwards [hn] with i hn
    exact fun x hx => good hm (fun v hv => hn (x,v) ⟨hx,hv⟩)
  refine uniformize (fun n (y : X × V 2) =>
    y.1 ∈ s ∧ ‖y.2‖ = 1 → 1/(n+1:ℝ) ≤ (g y.1).quad y.2) ?_ ?_
  · refine .of_forall ?_
    intro i y j k hjk h hy
    exact le_trans (by gcongr) (h hy)
  · intro y
    by_cases hy : Ev (y.1 ∈ s ∧ ‖y.2‖ = 1)
    · obtain ⟨c, hc, he⟩ := h _ _ hy
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hc
      exact ⟨n, he.mono fun e _ => hn.le.trans e⟩
    · exact ⟨0, (ev_not.mpr hy).mono fun e y => (e y).elim⟩

end Gram

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Soft.Plane
