module

public import OAI.MathematicalPhysics.NewtonianGravity.Directional
public import OAI.MathematicalPhysics.NewtonianGravity.AnalyticAt.Analytic
import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Local
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import OAI.MathematicalPhysics.NewtonianGravity.CAt
import OAI.MathematicalPhysics.NewtonianGravity.Gateaux

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Ejection

open Filter Set
open scoped Topology unitInterval OAI.MathematicalPhysics.NewtonianGravity.FastNormed

/-! ### A Green operator

`Green d` solves `t dz/dt = diag(0, -d) z + t n` with zero initial value,
for continuous input n on [0,1], d nonnegative. (We only use
the derivative at 1 and d strictly positive.) It respects scaling
in time exactly: replacing n(t) by s n(st) gives z(st). -/

variable {d : ℝ}

def weight (d : ℝ) : C(I, ℝ) := .mkD (fun r => (r : ℝ) ^ d) 0

lemma weight_apply (hd : 0 ≤ d) (r : I) : weight d r = (r : ℝ) ^ d :=
  ContinuousMap.mkD_apply_of_continuous
    (continuous_subtype_val.rpow_const fun _ => Or.inr hd)

lemma weight_analytic (hd : 0 < d) : AnalyticAt ℝ weight d := by
  -- Extend powers holomorphically as C([0,1], ℂ)-valued map
  let s := {z : ℂ | 0 < z.re}
  let f (z : ℂ) (t : I) := ((t : ℝ) : ℂ) ^ z
  have hs : IsOpen s := isOpen_lt continuous_const Complex.continuous_re
  have hc : ContinuousOn (Function.uncurry f) (s ×ˢ univ) := fun x hx =>
    ((Complex.continuousAt_ofReal_cpow _ _ (Or.inl hx.1)).comp
      (f := fun y : ℂ × I => ((y.2 : ℝ), y.1)) (x := x)
      (((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst).continuousAt)
    ).continuousWithinAt
  obtain ⟨g, hg, e⟩ := AnalyticOnNhd.exists_curry hs hc fun _ _ hz =>
    (differentiableAt_id.const_cpow (.inr (Complex.ne_zero_of_re_pos hz))).differentiableWithinAt
  refine (AnalyticAt.ngClm ((hg _ (show (d : ℂ) ∈ s from hd)).restrictScalars.comp
    (Complex.ofRealCLM.analyticAt d))
    (Complex.reCLM.compLeftContinuous ℝ I)).congr ?_
  filter_upwards [lt_mem_nhds hd] with x hx
  ext t
  change ((g x) t).re = weight x t
  rw [e _ hx, weight_apply (le_of_lt hx)]
  unfold f
  rw [← Complex.ofReal_cpow t.prop.1]
  rfl

section
variable {Y : Type*} [NormedAddCommGroup Y]

def res (n : C(I, Y)) (t : I) : C(I, Y) :=
  n.comp ⟨(t * ·), continuous_const.mul continuous_id⟩

lemma continuous_res : Continuous (fun p : C(I, Y) × I => res p.1 p.2) :=
  ContinuousMap.continuous_of_continuous_uncurry _
    (continuous_fst.fst.eval (continuous_fst.snd.mul continuous_snd))

def resL [NormedSpace ℝ Y] : C(I, Y) →L[ℝ] C(I, C(I, Y)) where
  toFun n := ⟨res n, continuous_res.comp (continuous_const.prodMk continuous_id)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := ContinuousMap.continuous_of_continuous_uncurry _ continuous_res

end

def coord : C(I, ℝ) := ⟨_, continuous_subtype_val⟩

def avg : C(I, ℝ) →L[ℝ] ℝ :=
  ContinuousMap.evalCLM ℝ 1 ∘L primitiveL ℝ

/-- `green w n t = t * ∫ s in 0..1, w(s) * n(ts)`. -/
def green (w n : C(I, ℝ)) : C(I, ℝ) :=
  coord * avg.compLeftContinuous ℝ I (ContinuousMap.const I w * resL n)

lemma green_apply (w n) (t : I) :
    green w n t = t.val * avg (w * res n t) := rfl

variable {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]

lemma green_analytic {w n : M → C(I, ℝ)} {x} (hw : AnalyticAt ℝ w x) (hn : AnalyticAt ℝ n x) :
    AnalyticAt ℝ (fun y => green (w y) (n y)) x := by
  have hw' := AnalyticAt.ngClm hw (ContinuousLinearMap.const ℝ I)
  have hn' := AnalyticAt.ngClm (G := C(I, C(I, ℝ))) hn (resL (Y := ℝ))
  have h := AnalyticAt.fun_mul (𝕜 := ℝ) (A := C(I, C(I, ℝ))) hw' hn'
  exact (analyticAt_const (v := coord)).fun_mul (AnalyticAt.ngClm h (avg.compLeftContinuous ℝ I))

lemma green_zero (w) : green w 0 = 0 := by
  refine ContinuousMap.ext fun t => ?_
  rw [green_apply, show res (0 : C(I, ℝ)) t = 0 from rfl, mul_zero, map_zero, mul_zero]
  rfl

lemma green_res (w n : C(I, ℝ)) (t r : I) :
    green w (t.val • res n t) r = green w n (t * r) := by
  rw [green_apply, green_apply,
    show res (t.val • res n t) r = t.val • res n (t * r) by
      ext s
      change t.val • n (t * (r * s)) = t.val • n (t * r * s)
      rw [mul_assoc],
    mul_smul_comm, map_smul, smul_eq_mul, ← mul_assoc, mul_comm r.val]
  rfl

local notation "clamp" => projIcc (0:ℝ) 1 zero_le_one

lemma weight_green (hd : 0 ≤ d) (n) (t : I) :
    t.val ^ d * green (weight d) n t = primitiveL ℝ (weight d * n) t := by
  let v := weight d * n
  have h : res v t = t.val ^ d • (weight d * res n t) := by
    ext r
    change weight d (t * r) * n (t * r) = t.val ^ d * (weight d r * n (t * r))
    rw [weight_apply hd, weight_apply hd, ← mul_assoc,
      ← Real.mul_rpow t.prop.1 r.prop.1]; rfl
  rw [green_apply, mul_left_comm, ← smul_eq_mul (a := _ ^ d), ← map_smul, ← h]
  let f (s : ℝ) := v (clamp s)
  have e (r : I) : res v t r = f (t.val * r.val) := by
    change _ = v (clamp (t * r).val)
    rw [projIcc_of_mem _ (t * r).prop]
    rfl
  change t.val • primitiveL ℝ (res v t) 1 = primitiveL ℝ v t
  rw [primitiveL_congr (f := fun s => f (t.val * s)) e,
    intervalIntegral.smul_integral_comp_mul_left f, primitiveL_apply,
    show (1 : I).val = 1 from rfl, mul_zero, mul_one]

lemma rpow_deriv (d : ℝ) : HasDerivAt (fun r : ℝ => r ^ d) d 1 := by
  simpa only [Real.one_rpow, mul_one] using
    Real.hasDerivAt_rpow_const (p := d) (.inl one_ne_zero)

lemma green_deriv (hd : 0 ≤ d) (n) :
    HasDerivWithinAt (fun t => green (weight d) n (clamp t))
      (n 1 - d * green (weight d) n 1) I 1 := by
  have h := (primitiveL_deriv (weight d * n) unitInterval.one_mem).div
    (rpow_deriv d).hasDerivWithinAt (by rw [Real.one_rpow]; exact one_ne_zero)
  rw [show clamp 1 = 1 by rw [projIcc_of_mem _ unitInterval.one_mem]; rfl,
      ← weight_green hd, ContinuousMap.mul_apply, weight_apply hd,
      show (1 : I).val = 1 from rfl, Real.one_rpow, one_mul, mul_one, one_mul, one_pow,
      div_one, mul_comm _ d] at h
  refine h.congr_of_eventuallyEq_of_mem ?_ unitInterval.one_mem
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)] with t ht ht'
  simp only [Pi.div_apply]
  apply (eq_div_iff (Real.rpow_pos_of_pos ht' _).ne').mpr
  rw [mul_comm, projIcc_of_mem _ ht]
  exact weight_green hd n ⟨t, ht⟩

public abbrev Plane := ℝ × ℝ

def fstL := (ContinuousLinearMap.fst ℝ ℝ ℝ).compLeftContinuous ℝ I
def sndL := (ContinuousLinearMap.snd ℝ ℝ ℝ).compLeftContinuous ℝ I

def Green (d : ℝ) (n : C(I, Plane)) : C(I, Plane) :=
  (green (weight 0) (fstL n)).prodMk (green (weight d) (sndL n))

lemma Green_zero (d) : Green d 0 = 0 := by
  rw [Green, map_zero, map_zero, green_zero, green_zero]
  rfl

lemma Green_res (d n) (t : I) :
    Green d (t.val • res n t) = res (Green d n) t :=
  ContinuousMap.ext fun r => Prod.ext
    (green_res (weight 0) (fstL n) t r) (green_res (weight d) (sndL n) t r)

lemma Green_deriv (hd : 0 ≤ d) (n) :
    HasDerivWithinAt (fun t => Green d n (clamp t))
      ((n 1).1, (n 1).2 - d * (Green d n 1).2) I 1 := by
  have h := green_deriv le_rfl (fstL n)
  rw [zero_mul, sub_zero] at h
  exact h.prodMk (green_deriv hd (sndL n))

lemma pairCurves {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {f : M → C(I, Y)} {g : M → C(I, Z)} {x}
    (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) :
    AnalyticAt ℝ (fun y => (f y).prodMk (g y)) x :=
  AnalyticAt.ngClm (hf.prod hg) (ContinuousMap.prodMkL ℝ)

lemma Green_analytic {d : M → ℝ} {n : M → C(I, Plane)} {x}
    (hd : AnalyticAt ℝ d x) (hp : 0 < d x) (hn : AnalyticAt ℝ n x) :
    AnalyticAt ℝ (fun y => Green (d y) (n y)) x :=
  pairCurves (green_analytic analyticAt_const (AnalyticAt.ngClm hn fstL))
    (green_analytic ((weight_analytic hp).comp hd) (AnalyticAt.ngClm hn sndL))

/-! ### An analytic saddle in diagonal coordinates -/

/-- Parameter `m : M` (in an open set). System `Dq=2q, Dy=F(m,q,y)`
with `y` in modal coordinates. We seek an analytic parametrization

  y = B • coeff(m,q,B)

conjugating `DB=aB` into this system; i.e., at the level of vector fields.
`coeff(m,0,0)` must be `(1,0)`. -/
public structure Saddle (M : Type*) [NormedAddCommGroup M] [NormedSpace ℝ M] where
  dom : Set M
  isOpen : IsOpen dom
  a : M → ℝ
  b : M → ℝ
  ha {m} : m ∈ dom → 1 < a m
  hb {m} : m ∈ dom → 0 < b m
  a_analytic {m} : m ∈ dom → AnalyticAt ℝ a m
  b_analytic {m} : m ∈ dom → AnalyticAt ℝ b m
  F : M × ℝ × Plane → Plane
  analytic {m} : m ∈ dom → AnalyticAt ℝ F (m, 0)
  zero {m} : m ∈ dom → ∀ q, F (m, q, 0) = 0
  lin {m} : m ∈ dom → ∀ v : ℝ × Plane,
    Dx 0 v (fun z => F (m, z)) (a m * v.2.1, -b m * v.2.2)

namespace Saddle

variable (S : Saddle M) {m : M}
open scoped ContDiff

/-! ### Factoring the nonlinearity

Near `(m,0)`, factor out y using Hadamard's lemma: `F(m,q,y) = L(m,q,y) y`.
Applying the lemma again writes `L` as its value at `(m,0)`
(the diagonal operator) plus `K(m,q,y) (q,y)`. -/

def regroup (x : M × ℝ × Plane) := ((x.1, x.2.1), x.2.2)
def F' (x : (M × ℝ) × Plane) := S.F (x.1.1, x.1.2, x.2)
def L := hdmd S.F' ∘ regroup
def K := hdmd S.L

lemma regroup_cd : ContDiffAt ℝ ω regroup (m, 0) :=
  (contDiffAt_fst.prodMk contDiffAt_snd.fst).prodMk contDiffAt_snd.snd

lemma F'_cd (hm : m ∈ S.dom) : ContDiffAt ℝ ω S.F' ((m, 0), 0) :=
  (S.analytic hm).contDiffAt.comp ((m, 0), 0)
    (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.prodMk contDiffAt_snd))

lemma L_cd (hm : m ∈ S.dom) : ContDiffAt ℝ ω S.L (m, 0) :=
  (ContDiffAt.hdmd (S.F'_cd hm) le_top).comp (m, 0) regroup_cd

-- Composite version to avoid synthesizing instances on spaces of CLMs
lemma analytic_hdmd_apply {Y Z X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    {l : M × Y → Z} {f : X → M × Y} {g : X → Y} {x}
    (hl : ContDiffAt ℝ ω l (m, 0))
    (hf : AnalyticAt ℝ f x) (he : f x = (m, 0)) (hg : AnalyticAt ℝ g x) :
    AnalyticAt ℝ (fun t => hdmd l (f t) (g t)) x := by
  have h := ((ContDiffAt.hdmd (m := ω) hl le_top).analyticAt)
  rw [← he] at h
  exact AnalyticAt.ngClmApply (h.comp hf) hg

lemma L_zero (hm : m ∈ S.dom) (v : Plane) :
    S.L (m, 0) v = (S.a m * v.1, -S.b m * v.2) := by
  change hdmd S.F' ((m, 0), 0) _ = _
  rw [hdmd_zero]
  have hi := Dx.id (0 : ℝ × Plane) (0, v)
  have h := Dx.comp (f := fun z : ℝ × Plane => ((m, z.1), z.2)) (x := 0)
    (Dx.fderiv ((S.F'_cd hm).differentiableAt (by decide)) (0, v))
    (((Dx.const _ _ m).prodMk hi.fst).prodMk hi.snd)
  exact h.eq.symm.trans (S.lin hm _).eq

lemma factor (hm : m ∈ S.dom) :
    ∀ᶠ x in 𝓝 (m, 0),
      S.F x = S.L (x.1, 0) x.2.2 + S.K x x.2 x.2.2 := by
  have hl : ∀ᶠ x in 𝓝 (m, 0), S.L x x.2.2 = S.F x - S.F (x.1, x.2.1, 0) :=
    regroup_cd.continuousAt.eventually (ContDiffAt.eventually_hdmd_apply (S.F'_cd hm) (by decide))
  have hk : ∀ᶠ x in 𝓝 (m, 0), S.K x x.2 = S.L x - S.L (x.1, 0) :=
    ContDiffAt.eventually_hdmd_apply (S.L_cd hm) (by decide)
  filter_upwards [continuousAt_fst.eventually (S.isOpen.mem_nhds hm), hl, hk] with x hx h h'
  rw [S.zero hx, sub_zero] at h
  rw [h', sub_apply, h, add_sub_cancel]

/-! ### Integral equation

Write `D = t d/dt`. Seek a curve `y(t) = B t^a Y(t)` on (0,1] solving
the system with `q(t) = Q t²`. Substituting and dividing out the prefactor,

  DY = diag(0, -(a+b)) Y + t N

where `t N` comes from the `K` term, evaluated at `(q(t), y(t))`.
Here `N` depends analytically on the values of

  ((m,Q,B), t, w, Y(t))

where `w=t^(a-1)`; in particular, continuous at 0.
The equation we solve for the continuous curve Y is then
`Y = const (1,0) + Green (a+b) N`. -/

abbrev Input (M : Type*) := (M × Plane) × ℝ × ℝ × Plane

/-- Data `(q(t), y(t))` divided by t. -/
def off (x : Input M) : ℝ × Plane :=
  (x.1.2.1 * x.2.1, (x.1.2.2 * x.2.2.1) • x.2.2.2)

def pointN (x : Input M) : Plane :=
  S.K (x.1.1, x.2.1 • off x) (off x) x.2.2.2

omit [NormedAddCommGroup M] [NormedSpace ℝ M] in
lemma off_zero (p) : off ((m, 0), p) = 0 := by
  change ((0 : ℝ) * _, ((0 : ℝ) * _) • _) = _
  rw [zero_mul, zero_mul, zero_smul]; rfl

lemma pointN_zero (p) : S.pointN ((m, 0), p) = 0 := by
  rw [pointN, off_zero, map_zero]; rfl

lemma pointN_analytic (hm : m ∈ S.dom) (p) : AnalyticAt ℝ S.pointN ((m, 0), p) := by
  have hi : AnalyticAt ℝ (fun x : Input M => x) ((m, 0), p) := analyticAt_id
  have hr := AnalyticAt.ngFst (AnalyticAt.ngSnd hi)
  have hy := AnalyticAt.ngSnd (AnalyticAt.ngSnd (AnalyticAt.ngSnd hi))
  have ho : AnalyticAt ℝ off ((m, 0), p) :=
    ((AnalyticAt.ngFst (AnalyticAt.ngSnd (AnalyticAt.ngFst hi))).fun_mul hr).prod
      (((AnalyticAt.ngSnd (AnalyticAt.ngSnd (AnalyticAt.ngFst hi))).fun_mul
        (AnalyticAt.ngFst (AnalyticAt.ngSnd (AnalyticAt.ngSnd hi)))).smul hy)
  let v (x : Input M) := (x.1.1, x.2.1 • off x)
  have hv : AnalyticAt ℝ v ((m, 0), p) := (AnalyticAt.ngFst (AnalyticAt.ngFst hi)).prod (hr.smul ho)
  have e : v ((m, 0), p) = (m, 0) := by unfold v; rw [off_zero, smul_zero]
  exact AnalyticAt.ngClmApply (analytic_hdmd_apply (S.L_cd hm) hv e ho) hy

abbrev Curve := C(I, Plane)
abbrev Var (M : Type*) := (M × Plane) × Curve

def inputs (v : Var M) : C(I, Input M) :=
  (ContinuousMap.const I v.1).prodMk
    (coord.prodMk ((weight (S.a v.1.1 - 1)).prodMk v.2))

def N : Var M → Curve :=
  superpose I S.pointN ∘ S.inputs

lemma N_zero (hm : m ∈ S.dom) (Y) : S.N ((m, 0), Y) = 0 :=
  ContinuousMap.ext fun t =>
    (superpose_apply (u := S.inputs ((m, 0), Y)) (f := S.pointN)
      (fun _ => (S.pointN_analytic hm _).continuousAt) t).trans (S.pointN_zero _)

lemma inputs_analytic (hm : m ∈ S.dom) (Y) :
    AnalyticAt ℝ S.inputs ((m, 0), Y) := by
  have hi : AnalyticAt ℝ (fun x : Var M => x) ((m, 0), Y) := analyticAt_id
  have ha := (S.a_analytic hm).comp (f := fun x : Var M => x.1.1)
    (x := ((m, 0), Y)) (AnalyticAt.ngFst (AnalyticAt.ngFst hi))
  have hw := (weight_analytic (sub_pos.mpr (S.ha hm))).comp (x := ((m, 0), Y))
    (f := fun x => S.a x.1.1 - 1) (ha.fun_sub analyticAt_const)
  exact pairCurves (AnalyticAt.ngClm (AnalyticAt.ngFst hi) (.const ℝ I))
    (pairCurves analyticAt_const (pairCurves hw (AnalyticAt.ngSnd hi)))

lemma N_analytic (hm : m ∈ S.dom) (Y) : AnalyticAt ℝ S.N ((m, 0), Y) :=
  (Superpose.analyticAt (u := S.inputs ((m, 0), Y)) (f := S.pointN)
    (fun _ => S.pointN_analytic hm _)).comp (S.inputs_analytic hm Y)

def Evaluates (v : Var M) : Prop := ∀ t, S.N v t = S.pointN (S.inputs v t)

lemma eventually_eval (hm : m ∈ S.dom) (Y) :
    ∀ᶠ v in 𝓝 ((m, 0), Y), S.Evaluates v := by
  have hu (t) : AnalyticAt ℝ S.pointN (S.inputs ((m, 0), Y) t) := S.pointN_analytic hm _
  filter_upwards [(S.inputs_analytic hm Y).continuousAt.eventually
    (Superpose.eventually fun t => (hu t).eventually_analyticAt)] with v hv
  exact superpose_apply (fun t => (hv t).continuousAt)

def gap (m) := S.a m + S.b m

lemma gap_pos (hm : m ∈ S.dom) : 0 < S.gap m :=
  add_pos (zero_lt_one.trans (S.ha hm)) (S.hb hm)

def start : Curve := .const I (1, 0)

def T (v : Var M) : Curve :=
  start + Green (S.gap v.1.1) (S.N v)

def Fixed (v : Var M) := v.2 = S.T v

def sol : M × Plane → Curve := Local.choose S.Fixed (fun _ => start)

/-- Coefficient function over parameters, scaled energy, and amplitude. -/
public def coeff (x : M × Plane) : Plane := S.sol x 1

/-- Parametrization by scaled energy and amplitude. -/
@[expose] public def param (m : M) (p : Plane) : Plane := p.2 • S.coeff (m, p)

section
variable [CompleteSpace M]

-- At zero energy/amplitude, N vanishes even with Y arbitrary in the
-- input. So the right side T of the fixed point equation is constant
-- in Y there; the implicit function theorem applies immediately.
lemma branch (hm : m ∈ S.dom) : Local.Branch S.Fixed S.sol (m, 0) start := by
  refine Local.branch_fixed ?_ ?_
  · have hg : AnalyticAt ℝ S.gap m := (S.a_analytic hm).add (S.b_analytic hm)
    exact analyticAt_const.fun_add (Green_analytic
      (hg.comp (f := fun x : Var M => x.1.1) (x := ((m, 0), start))
        (AnalyticAt.ngFst (AnalyticAt.ngFst analyticAt_id)))
      (S.gap_pos hm) (S.N_analytic hm _))
  · intro z; rw [T, S.N_zero hm, Green_zero, add_zero]

public lemma coeff_zero (hm : m ∈ S.dom) : S.coeff (m, 0) = (1, 0) := by
  rw [coeff, (S.branch hm).eq]; rfl

public lemma coeff_analytic (hm : m ∈ S.dom) : AnalyticAt ℝ S.coeff (m, 0) :=
  AnalyticAt.ngClm (S.branch hm).analytic (ContinuousMap.evalCLM ℝ 1)

public lemma param_analytic (hm : m ∈ S.dom) :
    AnalyticAt ℝ (fun x : M × Plane => S.param x.1 x.2) (m, 0) :=
  (AnalyticAt.ngSnd (AnalyticAt.ngSnd analyticAt_id)).smul (S.coeff_analytic hm)

end

/-! ### Conjugacy

It remains to check that the analytic parametrization carries
the claimed vector field. The integral equation gets us the
derivative in t (at 1 from the left will suffice), using
`Green_deriv`. To relate that to the parameter derivative,
we first observe that scaling of t preserves the integral
equation provided we scale Q and B in the natural way. -/

def scale (m : M) (p : Plane) (s : ℝ) : Plane :=
  (p.1 * s ^ 2, p.2 * s ^ (S.a m))

lemma scale_one (p) : S.scale m p 1 = p := by
  rw [scale, one_pow, Real.one_rpow, mul_one, mul_one]

lemma scale_deriv (p : Plane) :
    HasDerivAt (S.scale m p) (2 * p.1, S.a m * p.2) 1 := by
  have h : HasDerivAt (fun x : ℝ => x ^ 2) 2 1 := by
    simpa only [one_pow, mul_one, Nat.cast_ofNat] using hasDerivAt_pow 2 (1 : ℝ)
  rw [mul_comm, mul_comm _ p.2]
  exact (h.const_mul _).prodMk ((rpow_deriv _).const_mul _)

def shift (v : Var M) (s : I) : Var M :=
  ((v.1.1, S.scale v.1.1 v.1.2 s.val), res v.2 s)

lemma off_shift {v : Var M} (hm : v.1.1 ∈ S.dom) (s t : I) :
    off (S.inputs (S.shift v s) t) = s.val • off (S.inputs v (s * t)) := by
  apply Prod.ext
  · change v.1.2.1 * s.val ^ 2 * t.val = s.val * (v.1.2.1 * (s.val * t.val))
    rw [sq, mul_assoc, mul_assoc, mul_left_comm v.1.2.1]
  · let a := S.a v.1.1
    have ha : 0 ≤ a - 1 := sub_nonneg.mpr (S.ha hm).le
    change (v.1.2.2 * s.val ^ a * weight (a - 1) t) • v.2 (s * t) =
      s.val • (v.1.2.2 * weight (a - 1) (s * t)) • v.2 (s * t)
    have he : s.val ^ a = s.val * s.val ^ (a - 1) := by
      simpa only [add_sub_cancel, Real.rpow_one] using
        Real.rpow_add_of_nonneg s.prop.1 zero_le_one ha
    rw [smul_smul, weight_apply ha, weight_apply ha,
      show (s * t).val = s.val * t.val from rfl, Real.mul_rpow s.prop.1 t.prop.1,
      he, mul_assoc, mul_assoc, mul_left_comm v.1.2.2]

lemma fixed_shift {v : Var M} (hm : v.1.1 ∈ S.dom) (hf : S.Fixed v)
    (he : S.Evaluates v) {s : I} (hs : S.Evaluates (S.shift v s)) :
    S.Fixed (S.shift v s) := by
  have hn : S.N (S.shift v s) = s.val • res (S.N v) s := by
    refine ContinuousMap.ext fun t => ?_
    change _ = s.val • S.N v (s * t)
    rw [hs, he, pointN, pointN, S.off_shift hm]
    change S.K (_, t.val • _) _ _ = _
    rw [smul_smul, mul_comm t.val, map_smul]
    rfl
  change res v.2 s = start + Green (S.gap v.1.1) _
  rw [hn, Green_res, hf]
  rfl

lemma tendsto_shift (v : Var M) : Tendsto (S.shift v) (𝓝 1) (𝓝 v) := by
  have h : ContinuousAt (S.shift v) 1 :=
    (continuousAt_const.prodMk ((S.scale_deriv _).continuousAt.comp
      (f := fun s : I => s.val) (x := 1) continuous_subtype_val.continuousAt)).prodMk
        (continuous_res.comp (continuous_const.prodMk continuous_id)).continuousAt
  have e : S.shift v 1 = v := by
    rw [shift, show (1 : I).val = 1 from rfl, scale_one]
    exact Prod.ext rfl (ContinuousMap.ext fun t => congrArg v.2 (one_mul t))
  exact (congrArg (fun w => Tendsto (S.shift v) _ (𝓝 w)) e).mp h

lemma scale_conj {x : M × Plane} (hm : x.1 ∈ S.dom)
    (h : Local.Branch S.Fixed S.sol x (S.sol x))
    (he : ∀ᶠ v in 𝓝 (x, S.sol x), S.Evaluates v) :
    ∀ᶠ t in 𝓝[I] (1 : ℝ), S.coeff (x.1, S.scale x.1 x.2 t) = S.sol x (clamp t) := by
  have hc : Tendsto clamp (𝓝[I] (1 : ℝ)) (𝓝 1) := by
    have h' : Tendsto clamp (𝓝[I] (1 : ℝ)) (𝓝 (clamp 1)) :=
      continuous_projIcc.continuousWithinAt
    rw [projIcc_of_mem _ unitInterval.one_mem] at h'
    exact h'
  filter_upwards [hc.eventually ((S.tendsto_shift _).eventually (h.graph.and he)),
    self_mem_nhdsWithin] with t ht hti
  rw [projIcc_of_mem _ hti] at ht ⊢
  have eq := ht.1.mp
    (S.fixed_shift hm h.solves.self_of_nhds he.self_of_nhds ht.2)
  change S.sol (x.1, S.scale x.1 x.2 t) = res _ _ at eq
  rw [coeff, eq]
  exact congrArg (S.sol x) (mul_one _)

lemma diag_identity (a b : ℝ) (y n : Plane) :
    (a * y.1, -b * y.2) + n - a • y =
      (n.1, n.2 - (a + b) * y.2) := by
  apply Prod.ext
  · exact add_sub_cancel_left _ _
  · change -b * y.2 + n.2 - a * y.2 = _
    rw [neg_mul, neg_add_eq_sub, sub_sub, add_mul, add_comm (b * _)]

lemma fixed_deriv {v : Var M} (hm : v.1.1 ∈ S.dom) (hf : S.Fixed v) :
    HasDerivWithinAt (fun t => v.2 (clamp t))
      (S.L (v.1.1, 0) (v.2 1) + S.N v 1 - S.a v.1.1 • v.2 1) I 1 := by
  rw [S.L_zero hm, diag_identity, hf]
  have e : (S.T v 1).2 = (Green (S.gap v.1.1) (S.N v) 1).2 := zero_add _
  rw [e]
  exact (Green_deriv (S.gap_pos hm).le (S.N v)).const_add (1, 0)

lemma endpoint {x : M × Plane} (hm : x.1 ∈ S.dom) (he : S.Evaluates (x, S.sol x)) :
    S.N (x, S.sol x) 1 =
      S.K (x.1, x.2.1, S.param x.1 x.2) (x.2.1, S.param x.1 x.2) (S.coeff x) := by
  rw [he]
  change S.pointN (x, 1, weight (S.a x.1 - 1) 1, S.coeff x) = _
  rw [weight_apply (sub_nonneg.mpr (S.ha hm).le),
    show (1 : I).val = 1 from rfl, Real.one_rpow]
  simp only [pointN, off, mul_one, one_smul]
  rfl

lemma of_scale_deriv {p : Plane} {g : Plane → Plane} {g'}
    (hg : DifferentiableAt ℝ g p)
    (h : HasDerivWithinAt (fun t => g (S.scale m p t)) g' I 1) :
    Dx p (2 * p.1, S.a m * p.2) g g' := by
  have hg' : HasFDerivAt g (fderiv ℝ g p) (S.scale m p 1) := by
    rw [scale_one]
    exact hg.hasFDerivAt
  refine Dx.mk hg ((uniqueDiffOn_Icc zero_lt_one 1 unitInterval.one_mem).eq_deriv I ?_ h)
  exact (hg'.comp_hasDerivAt 1 (S.scale_deriv _)).hasDerivWithinAt

variable [CompleteSpace M]

lemma coeff_ode (hm : m ∈ S.dom) :
    ∀ᶠ x in 𝓝 (m, 0),
      Dx x.2 (2 * x.2.1, S.a x.1 * x.2.2) (fun p => S.coeff (x.1, p))
        (S.L (x.1, 0) (S.coeff x) +
          S.K (x.1, x.2.1, S.param x.1 x.2) (x.2.1, S.param x.1 x.2) (S.coeff x) -
          S.a x.1 • S.coeff x) := by
  have he := (tendsto_id.prodMk_nhds (S.branch hm).tendsto).eventually
    (eventually_eventually_nhds.mpr (S.eventually_eval hm _))
  filter_upwards [continuousAt_fst.eventually (S.isOpen.mem_nhds hm),
    (S.branch hm).eventually, he, (S.coeff_analytic hm).eventually_analyticAt]
    with x hx h he ha
  apply S.of_scale_deriv
  · exact (ha.comp (f := fun p => (x.1, p)) (x := x.2)
      (analyticAt_const.prod analyticAt_id)).differentiableAt
  · rw [← S.endpoint hx he.self_of_nhds]
    exact (S.fixed_deriv (v := (x, S.sol x)) hx h.solves.self_of_nhds).congr_of_eventuallyEq_of_mem
      (S.scale_conj (x := x) hx h he) unitInterval.one_mem

/-- The parametrization carries the diagonal growing model
to the nonlinear field, locally at each good parameter. -/
public lemma param_ode (hm : m ∈ S.dom) :
    ∀ᶠ x in 𝓝 (m, 0),
      Dx x.2 (2 * x.2.1, S.a x.1 * x.2.2) (S.param x.1)
        (S.F (x.1, x.2.1, S.param x.1 x.2)) := by
  have h : Tendsto (fun x : M × Plane => (x.1, x.2.1, S.param x.1 x.2))
      (𝓝 (m, 0)) (𝓝 (m, 0)) := by
    have h := (S.param_analytic hm).continuousAt.tendsto
    rw [show S.param m 0 = 0 from zero_smul ℝ _] at h
    exact continuousAt_fst.prodMk_nhds (continuousAt_snd.fst.prodMk_nhds h)
  filter_upwards [S.coeff_ode hm, h.eventually (S.factor hm)] with x hc hf
  refine ((Dx.id ..).snd.smul hc).congr ?_
  rw [hf]
  simp only [param, map_smul]
  rw [smul_sub, smul_add, smul_smul, mul_comm x.2.2, add_sub_cancel]

/-! ### Exhaustion

A scalar residual `r` measuring transverse displacement from our manifold.
Its material derivative `G` vanishes on the manifold and has strictly
negative transverse derivative near zero; thus `r²` decreases. This
already shows any solution converging to zero backwards is eventually
on the manifold. -/

lemma sq_decay {r : ℝ → ℝ} (h0 : Tendsto r atBot (𝓝 0))
    (h : ∀ᶠ t in atBot, ∃ v, HasDerivAt r v t ∧ r t * v ≤ 0) :
    ∀ᶠ t in atBot, r t = 0 := by
  let s (t) := r t ^ 2
  have hs : Tendsto s atBot (𝓝 0) := by simpa only [zero_pow (by decide : 2 ≠ 0)] using h0.pow 2
  have hd : ∀ᶠ t in atBot, DifferentiableAt ℝ s t ∧ deriv s t ≤ 0 := by
    refine h.mono fun t ht => ?_
    obtain ⟨v, hv, hm⟩ := ht
    have hs : HasDerivAt s (2 * r t * v) t := by
      simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using hv.fun_pow 2
    refine ⟨hs.differentiableAt, ?_⟩
    rw [hs.deriv, mul_assoc]
    exact mul_nonpos_of_nonneg_of_nonpos zero_le_two hm
  obtain ⟨T, hd⟩ := eventually_atBot.mp hd
  have hc : DifferentiableOn ℝ s (Iic T) := fun t h => (hd t h).1.differentiableWithinAt
  have ha := antitoneOn_of_deriv_nonpos (convex_Iic T) hc.continuousOn
    (hc.mono interior_subset) fun t h => (hd t (show t ∈ Iic T from interior_subset h)).2
  refine (eventually_le_atBot T).mono fun t ht => sq_eq_zero_iff.mp (le_antisymm ?_ (sq_nonneg _))
  exact ge_of_tendsto hs ((eventually_le_atBot t).mono fun _ h => ha (h.trans ht) ht h)

lemma residual {Z P : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    {V : Z → Z} {i : P → Z} {p : Z → P} {r : Z → ℝ} {v : Z} {c : ℝ} {z : ℝ → Z}
    (hV : AnalyticAt ℝ V 0) (hV0 : V 0 = 0) (hc : c < 0) (hv : Dx 0 v V (c • v))
    (hr : AnalyticAt ℝ r 0) (hrv : Dx 0 v r 1)
    (hi : ContinuousAt i 0) (hi0 : i 0 = 0)
    (ht : ∀ᶠ q in 𝓝 0, ∃ w, Dx q w i (V (i q)))
    (hu : ∀ᶠ q in 𝓝 0, r (i q) = 0)
    (hp : Tendsto p (𝓝 0) (𝓝 0))
    (he : ∀ᶠ x in 𝓝 0, i (p x) + r x • v = x)
    (hz : Tendsto z atBot (𝓝 0))
    (hd : ∀ᶠ t in atBot, ∃ b : ℝ, 0 ≤ b ∧ HasDerivAt z (b • V (z t)) t) :
    ∀ᶠ t in atBot, i (p (z t)) = z t := by
  let G x := fderiv ℝ r x (V x)
  have hG : ContDiffAt ℝ ω G 0 := (AnalyticAt.ngClmApply hr.fderiv hV).contDiffAt
  have hGv : Dx 0 v G c := by
    refine ((Dx.fderiv hr.fderiv.differentiableAt v).clm_apply hv).congr ?_
    rw [hV0, map_zero, zero_add, map_smul, hrv.eq, smul_eq_mul, mul_one]
  have hi' : Tendsto i (𝓝 0) (𝓝 0) := hi0 ▸ hi.tendsto
  have hg : ∀ᶠ q in 𝓝 0, G (i q) = 0 := by
    filter_upwards [ht, eventually_eventually_nhds.mpr hu,
      hi'.eventually hr.eventually_analyticAt] with q ht hu ha
    obtain ⟨w, hw⟩ := ht
    exact ((Dx.fderiv ha.differentiableAt _).comp hw).eq.symm.trans
      ((Dx.const q w (0 : ℝ)).congr_of_eventuallyEq hu).eq
  have hneg : ∀ᶠ a in 𝓝 ((0 : Z), 0), secantL G a.1 a.2 v < 0 := by
    refine (((ContDiffAt.secantL (m := ω) hG le_top).continuousAt.clm_apply
      continuousAt_const).eventually (gt_mem_nhds ?_))
    change secantL G 0 0 v < 0
    rw [secantL_self, hGv.eq]
    exact hc
  have hrG : ∀ᶠ x in 𝓝 0, r x * G x ≤ 0 := by
    have ha := (hi'.comp hp).prodMk_nhds tendsto_id
    filter_upwards [ha.eventually hneg,
      ha.eventually (ContDiffAt.eventually_secantL_apply hG (by decide)),
      hp.eventually hg, he] with x hn hsec h0 hx
    change secantL G (i (p x)) x (x - i (p x)) = G x - G (i (p x)) at hsec
    rw [h0, sub_zero, show x - i (p x) = r x • v from sub_eq_iff_eq_add'.mpr hx.symm,
      map_smul, smul_eq_mul] at hsec
    rw [← hsec, ← mul_assoc]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg _) hn.le
  have h0 : r 0 = 0 := by rw [← hi0]; exact hu.self_of_nhds
  have herr : ∀ᶠ t in atBot, r (z t) = 0 := by
    apply sq_decay (h0 ▸ hr.continuousAt.tendsto.comp hz)
    filter_upwards [hz.eventually hrG, hz.eventually hr.eventually_analyticAt, hd] with t hg ha hd
    obtain ⟨b, hb, hd⟩ := hd
    refine ⟨_, ha.differentiableAt.hasFDerivAt.comp_hasDerivAt t hd, ?_⟩
    rw [map_smul, smul_eq_mul, mul_left_comm]
    exact mul_nonpos_of_nonneg_of_nonpos hb hg
  filter_upwards [hz.eventually he, herr] with t he he'
  rwa [he', zero_smul, add_zero] at he

def base (m : M) (u : Plane) : Plane :=
  (u.1, (S.param m u).1)

lemma param_at (hm : m ∈ S.dom) : AnalyticAt ℝ (S.param m) 0 :=
  (S.param_analytic hm).comp (f := fun u => (m, u)) (x := (0 : Plane))
    (analyticAt_const.prod analyticAt_id)

lemma dx_param_zero (hm : m ∈ S.dom) (w : Plane) :
    Dx 0 w (S.param m) (w.2, 0) := by
  have hy : AnalyticAt ℝ (fun u => S.coeff (m, u)) (0 : Plane) :=
    (S.coeff_analytic hm).comp (f := fun u => (m, u)) (x := (0 : Plane))
      (analyticAt_const.prod analyticAt_id)
  refine ((Dx.id ..).snd.smul (Dx.fderiv hy.differentiableAt w)).congr ?_
  simp only [Prod.snd_zero, zero_smul, add_zero, S.coeff_zero hm]
  exact Prod.ext (mul_one _) (mul_zero _)

-- Present the manifold as a graph over (q, growing coordinate).
lemma base_inverse (hm : m ∈ S.dom) :
    ∃ g, AnalyticAt ℝ g (0 : Plane) ∧ g 0 = 0 ∧
      (∀ᶠ u in 𝓝 0, S.base m (g u) = u) ∧
      (∀ᶠ u in 𝓝 0, g (S.base m u) = u) := by
  have hb : AnalyticAt ℝ (S.base m) 0 := (AnalyticAt.ngFst analyticAt_id).prod
    (AnalyticAt.ngFst (S.param_at hm))
  have hb0 : S.base m 0 = 0 := by simp only [base, param, Prod.snd_zero, zero_smul]; rfl
  have hd : HasFDerivAt (S.base m) (.id ℝ Plane) 0 :=
    Dx.hasFDerivAt fun w => (Dx.id 0 w).fst.prodMk (S.dx_param_zero hm w).fst
  have hi : (fderiv ℝ (S.base m) 0).IsInvertible := by
    rw [hd.fderiv]
    exact ⟨.refl ℝ Plane, rfl⟩
  obtain ⟨g, h0, ha, hr, hl⟩ := (AnalyticAt.cAt (n := ω) hb).exists_inverse (by decide) hi
  rw [hb0] at h0 ha hr
  exact ⟨g, ha.contDiffAt.analyticAt, h0, hr, hl⟩

/-- Any solution (allowing positive speed changes) converging backwards
to the rest point lies eventually in our parametrization. -/
public lemma exhaust (hm : m ∈ S.dom) {z : ℝ → ℝ × Plane}
    (hz : Tendsto z atBot (𝓝 0))
    (hd : ∀ᶠ t in atBot, ∃ b : ℝ, 0 ≤ b ∧
      HasDerivAt z (b • (2 * (z t).1, S.F (m, z t))) t) :
    ∃ B : ℝ → ℝ, Tendsto B atBot (𝓝 0) ∧
      ∀ᶠ t in atBot, S.param m ((z t).1, B t) = (z t).2 := by
  let V (x : ℝ × Plane) := (2 * x.1, S.F (m, x))
  let v : ℝ × Plane := (0, 0, 1)
  have hF : AnalyticAt ℝ (fun x => S.F (m, x)) 0 :=
    (S.analytic hm).comp (f := fun u => (m, u)) (x := (0 : ℝ × Plane))
      (analyticAt_const.prod analyticAt_id)
  have hV : AnalyticAt ℝ V 0 := (analyticAt_const.fun_mul (AnalyticAt.ngFst analyticAt_id)).prod hF
  have hV0 : V 0 = 0 := Prod.ext (mul_zero _) (S.zero hm 0)
  have hv : Dx 0 v V (-S.b m • v) := by
    refine (((Dx.id 0 v).fst.const_mul _).prodMk (S.lin hm _)).congr ?_
    simp [v]
  let i (u : Plane) := (u.1, S.param m u)
  have hi := (AnalyticAt.ngFst analyticAt_id).prod (S.param_at hm)
  have hi0 : i 0 = 0 := Prod.ext rfl (zero_smul ℝ _)
  have ht : ∀ᶠ u in 𝓝 0, ∃ w, Dx u w i (V (i u)) :=
    ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
      (S.param_ode hm)).mono fun u hu => ⟨_, (Dx.id ..).fst.prodMk hu⟩
  obtain ⟨g, hg, hg0, right, left⟩ := S.base_inverse hm
  let pr (x : ℝ × Plane) : Plane := (x.1, x.2.1)
  have hpr : AnalyticAt ℝ pr 0 := (AnalyticAt.ngFst analyticAt_id).prod
    (AnalyticAt.ngFst (AnalyticAt.ngSnd analyticAt_id))
  let W (u : Plane) := (S.param m (g u)).2
  have hw : AnalyticAt ℝ W (pr 0) := by
    have : AnalyticAt ℝ (S.param m) (g 0) := hg0.symm ▸ S.param_at hm
    exact AnalyticAt.ngSnd (this.comp hg)
  let r (x) := x.2.2 - W (pr x)
  have hr : AnalyticAt ℝ r 0 :=
    (AnalyticAt.ngSnd (AnalyticAt.ngSnd analyticAt_id)).fun_sub (hw.comp hpr)
  have hrv : Dx 0 v r 1 := by
    have dh := Dx.id 0 v
    have hp : Dx 0 v pr 0 := dh.fst.prodMk dh.snd.fst
    refine (dh.snd.snd.sub ((Dx.fderiv hw.differentiableAt _).comp hp)).congr ?_
    rw [map_zero, sub_zero]
  have hu : ∀ᶠ u in 𝓝 0, r (i u) = 0 :=
    left.mono fun u h => by
      change (S.param m u).2 - (S.param m (g (S.base m u))).2 = _
      rw [h, sub_self]
  let p := g ∘ pr
  have hp : Tendsto p (𝓝 0) (𝓝 0) :=
    (show Tendsto g (𝓝 0) (𝓝 0) by simpa only [hg0] using hg.continuousAt.tendsto).comp
      hpr.continuousAt.tendsto
  have he : ∀ᶠ x in 𝓝 0, i (p x) + r x • v = x := by
    refine (hpr.continuousAt.eventually right).mono fun x h => ?_
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change _ + r x * 0 = _
      rw [mul_zero, add_zero]; have h' := congrArg Prod.fst h; exact h'
    · change _ + r x * 0 = _
      rw [mul_zero, add_zero]; exact congrArg Prod.snd h
    · change W (pr x) + (x.2.2 - W (pr x)) * 1 = _
      rw [mul_one, add_sub_cancel]
  refine ⟨fun t => (p (z t)).2, (hp.comp hz).snd_nhds, ?_⟩
  refine (residual hV hV0 (neg_neg_of_pos (S.hb hm)) hv hr hrv hi.continuousAt
    hi0 ht hu hp he hz hd).mono fun t h => ?_
  have hq : (p (z t)).1 = (z t).1 := congrArg Prod.fst h
  rw [← hq]
  exact congrArg Prod.snd h

end Saddle

end OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Ejection
