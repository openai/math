module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Dial
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIFT
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Abel coordinates: the construction

Work with a global diffeomorphism (we arrange this later by cutoff).
Lift each step in either direction to the blow-up in detuning and position.
The defect of an explicit primitive is split directionally, then summed along
orbits. We define the clocks `reading`; their difference has exact normalization.
We prove smooth stability at the finite stages, including as scale goes to zero,
and prepare estimates for the infinite sum.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Dial

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology ContDiff FastInstances FastInstances.Normed

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {l : Filter ι} {m : ℕ} {e : E}

variable
  {G : ι → E → ℝ → ℝ} {g : E → ℝ → ℝ}
  {φ : ℝ → ℝ} {D a w d x : ℝ}

/-! ## A secant from zero -/

def sec (φ : ℝ → ℝ) (x : ℝ) := ∫ t in (0 : ℝ)..1, deriv φ (t * x)

private lemma sec_zero : sec φ 0 = deriv φ 0 := by simp [sec]

private lemma sec_id (h : ContDiff ℝ 1 φ) (x : ℝ) : φ x = φ 0 + x * sec φ x := by
  unfold sec
  rw [mul_comm, ← intervalIntegral.integral_mul_const,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => φ (t*x))]
  · simp
  · intro t _
    have hh : HasDerivAt (fun t => t*x) x t := by
      simpa using (hasDerivAt_id' t).mul_const x
    exact (h.differentiable one_ne_zero _).hasDerivAt.comp t hh
  · exact (((h.continuous_deriv le_rfl).comp (continuous_id.mul continuous_const)).mul
      continuous_const).intervalIntegrable ..

abbrev Series (n : ℕ) (l : Filter ι) (G : ι → E → ℝ → ℝ) (g : E → ℝ → ℝ) (e : E) :=
  ∀ x, TendsCAt n l (fun i p => G i p.1 p.2) (fun p => g p.1 p.2) (e, x)

private lemma Series.sec (h : Series (m+1) l G g e) :
    Series m l (fun i y => Dial.sec (G i y)) (fun y => Dial.sec (g y)) e := by
  intro x
  refine TendsCAt.integral_unit
    (x := (e, x)) (n := m)
    (r := fun i z => deriv (G i z.1.1) (z.2 * z.1.2))
    (r₀ := fun z => deriv (g z.1.1) (z.2 * z.1.2))
    (fun t _ => ?_) (by simp)
  exact ((tendsCAt_fst (p := ((e, x), t))).fst.prodMk (tendsCAt_snd.mul tendsCAt_fst.snd)).andThen
    (((h _).fderiv2 (m := (m : ℕ∞ω)) (by simp)).clm_apply (tendsCAt_fixed (c := (1 : ℝ))))

private lemma cd_sec (h : ContDiff ℝ (m + 1) φ) : ContDiff ℝ m (sec φ) := by
  have hs : Series (m+1) (pure ()) (fun _ (_ : ℝ) => φ) (fun _ => φ) 0 := by
    intro x; rw [Nat.cast_add, Nat.cast_one]
    exact tendsCAt_snd.post h.contDiffAt
  exact contDiff_iff_contDiffAt.mpr fun x =>
    ((tendsCAt_fixed (c := 0)).prodMk tendsCAt_id |>.andThen (hs.sec x)).contDiffAt

private lemma deriv_sec (h : ContDiff ℝ 3 φ) :
    deriv φ = fun x => sec φ x + x * deriv (sec φ) x := by
  have hs := (cd_sec (m := 2) h).differentiable (by decide)
  ext x
  have := ((hasDerivAt_id' x).mul (hs x).hasDerivAt).const_add (φ 0)
  simp only [Pi.mul_apply] at this
  rw [← funext (sec_id (h.of_le (by decide)))] at this
  simpa using this.deriv

private lemma deriv2_sec (h : ContDiff ℝ 3 φ) :
    deriv (deriv φ) = fun x => 2 * deriv (sec φ) x + x * deriv (deriv (sec φ)) x := by
  have hs := cd_sec (m := 2) h
  rw [deriv_sec h]
  ext x
  have := ((hs.differentiable (by decide) x).hasDerivAt.add
    ((hasDerivAt_id' x).mul (hs.differentiable_deriv_two x).hasDerivAt)).deriv
  exact this.trans (by ring)

private lemma deriv3_sec (h : ContDiff ℝ 4 φ) :
    deriv (deriv (deriv φ)) 0 = 3 * deriv (deriv (sec φ)) 0 := by
  have hs : ContDiff ℝ 2 (deriv (sec φ)) := (cd_sec (m := 3) h).deriv'
  rw [deriv2_sec (h.of_le (by decide))]
  exact ((hs.differentiable (by decide) 0).hasDerivAt.const_mul 2 |>.add
    ((hasDerivAt_id' 0).mul (hs.differentiable_deriv_two 0).hasDerivAt)).deriv.trans (by ring)

/-! ## Global hypotheses -/

structure Shape (φ : ℝ → ℝ) : Prop where
  cd : ContDiff ℝ 20 φ
  zero : φ 0 = 0
  normal : Normal φ
  slope : ∀ x, deriv φ x ∈ Icc (1/2) 2
  left : ∀ x, φ x ≤ x
  onto : Function.Surjective φ

lemma Shape.diff (h : Shape φ) : Differentiable ℝ φ := h.cd.differentiable (by decide)

lemma Shape.pos (h : Shape φ) (x : ℝ) : 0 < deriv φ x :=
  lt_of_lt_of_le (by norm_num) (h.slope x).1

lemma Shape.mono (h : Shape φ) : StrictMono φ := strictMono_of_deriv_pos h.pos

lemma Shape.inv (h : Shape φ) (x : ℝ) : φ (Function.invFun φ x) = x :=
  Function.rightInverse_invFun h.onto x

lemma Shape.inv_zero (h : Shape φ) : Function.invFun φ 0 = 0 :=
  h.mono.injective ((h.inv _).trans h.zero.symm)

/-- A family with enough regularity for the final `m`-jet assertion. -/
structure Flow (m : ℕ) (l : Filter ι) (G : ι → E → ℝ → ℝ) (g : E → ℝ → ℝ)
    (e : E) : Prop where
  run : Series (m+6) l G g e
  shape : ∀ᶠ z in l ×ˢ 𝓝 e, Shape (G z.1 z.2)
  shape₀ : ∀ᶠ y in 𝓝 e, Shape (g y)

lemma Flow.base (h : Flow m l G g e) : Shape (g e) := h.shape₀.self_of_nhds

lemma Shape.flow (h : Shape φ) :
    Flow 5 (pure ()) (fun _ (_ : ℝ) => φ) (fun _ => φ) 0 where
  run _ := tendsCAt_snd.post (h.cd.contDiffAt.of_le (by decide))
  shape := .of_forall fun _ => h
  shape₀ := .of_forall fun _ => h

/-! ## Cubic expansion -/

def cubic (φ : ℝ → ℝ) := sec (sec (sec φ))
def coef (φ : ℝ → ℝ) := cubic φ 0
def remnant (φ : ℝ → ℝ) := sec (cubic φ)

lemma Shape.coef_eq (h : Shape φ) : coef φ = deriv (deriv (deriv φ)) 0 / 6 := by
  have h4 : ContDiff ℝ 4 φ := h.cd.of_le (by decide)
  rw [deriv3_sec h4, deriv2_sec (cd_sec (m := 3) h4), coef, cubic, sec_zero]
  ring

lemma Shape.cubic_id (h : Shape φ) (x : ℝ) :
    φ x = x - x ^ 2 + x ^ 3 * cubic φ x := by
  have h3 : ContDiff ℝ 3 φ := h.cd.of_le (by decide)
  have h2 := cd_sec (m := 2) h3
  have h1 := cd_sec (m := 1) h2
  have h0 : deriv (sec φ) 0 = -1 := by
    have := h.normal.2
    rw [deriv2_sec h3] at this
    linarith only [this]
  rw [sec_id (h3.of_le (by decide)), h.zero, sec_id (h2.of_le (by decide)) x,
    sec_zero, h.normal.1, sec_id h1 x, sec_zero, h0]
  unfold cubic; ring

lemma Shape.cubic_split (h : Shape φ) (x : ℝ) :
    cubic φ x = coef φ + x * remnant φ x := by
  have h3 := cd_sec (m := 3) (h.cd.of_le (by decide))
  exact sec_id (cd_sec (m := 1) (cd_sec (m := 2) h3)) x

private lemma Flow.cubic (h : Flow m l G g e) :
    Series (m+2) l (fun i y => Dial.cubic (G i y)) (fun y => Dial.cubic (g y)) e :=
  fun x => (h.run.sec.sec.sec x).of_le (Nat.cast_le.mpr (by omega))

lemma Flow.remnant (h : Flow m l G g e) :
    Series (m+2) l (fun i y => Dial.remnant (G i y)) (fun y => Dial.remnant (g y)) e :=
  h.run.sec.sec.sec.sec

lemma Flow.coef (h : Flow m l G g e) :
    TendsCAt ↑(m+2) l (fun i y => Dial.coef (G i y)) (fun y => Dial.coef (g y)) e :=
  (tendsCAt_id.prodMk (tendsCAt_fixed (c := 0))).andThen (h.cubic _)

/-! ## Inverse -/

private lemma Shape.invertible (h : Shape φ) (x : ℝ) : (fderiv ℝ φ x).IsInvertible := by
  refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ (h.pos x).ne'), ?_⟩
  ext
  exact one_mul _

private lemma Flow.inv [CompleteSpace E] (h : Flow m l G g e) :
    Series (m+6) l (fun i y => Function.invFun (G i y)) (fun y => Function.invFun (g y)) e := by
  intro x
  let a := Function.invFun (g e) x
  have eq : g e a = x := h.base.inv x
  obtain ⟨_, _, hg, -, e1, e2, -⟩ := (((tendsCAt_fst (p := ((e, x), a))).fst.prodMk tendsCAt_snd
    |>.andThen (h.run a)).sub tendsCAt_fst.snd).exists_implicit
      (by exact_mod_cast show 1 ≤ m+6 by omega)
      (sub_eq_zero.mpr eq)
      (by
        change (fderiv ℝ (fun v => g e v - x) a).IsInvertible
        rw [fderiv_sub_const]
        exact h.base.invertible a)
  refine hg.congr ?_ ?_
  · filter_upwards [e1, (tendsto_fst.prodMk (continuous_fst.continuousAt.tendsto.comp
      tendsto_snd)).eventually h.shape] with _ he hs
    exact hs.mono.injective ((sub_eq_zero.mp he).trans (hs.inv _).symm)
  · filter_upwards [e2, continuous_fst.continuousAt.tendsto.eventually h.shape₀] with _ he hs
    exact hs.mono.injective ((sub_eq_zero.mp he).trans (hs.inv _).symm)

private lemma Shape.cd_inv (h : Shape φ) : ContDiff ℝ 1 (Function.invFun φ) := by
  refine contDiff_iff_contDiffAt.mpr fun x =>
    ((tendsCAt_fixed (c := 0)).prodMk (tendsCAt_id (x := x)) |>.andThen
      (h.flow.inv x)).contDiffAt.of_le (by decide)

private lemma Shape.deriv_inv_zero (h : Shape φ) : deriv (Function.invFun φ) 0 = 1 := by
  have := (h.diff _).hasDerivAt.comp 0 (h.cd_inv.differentiable one_ne_zero 0).hasDerivAt
  rw [h.inv_zero, h.normal.1, one_mul,
    show φ ∘ Function.invFun φ = id from funext h.inv] at this
  exact this.unique (hasDerivAt_id _)

/-! ## Steps -/

/-- Step toward decreasing position (use signed position on the unstable side). -/
def step (φ : ℝ → ℝ) (s : End) (D a : ℝ) :=
  match s with
  | .stable => φ a - D ^ 2
  | .unstable => -Function.invFun φ (-a + D ^ 2)

lemma Shape.step_le (h : Shape φ) (s : End) (D a : ℝ) : step φ s D a ≤ a := by
  cases s with
  | stable => exact le_trans (sub_le_self _ (sq_nonneg D)) (h.left a)
  | unstable =>
    have := h.left (Function.invFun φ (-a + D^2))
    rw [h.inv] at this
    simp only [step]
    linarith only [this, sq_nonneg D]

private lemma Shape.step_zero (h : Shape φ) (s : End) : step φ s 0 0 = 0 := by
  cases s <;> simp [step, h.zero, h.inv_zero]

private lemma Shape.step_mono (h : Shape φ) (s : End) (D : ℝ) : StrictMono (step φ s D) := by
  intro a b hab
  cases s with
  | stable => exact sub_lt_sub_right (h.mono hab) _
  | unstable =>
    refine neg_lt_neg (h.mono.lt_iff_lt.mp ?_)
    rw [h.inv, h.inv]
    gcongr

private lemma Shape.step_cancel (h : Shape φ) (D a : ℝ) :
    step φ .unstable D (-step φ .stable D a) = -a := by
  simpa only [step, neg_neg, sub_add_cancel] using
    congrArg Neg.neg (Function.leftInverse_invFun h.mono.injective a)

def rad (d x : ℝ) := x ^ 2 + d ^ 2

def front (φ : ℝ → ℝ) (w d x : ℝ) :=
  -rad d x + w * (x ^ 3 * cubic φ (w*x))

def preimage (φ : ℝ → ℝ) (w d x : ℝ) :=
  let y := -x + w * d ^ 2
  y * sec (Function.invFun φ) (w*y)

/-- Step displacement in units of the squared scale. -/
def kick (φ : ℝ → ℝ) (s : End) (w d x : ℝ) :=
  match s with
  | .stable => front φ w d x
  | .unstable => front φ w d (preimage φ w d x)

lemma Shape.kick_zero (h : Shape φ) (s : End) (d x : ℝ) :
    kick φ s 0 d x = -rad d x := by
  have hp : preimage φ 0 d x = -x := by simp [preimage, sec_zero, h.deriv_inv_zero]
  cases s <;> simp [kick, front, hp, rad]

private lemma Shape.front (h : Shape φ) (w d x : ℝ) :
    φ (w*x) - (w*d)^2 = w*x + w^2 * Dial.front φ w d x := by
  rw [h.cubic_id]; unfold Dial.front rad; ring

lemma Shape.step_scale (h : Shape φ) (s : End) (w d x : ℝ) :
    step φ s (w*d) (w*x) = w*x + w^2 * kick φ s w d x := by
  cases s with
  | stable => exact h.front ..
  | unstable =>
    have hp : w * preimage φ w d x = Function.invFun φ (-(w*x)+(w*d)^2) := by
      rw [sec_id h.cd_inv, h.inv_zero, zero_add, show -(w*x)+(w*d)^2 = w*(-x+w*d^2) by ring]
      exact (mul_assoc ..).symm
    have := h.front w d (preimage φ w d x)
    rw [hp, h.inv, add_sub_cancel_right] at this
    simp only [step, kick]
    linarith only [this]

/-! ## Smoothness -/

abbrev State (E : Type) := (E × ℝ × ℝ) × ℝ

abbrev lift (g : E → ℝ → ℝ) (f : (ℝ → ℝ) → ℝ → ℝ → ℝ → ℝ) (p : State E) :=
  f (g p.1.1) p.1.2.1 p.1.2.2 p.2

abbrev lifted (n : ℕ) (l : Filter ι) (G : ι → E → ℝ → ℝ) (g : E → ℝ → ℝ)
    (f : (ℝ → ℝ) → ℝ → ℝ → ℝ → ℝ) (e : E) (w d x : ℝ) :=
  TendsCAt n l (fun i => lift (G i) f) (lift g f) ((e, w, d), x)

private lemma Flow.front (h : Flow m l G g e) (w d x : ℝ) :
    lifted (m+2) l G g Dial.front e w d x := by
  have hp := tendsCAt_fst (l := l) (n := ↑(m+2)) (p := ((e, w, d), x))
  have hw := hp.snd.fst
  exact (((tendsCAt_snd.pow 2).add (hp.snd.snd.pow 2)).neg).add
    (hw.mul ((tendsCAt_snd.pow 3).mul
      ((hp.fst.prodMk (hw.mul tendsCAt_snd)).andThen (h.cubic _))))

private lemma Flow.preimage [CompleteSpace E] (h : Flow m l G g e) (w d x : ℝ) :
    lifted (m+2) l G g Dial.preimage e w d x := by
  have hp := tendsCAt_fst (l := l) (n := ↑(m+2)) (p := ((e, w, d), x))
  have hy := tendsCAt_snd.neg.add (hp.snd.fst.mul (hp.snd.snd.pow 2))
  exact hy.mul ((hp.fst.prodMk (hp.snd.fst.mul hy)).andThen
    ((h.inv.sec _).of_le (Nat.cast_le.mpr (by omega))))

lemma Flow.kick [CompleteSpace E] (h : Flow m l G g e) (s : End) (w d x : ℝ) :
    lifted (m+2) l G g (fun φ => Dial.kick φ s) e w d x := by
  cases s with
  | stable => exact h.front ..
  | unstable =>
    exact (tendsCAt_fst.prodMk (h.preimage w d x)).andThen (h.front ..)

def response (φ : ℝ → ℝ) (s : End) (w d x : ℝ) :=
  deriv (kick φ s w d) x

lemma Flow.response [CompleteSpace E] (h : Flow m l G g e) (s : End) (w d x : ℝ) :
    lifted (m+1) l G g (fun φ => Dial.response φ s) e w d x :=
  ((h.kick s w d x).fderiv2 (m := ↑(m+1)) (by rw [← Nat.cast_succ])).clm_apply
    (tendsCAt_fixed (c := (1 : ℝ)))

lemma Shape.response_zero (h : Shape φ) (s : End) (d x : ℝ) :
    response φ s 0 d x = -(2*x) := by
  rw [response, funext (h.kick_zero s d)]
  simp [rad]

/-! ## The zeroth approximation to an Abel coordinate -/

variable {s : End} {q : ℝ}

abbrev Off (d x : ℝ) := d ≠ 0 ∨ x ≠ 0

lemma Off.rad (h : Off d x) : 0 < Dial.rad d x := by
  unfold Dial.rad
  rcases h with h|h <;> positivity

lemma Off.signed (s : End) (h : Off d x) : Off d (Hb.signed s x) :=
  h.imp_right fun hx => by cases s; exact hx; exact neg_ne_zero.mpr hx

lemma Off.scale (hw : w ≠ 0) (h : Off d x) : Off (w*d) (w*x) :=
  h.imp (mul_ne_zero hw) (mul_ne_zero hw)

lemma signed_cd (s : End) (n : ℕ∞ω) : ContDiff ℝ n (signed s) := by
  cases s; exact contDiff_id; exact contDiff_id.neg

lemma signed_ne (ha : 0 < signed s a) : a ≠ 0 := by
  rintro rfl; cases s <;> simp [signed] at ha

def angle (s : End) (D a : ℝ) :=
  if D = 0 then -1 / a else (Real.arctan (a / |D|) - signed s (Real.pi/2)) / |D|

def primitive (q : ℝ) (s : End) (D a : ℝ) :=
  angle s D a + (q-1)/2 * Real.log (rad D a) + q/2 * (D^2 / rad D a)

private lemma angle_eq (ha : 0 < signed s a) :
    angle s D a = -(sec Real.arctan (D/a)) / a := by
  by_cases h : D = 0
  · simp [angle, h, sec_zero, Real.deriv_arctan]
  have p := abs_pos.mpr h
  have hi : Real.arctan (a / |D|) = signed s (Real.pi/2) - Real.arctan (|D| / a) := by
    rw [← inv_div]
    cases s with
    | stable => exact Real.arctan_inv_of_pos (div_pos p ha)
    | unstable =>
      exact Real.arctan_inv_of_neg (div_neg_of_pos_of_neg p (neg_pos.mp ha))
  have ha0 := signed_ne ha
  rw [angle, ite_eq_right h, hi, sub_sub_cancel_left]
  rcases lt_or_gt_of_ne h with hn|hn
  · rw [abs_of_neg hn, neg_div a D, Real.arctan_neg, sec_id Real.contDiff_arctan,
      Real.arctan_zero, zero_add]
    field_simp
  · rw [abs_of_pos hn, sec_id Real.contDiff_arctan, Real.arctan_zero, zero_add]
    field_simp

private lemma angle_cd (h : 0 < D ∨ 0 < signed s a) :
    ContDiffAt ℝ m (fun z => angle s z.1 z.2) (D, a) := by
  rcases h with h|h
  · refine (((Real.contDiff_arctan.contDiffAt.comp (D, a)
      (contDiffAt_snd.div contDiffAt_fst h.ne')).sub
      (contDiffAt_const (c := signed s (Real.pi/2)))).div contDiffAt_fst h.ne').congr_of_eventuallyEq ?_
    filter_upwards [(continuous_fst.continuousAt.eventually (lt_mem_nhds h))] with z hz
    rw [angle, ite_eq_right hz.ne', abs_of_pos hz]; rfl
  · have p := signed_ne h
    refine (((cd_sec Real.contDiff_arctan).contDiffAt.comp (D, a)
      (contDiffAt_fst.div contDiffAt_snd p)).neg.div contDiffAt_snd p).congr_of_eventuallyEq ?_
    filter_upwards [((signed_cd s 0).continuous.comp
      continuous_snd).continuousAt.eventually (lt_mem_nhds h)] with _ ha
    exact angle_eq ha

lemma primitive_cd (m : ℕ) (h : 0 < D ∨ 0 < signed s a) :
    ContDiffAt ℝ m (fun z => primitive z.1 s z.2.1 z.2.2) (q, D, a) := by
  have hp := Off.rad (h.imp (fun h => h.ne') signed_ne)
  have hr : ContDiffAt ℝ m (fun z => rad z.2.1 z.2.2) (q, D, a) := by unfold rad; fun_prop
  exact (((angle_cd h).comp (q, D, a) (f := Prod.snd) contDiffAt_snd).add
    (((contDiffAt_fst.sub contDiffAt_const).div_const _).mul (hr.log hp.ne'))).add
    ((contDiffAt_fst.div_const _).mul ((contDiffAt_snd.fst.pow 2).div hr hp.ne'))

private lemma angle_deriv (h : Off D a) :
    HasDerivAt (angle s D) (1 / rad D a) a := by
  by_cases hn : D = 0
  · subst D
    unfold angle
    simp only [↓reduceIte]
    simpa [rad] using! ((hasDerivAt_const a (-1 : ℝ)).div
      (hasDerivAt_id' a) (h.resolve_left (by simp)))
  have p := abs_pos.mpr hn
  unfold angle
  simp only [ite_eq_right hn]
  have ht := (((hasDerivAt_id' a).div_const |D|).arctan.sub_const
    (signed s (Real.pi/2))).div_const |D|
  refine ht.congr_deriv ?_
  unfold rad
  field_simp
  rw [sq_abs]
  ring

def yaw (q d x : ℝ) := q * x ^ 3 / rad d x - x

lemma primitive_deriv (h : Off D a) :
    HasDerivAt (primitive q s D) ((1 + yaw q D a) / rad D a) a := by
  have hr : HasDerivAt (rad D) (2*a) a := by
    unfold rad
    simpa using ((hasDerivAt_id' a).pow 2).add_const (D^2)
  have hp := h.rad
  have ht := ((angle_deriv (s := s) h).add
    ((hr.log hp.ne').const_mul ((q-1)/2))).add
    (((hasDerivAt_const a (D^2)).div hr hp.ne').const_mul (q/2))
  refine ht.congr_deriv ?_
  unfold yaw; field_simp; unfold rad; ring

private lemma primitive_slip :
    primitive q .unstable D a - primitive q .stable D a = Real.pi / |D| := by
  unfold primitive angle
  simp only [signed]
  split
  · rename_i h; simp [h]
  · ring

lemma primitive_zero :
    primitive q s 0 a = - (1 / a) + (q-1) * Real.log |a| := by
  simp [primitive, angle, rad, Real.log_pow, Real.log_abs]
  ring

lemma rad_scale : rad (w*d) (w*x) = w^2 * rad d x := by unfold rad; ring

lemma yaw_scale (hw : w ≠ 0) : yaw q (w*d) (w*x) = w * yaw q d x := by
  unfold yaw; rw [rad_scale]; field_simp

/-! ## Abel defect

Taylor-cancel through first order in the scale `w`. To handle the angular
endpoint of the primitive (and the logarithm), we difference by a line
integral of the derivative. The zeroth-order integrand is `1`, the
first-order integrand is `(2*t-1)*x`, and we write out explicitly the
smooth second-order factor in the remainder.
-/

def defect (φ : ℝ → ℝ) (D a : ℝ) :=
  primitive (coef φ) .stable D a -
  primitive (coef φ) .stable D (step φ .stable D a) - 1

lemma defect_eq (s : End) :
    defect φ D a = primitive (coef φ) s D a -
      primitive (coef φ) s D (step φ .stable D a) - 1 := by
  cases s with
  | stable => rfl
  | unstable =>
    rw [sub_eq_iff_eq_add.mp primitive_slip, sub_eq_iff_eq_add.mp
      (primitive_slip (a := step φ .stable D a)), add_sub_add_left_eq_sub]
    rfl

def kernel (d x q M c U X t : ℝ) :=
  let S := rad d X
  let B := t * (X + x)
  let Δ := -c + B * U
  (-x^4*M - t*U*q*(X^2+x*X+x^2) + (B + yaw q d X) * Δ + (1-t)*t*U*S) / S

private lemma kernel_id {M c U X t : ℝ}
    (hc : c = x^3 * (q + (w*x)*M))
    (hu : U = rad d x - w*c) (hx : X = x - w*t*U)
    (ho : Off d X) :
    U * (1 + w * yaw q d X) / rad d X - 1 - w*x*(2*t-1)
      = w^2 * kernel d x q M c U X t := by
  have hs := ho.rad
  have hd : U - rad d X = w * (-c + t*(X+x)*U) := by
    unfold rad at *
    linear_combination hu - (X+x)*hx
  have hy : (yaw q d X + X) * rad d X = q * X^3 := by
    rw [yaw, sub_add_cancel, div_mul_cancel₀ _ hs.ne']
  dsimp only [kernel]
  field_simp
  linear_combination
    (1 + w * (t * (X + x) + yaw q d X)) * hd +
    w * (-hc + hy + (q * (X^2+x*X+x^2) - (1-t)*rad d X)*hx)

def chord (φ : ℝ → ℝ) (w d x t : ℝ) :=
  x - w*t*(-front φ w d x)

def packet (φ : ℝ → ℝ) (w d x t : ℝ) :=
  kernel d x (coef φ) (remnant φ (w*x)) (x^3 * cubic φ (w*x)) (-front φ w d x)
    (chord φ w d x t) t

def profile (φ : ℝ → ℝ) (w d x : ℝ) :=
  ∫ t in (0 : ℝ)..1, packet φ w d x t

private lemma Shape.chord (h : Shape φ) (w : ℝ) (ho : Off d x) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : Off d (Dial.chord φ w d x t) := by
  rcases eq_or_ne w 0 with rfl|hw
  · simpa [Dial.chord] using ho
  rcases ne_or_eq d 0 with hd|rfl
  · exact .inl hd
  refine .inr fun hz => ?_
  have hz' : (1-t) * (w*x) + t * φ (w*x) = 0 := by
    unfold Dial.chord at hz
    linear_combination w*hz + t*h.front w 0 x
  have hs := sub_nonneg.mpr ht.2
  have hx := ho.resolve_left (by simp)
  rcases lt_or_gt_of_ne (mul_ne_zero hw hx) with hn|hn
  · have ha := (h.mono hn).trans_eq h.zero
    exact (convex_Iio (0 : ℝ) hn ha hs ht.1 (sub_add_cancel 1 t)).ne hz'
  · have ha := h.zero.symm.trans_lt (h.mono hn)
    exact (convex_Ioi (0 : ℝ) hn ha hs ht.1 (sub_add_cancel 1 t)).ne' hz'

private lemma Flow.packet (h : Flow m l G g e) (w : ℝ) (ho : Off d x) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : TendsCAt ↑(m+2) l
      (fun i z => Dial.packet (G i z.1.1.1) z.1.1.2.1 z.1.1.2.2 z.1.2 z.2)
      (fun z => Dial.packet (g z.1.1.1) z.1.1.2.1 z.1.1.2.2 z.1.2 z.2)
      (((e, w, d), x), t) := by
  have hX := h.base.chord w ho ht
  have a := tendsCAt_fst (n := ↑(m+2)) (l := l) (p := (((e, w, d), x), t))
  have ht := tendsCAt_snd (n := ↑(m+2)) (l := l) (p := (((e, w, d), x), t))
  have hw := a.fst.snd.fst
  have hx := a.snd
  have hq := a.fst.fst.andThen h.coef
  have hu := (a.andThen (h.front ..)).neg
  have hz := a.fst.fst.prodMk (hw.mul hx)
  have hc := (hx.pow 3).mul (hz.andThen (h.cubic _))
  have hm := hz.andThen (h.remnant _)
  have hv := hx.sub ((hw.mul ht).mul hu)
  have hs := (hv.pow 2).add (a.fst.snd.snd.pow 2)
  have hy := ((hq.mul (hv.pow 3)).div hs hX.rad.ne').sub hv
  have hb := ht.mul (hv.add hx)
  have hp := ((hv.pow 2).add (hx.mul hv)).add (hx.pow 2)
  have hn := ((hx.pow 4).neg.mul hm).sub (((ht.mul hu).mul hq).mul hp)
  have hn := hn.add ((hb.add hy).mul (hc.neg.add (hb.mul hu)))
  exact (hn.add (((((tendsCAt_fixed (c := (1 : ℝ))).sub ht).mul ht).mul hu).mul hs)).div
    hs hX.rad.ne'

private lemma Flow.profile (h : Flow m l G g e) (w : ℝ) (ho : Off d x) :
    lifted (m+2) l G g Dial.profile e w d x :=
  TendsCAt.integral_unit (fun _ ht => h.packet w ho ht) (by simp)

private lemma Shape.packet (h : Shape φ) (hw : w ≠ 0) (ho : Off d x) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun t => -primitive (coef φ) .stable (w*d) (w*Dial.chord φ w d x t)
       - t - w*x*(t^2-t)) (w^2 * Dial.packet φ w d x t) t := by
  have hX := h.chord w ho ht
  have hK : _ = w^2 * Dial.packet φ w d x t :=
    kernel_id (congrArg _ (h.cubic_split (w*x))) (by unfold Dial.front; ring) rfl hX
  have hn : HasDerivAt (fun t => w*Dial.chord φ w d x t)
      (-(w^2 * (-Dial.front φ w d x))) t := by
    refine ((((hasDerivAt_id' t).const_mul w).mul_const (-Dial.front φ w d x)).const_sub x
      |>.const_mul w).congr_deriv ?_
    ring
  refine ((((primitive_deriv (q := coef φ) (s := .stable) (Off.scale hw hX)).comp t hn).neg.sub
    (hasDerivAt_id' t)).sub ((((hasDerivAt_id' t).pow 2).sub (hasDerivAt_id' t)).const_mul
      (w*x))).congr_deriv ?_
  rw [← hK, yaw_scale hw, rad_scale]
  field_simp
  ring

private lemma Shape.defect_scale (h : Shape φ) (hw : w ≠ 0) (ho : Off d x) :
    defect φ (w*d) (w*x) = w^2 * profile φ w d x := by
  have hc : ContinuousOn (Dial.packet φ w d x) (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    intro t ht
    exact (((h.flow.packet w ho ht).contDiffAt.comp t
      (f := fun t => ((((0 : ℝ), w, d), x), t))
      (contDiffAt_const.prodMk contDiffAt_id)).continuousAt).continuousWithinAt
  have h1 : w * Dial.chord φ w d x 1 = step φ .stable (w*d) (w*x) := by
    rw [h.step_scale]; unfold Dial.chord
    simp only [kick]; ring
  have h0 : Dial.chord φ w d x 0 = x := by simp [Dial.chord]
  rw [profile, ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun _ ht => h.packet hw ho
      (by rwa [uIcc_of_le zero_le_one] at ht)) ((continuousOn_const.mul hc).intervalIntegrable),
    h1, h0, defect]
  ring

/-! ## Split the defect into two cones -/

/-- Slight enlargement of the active cone. -/
def Live (D a : ℝ) := -D ≤ 100*a

def shade (s : End) (d x : ℝ) :=
  let t := 1000*x / Real.sqrt (rad d x)
  match s with
  | .stable => Real.smoothTransition t
  | .unstable => 1 - Real.smoothTransition (-t)

/-- Split Abel defect (input position already signed). -/
def toll (φ : ℝ → ℝ) (s : End) (D a : ℝ) :=
  if D = 0 ∧ a = 0 then 0 else shade s D a * defect φ D (signed s a)

/-- Scale-factored toll. -/
def charge (φ : ℝ → ℝ) (s : End) (w d x : ℝ) :=
  shade s d x * profile φ w d (signed s x)

lemma toll_eq (h : Off D a) :
    toll φ s D a = shade s D a * defect φ D (signed s a) :=
  ite_eq_right (fun h' => h.elim (· h'.1) (· h'.2))

lemma toll_zero : toll φ s 0 0 = 0 := ite_eq_left ⟨rfl, rfl⟩

private lemma toll_split (h : Off D a) :
    toll φ .stable D a + toll φ .unstable D (-a) = defect φ D a := by
  rw [toll_eq h, toll_eq (a := -a) (h.signed .unstable)]
  simp only [shade, rad, signed, neg_neg, neg_sq, mul_neg, neg_div]; ring

lemma toll_inactive (hd : 0 ≤ D) (ha : ¬ Live D a) : toll φ s D a = 0 := by
  have hh := lt_of_not_ge ha
  have hn : a < 0 := by linarith only [hh, hd]
  have ho : Off D a := .inr hn.ne
  have hlt : 1000*a / Real.sqrt (rad D a) ≤ -1 := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr ho.rad)]
    have ht : Real.sqrt (rad D a) ≤ D - a := by
      rw [Real.sqrt_le_iff, rad]
      constructor
      · exact sub_nonneg.mpr (hn.le.trans hd)
      · nlinarith only [mul_nonpos_of_nonneg_of_nonpos hd hn.le]
    linarith only [hh, ht, hn]
  rw [toll_eq ho]
  suffices shade s D a = 0 by rw [this, zero_mul]
  cases s with
  | stable => exact Real.smoothTransition.zero_of_nonpos (hlt.trans (by norm_num))
  | unstable =>
    exact sub_eq_zero.mpr
      (Real.smoothTransition.one_of_one_le (le_neg.mpr hlt)).symm

private lemma shade_scale (hw : 0 < w) : shade s (w*d) (w*x) = shade s d x := by
  have h : 1000*(w*x) / Real.sqrt (rad (w*d) (w*x)) = 1000*x / Real.sqrt (rad d x) := by
    rw [rad_scale, Real.sqrt_mul (sq_nonneg w), Real.sqrt_sq hw.le]
    field_simp
  unfold shade; rw [h]

private lemma signed_scale (s : End) (w x : ℝ) : signed s (w*x) = w * signed s x := by
  cases s <;> simp [signed]

lemma Shape.toll_scale (h : Shape φ) (hw : 0 ≤ w) (ho : Off d x) :
    toll φ s (w*d) (w*x) = w^2 * charge φ s w d x := by
  rcases hw.eq_or_lt with he|hw
  · simp [← he, toll_zero]
  rw [toll_eq (ho.scale hw.ne'), signed_scale, shade_scale hw,
    h.defect_scale hw.ne' (ho.signed s), charge]
  ring

private lemma shade_cd (m : ℕ) (ho : Off d x) :
    ContDiffAt ℝ m (fun z => shade s z.1 z.2) (d, x) := by
  have hr : ContDiffAt ℝ m (fun z => rad z.1 z.2) (d, x) := by unfold rad; fun_prop
  have ht := ((contDiffAt_const (c := (1000 : ℝ))).mul contDiffAt_snd).div
    (hr.sqrt ho.rad.ne') (Real.sqrt_pos.mpr ho.rad).ne'
  cases s with
  | stable => exact Real.smoothTransition.contDiffAt.comp _ ht
  | unstable => exact contDiffAt_const.sub (Real.smoothTransition.contDiffAt.comp _ ht.neg)

lemma Flow.charge (h : Flow m l G g e) (s : End) (w : ℝ) (ho : Off d x) :
    lifted (m+2) l G g (fun φ => Dial.charge φ s) e w d x := by
  have hp := tendsCAt_fst (l := l) (n := ↑(m+2)) (p := ((e, w, d), x))
  exact ((hp.snd.snd.prodMk tendsCAt_snd).post (shade_cd (s := s) _ ho)).mul
    ((hp.prodMk (tendsCAt_snd.post (signed_cd s _).contDiffAt)).andThen
      (h.profile w (ho.signed s)))

/-! ## Geometry

In the active cone, position plus detuning decreases fast enough for
summability. For differentiated orbits we allow displacements proportional
to the following weight. Its corner lets it work from the outer region
through the central layer. It gives *strict* room, proportional in relative
terms to the scale, beyond the linearized transport.
-/

def weight (D a : ℝ) := max a (4*D-a)

lemma weight_cont : Continuous (fun z : ℝ × ℝ => weight z.1 z.2) := by
  unfold weight; fun_prop

lemma weight_scale (hw : 0 ≤ w) : weight (w*d) (w*x) = w * weight d x := by
  rw [weight, weight, mul_max_of_nonneg _ _ hw]
  congr 1; ring

lemma le_weight : a ≤ weight D a := le_max_left ..

lemma le_weight' : 4*D-a ≤ weight D a := le_max_right ..

lemma abs_le_weight (hd : 0 ≤ D) : |a| ≤ weight D a :=
  abs_le.mpr ⟨by linarith only [hd, le_weight' (D := D) (a := a)], le_weight⟩

lemma two_le_weight : 2*D ≤ weight D a := by
  linarith only [le_weight (D := D) (a := a), le_weight' (D := D) (a := a)]

lemma detune_le_weight (hd : 0 ≤ D) : D ≤ weight D a :=
  le_trans (by linarith only [hd]) two_le_weight

lemma Off.weight (hd : 0 ≤ D) (ho : Off D a) : 0 < Dial.weight D a := by
  rcases ho with h|h
  · exact (hd.lt_of_ne h.symm).trans_le (detune_le_weight hd)
  · exact (abs_pos.mpr h).trans_le (abs_le_weight hd)

private lemma Live.weight (hd : 0 ≤ D) (ha : Live D a) : Dial.weight D a ≤ 5 * (D+a) := by
  unfold Live at ha
  exact max_le (by linarith) (by linarith)

def shell : Set (ℝ × ℝ) := {z | 0 ≤ z.1 ∧ weight z.1 z.2 = 1}

lemma shell_bounds (hs : (d, x) ∈ shell) : d ≤ 1 ∧ |x| ≤ 1 :=
  ⟨(detune_le_weight hs.1).trans_eq hs.2, (abs_le_weight hs.1).trans_eq hs.2⟩

lemma shell_off (hs : (d, x) ∈ shell) : Off d x := by
  rcases ne_or_eq d 0 with h|rfl
  · exact .inl h
  refine .inr ?_
  rintro rfl
  simpa [weight] using hs.2

lemma compact_shell : IsCompact shell := by
  refine (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
    (s := Icc 0 1 ×ˢ Icc (-1) 1)
    ((isClosed_le continuous_const continuous_fst).inter
      (isClosed_eq weight_cont continuous_const)) ?_
  rintro ⟨d, x⟩ hs
  exact ⟨⟨hs.1, (shell_bounds hs).1⟩, abs_le.mp (shell_bounds hs).2⟩

lemma shell_scale (hw : 0 < w) (h : weight D a = w) (hd : 0 ≤ D) :
    (D/w, a/w) ∈ shell := by
  refine ⟨div_nonneg hd hw.le, mul_left_cancel₀ hw.ne' ?_⟩
  change w * weight (D/w) (a/w) = w * 1
  rw [← weight_scale hw.le, mul_div_cancel₀ _ hw.ne', mul_div_cancel₀ _ hw.ne', h, mul_one]

def testErr (φ : ℝ → ℝ) (s : End) (w d x : ℝ) :=
  max |kick φ s w d x + rad d x| |response φ s w d x + 2*x|

structure Tune (R : ℝ) (φ : ℝ → ℝ) : Prop extends Shape φ where
  small : R ≤ 1/10
  err : ∀ s w, w ∈ Icc 0 R → ∀ d x, (d, x) ∈ shell → testErr φ s w d x < 1/1000

variable {R : ℝ}

private lemma live_x (hs : (d, x) ∈ shell) (hl : Live d x) : -1/100 ≤ x := by
  unfold Live at hl
  linarith only [hl, (shell_bounds hs).1]

private lemma live_r (hs : (d, x) ∈ shell) (hl : Live d x) : 1/20 ≤ rad d x := by
  unfold rad
  have h : max x (4*d-x) = 1 := hs.2
  rcases max_choice x (4*d-x) with hu | hu
  · rw [← hu, h]; nlinarith only [sq_nonneg d]
  · have hd : 24/100 ≤ d := by linarith only [live_x hs hl, hu.symm.trans h]
    nlinarith only [hd, sq_nonneg x]

private lemma Tune.drop_terminal (h : Tune R φ) (hw : w ∈ Icc 0 R)
    (hs : (d, x) ∈ shell) (hl : Live d x) :
    kick φ s w d x ≤ -(d+x)^2 / 4 := by
  have he := (abs_lt.mp (max_lt_iff.mp (h.err s w hw d x hs)).1).2
  have hh := live_r hs hl
  unfold rad at he hh
  linarith only [he, hh, sq_nonneg (d-x)]

lemma Tune.room (h : Tune R φ) (s : End) (hw : w ∈ Icc 0 R)
    (hs : (d, x) ∈ shell) (hl : Live d x) :
    w * |1 + w * response φ s w d x| + w ^ 2 * (1/1000)
      ≤ weight (w*d) (step φ s (w*d) (w*x)) := by
  obtain ⟨hk, hr⟩ := max_lt_iff.mp (h.err s w hw d x hs)
  obtain ⟨hr₁, hr₂⟩ := abs_lt.mp hr
  have hr₃ : -3 ≤ response φ s w d x := by
    linarith only [hr₁, (abs_le.mp (shell_bounds hs).2).2]
  rw [abs_of_nonneg (by
    linarith only [mul_le_mul_of_nonneg_left hr₃ hw.1, hw.2.trans h.small]), h.step_scale]
  rcases max_choice x (4*d-x) with hx | hx
  · have : x = 1 := hx.symm.trans hs.2
    subst x
    have hd := two_le_weight.trans_eq hs.2
    have hr : rad d 1 ≤ 5/4 := by unfold rad; nlinarith only [hs.1, hd]
    have he : response φ s w d 1 + 1/1000 ≤ kick φ s w d 1 := by
      linarith only [hr, hr₂, (abs_lt.mp hk).1]
    exact le_trans (by linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg w)]) le_weight
  · have he : response φ s w d x + 1/1000 ≤ -kick φ s w d x := by
      linarith only [hr₂, (abs_lt.mp hk).2, live_x hs hl, live_r hs hl]
    have hd := congrArg (w * ·) (hx.symm.trans hs.2)
    exact le_trans (by linarith only [hd, mul_le_mul_of_nonneg_left he (sq_nonneg w)]) le_weight'

lemma Live.div (hl : Live D a) (hw : 0 < w) : Live (D/w) (a/w) := by
  unfold Live; rw [← neg_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hl hw.le

private lemma Tune.drop (h : Tune R φ) (hd : 0 ≤ D) (hl : Live D a)
    (hw : 0 < weight D a) (hr : weight D a ≤ R) :
    step φ s D a ≤ a - (D+a)^2/4 := by
  let w := weight D a
  have hd' := mul_div_cancel₀ D hw.ne'
  have ha' := mul_div_cancel₀ a hw.ne'
  have hk := h.drop_terminal (s := s) ⟨hw.le, hr⟩ (shell_scale hw rfl hd) (hl.div hw)
  calc
    _ = a + w^2 * kick φ s w (D/w) (a/w) := by
      simpa only [w, hd', ha'] using h.step_scale s w (D/w) (a/w)
    _ ≤ a + w^2 * (-(D/w+a/w)^2/4) :=
      by gcongr
    _ = _ := by
      have : 0 < w := hw
      field_simp; ring

def position (φ : ℝ → ℝ) (s : End) (D a : ℝ) (j : ℕ) :=
  (step φ s D)^[j] a

lemma position_zero : position φ s D a 0 = a := rfl

lemma position_succ {j : ℕ} :
    position φ s D a (j+1) = step φ s D (position φ s D a j) :=
  Function.iterate_succ_apply' ..

def tick (φ : ℝ → ℝ) (s : End) (D a : ℝ) (j : ℕ) :=
  toll φ s D (position φ s D a j)

private lemma Shape.position_origin (h : Shape φ) (s : End) (j : ℕ) :
    position φ s 0 0 j = 0 :=
  Function.iterate_fixed (h.step_zero s) j

lemma Shape.tick_origin (h : Shape φ) (s : End) (j : ℕ) : tick φ s 0 0 j = 0 := by
  rw [tick, h.position_origin, toll_zero]

lemma Shape.position_off (h : Shape φ) (ho : Off D a) (s : End) (j : ℕ) :
    Off D (position φ s D a j) := by
  rcases ne_or_eq D 0 with hn|rfl
  · exact .inl hn
  exact .inr fun he => (ho.resolve_left (by simp)) (((h.step_mono s 0).injective.iterate j)
    (he.trans (h.position_origin s j).symm))

private lemma Shape.position_le (h : Shape φ) (s : End) (D a : ℝ) (j : ℕ) :
    position φ s D a j ≤ a := by
  induction j with
  | zero => exact le_refl a
  | succ _ ih => rw [position_succ]; exact (h.step_le ..).trans ih

lemma Live.mono {b : ℝ} (ha : Live D a) (h : a ≤ b) : Live D b :=
  ha.trans (by gcongr)

lemma Shape.live_prev (h : Shape φ) {j : ℕ} (hl : Live D (position φ s D a (j+1))) :
    Live D (position φ s D a j) :=
  hl.mono (by rw [position_succ]; exact h.step_le ..)

structure Start (R D a : ℝ) : Prop where
  nonneg : 0 ≤ D
  small : D + |a| < R/10
  off : Off D a

lemma Start.neg (h : Start R D a) : Start R D (-a) :=
  ⟨h.nonneg, by simpa only [abs_neg] using h.small, h.off.signed .unstable⟩

lemma Shape.weight_pos (h : Shape φ) (ha : Start R D a) (s : End) (j : ℕ) :
    0 < weight D (position φ s D a j) :=
  (h.position_off ha.off s j).weight ha.nonneg

lemma Shape.weight_le (h : Shape φ) (ha : Start R D a) {j : ℕ}
    (hl : Live D (position φ s D a j)) :
    weight D (position φ s D a j) ≤ R := by
  linarith only [hl.weight ha.nonneg, h.position_le s D a j, ha.nonneg, ha.small,
    abs_nonneg a, le_abs_self a]

private lemma decay_aux {b c n : ℝ} (hn : 0 ≤ n) (hb : 0 ≤ b)
    (hc : c ≤ b - b^2/4) (h : n*b ≤ 4) :
    (n+1)*c ≤ 4 := by
  have h₁ : c ≤ b := hc.trans (sub_le_self _ (by positivity))
  have h₂ : c ≤ b*(1-c/4) := by linarith only [hc, mul_le_mul_of_nonneg_left h₁ hb]
  have h₃ : 0 ≤ 1-c/4 := by linarith only [hc, sq_nonneg (b-2)]
  linarith only [mul_le_mul_of_nonneg_left h₂ hn, mul_le_mul_of_nonneg_right h h₃]

private lemma Tune.decay (h : Tune R φ) (ha : Start R D a) {j : ℕ}
    (hl : Live D (position φ s D a j)) :
    (j+1 : ℝ) * (D + position φ s D a j) ≤ 4 := by
  induction j with
  | zero =>
    rw [Nat.cast_zero, zero_add, one_mul, position_zero]
    linarith only [ha.small, le_abs_self a, h.small]
  | succ j ih =>
    have hL := h.live_prev hl
    rw [Nat.cast_succ, position_succ]
    have hw := h.weight_pos ha s j
    apply decay_aux (by positivity) _ _ (ih hL)
    · linarith only [hw, hL.weight ha.nonneg]
    · rw [add_sub_assoc]
      gcongr
      exact h.drop ha.nonneg hL hw (h.weight_le ha hL)

lemma Tune.weight_bound (h : Tune R φ) (ha : Start R D a) {j : ℕ}
    (hl : Live D (position φ s D a j)) :
    weight D (position φ s D a j) ≤ 20 / (j+1 : ℝ) := by
  apply (hl.weight ha.nonneg).trans
  rw [le_div_iff₀ (by positivity)]
  linarith only [h.decay ha hl]

/-- For strictly positive detuning we actually require only finitely many ticks. -/
lemma Tune.tick_zero (h : Tune R φ) (ha : Start R D a) {j : ℕ}
    (hj : 20 ≤ j * D) : tick φ s D a j = 0 := by
  refine toll_inactive ha.nonneg fun hl => ?_
  have := (le_div_iff₀ (by positivity)).mp (two_le_weight.trans (h.weight_bound ha hl))
  linarith only [this, hj, ha.nonneg]

/-! ## Smooth convergence at the finite stages

Use the lifted dynamics, even through zero scale.
-/

private def dialed (φ : ℝ → ℝ) (s : End) (w d x : ℝ) : ℕ → ℝ
  | 0 => x
  | j+1 => let y := dialed φ s w d x j; y + w * kick φ s w d y

private lemma Shape.dialed_eq (h : Shape φ) (s : End) (w d x : ℝ) (j : ℕ) :
    position φ s (w*d) (w*x) j = w * dialed φ s w d x j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [position_succ, ih, h.step_scale, dialed]; ring

private lemma Shape.dialed_off (h : Shape φ) (s : End) (w : ℝ) (ho : Off d x) (j : ℕ) :
    Off d (dialed φ s w d x j) := by
  rcases eq_or_ne w 0 with rfl|hw
  · induction j with
    | zero => exact ho
    | succ j ih => simpa only [dialed, zero_mul, add_zero] using ih
  · have := h.position_off (ho.scale hw) s j
    rw [h.dialed_eq] at this
    exact this.imp (right_ne_zero_of_mul) (right_ne_zero_of_mul)

private lemma Shape.tick_scale (h : Shape φ) (s : End) (hw : 0 ≤ w)
    (ho : Off d x) (j : ℕ) :
    tick φ s (w*d) (w*x) j = w^2 * charge φ s w d (dialed φ s w d x j) := by
  rw [tick, h.dialed_eq, h.toll_scale hw (h.dialed_off _ _ ho j)]

private lemma Flow.dialed [CompleteSpace E] (h : Flow m l G g e) (s : End) (w d x : ℝ) (j : ℕ) :
    lifted (m+2) l G g (fun φ w d x => Dial.dialed φ s w d x j) e w d x := by
  induction j with
  | zero => simpa only [lifted, lift, Dial.dialed] using
      (tendsCAt_snd (l := l) (n := ↑(m+2)) (p := ((e, w, d), x)))
  | succ j ih =>
      simp only [lifted, Dial.dialed]
      exact ih.add (tendsCAt_fst.snd.fst.mul
        ((tendsCAt_fst.prodMk ih).andThen (h.kick s w d _)))

abbrev Joint (E : Type) := E × ℝ × ℝ

def scaled (g : E → ℝ → ℝ) (s : End) (w b : ℝ) (j : ℕ) (p : Joint E) :=
  tick (g p.1) s (w*(b*p.2.1)) (w*p.2.2) j

lemma Off.eventually {f g : ι → ℝ} (ho : Off d x)
    (hf : Tendsto f l (𝓝 d)) (hg : Tendsto g l (𝓝 x)) :
    ∀ᶠ i in l, Off (f i) (g i) := by
  rcases ho with hn|hn
  · exact (hf.eventually_ne hn).mono fun _ h => .inl h
  · exact (hg.eventually_ne hn).mono fun _ h => .inr h

lemma Flow.scaled [CompleteSpace E] (h : Flow m l G g e) (s : End)
    {W B : ι → ℝ} {b t : ℝ}
    (hW : Tendsto W l (𝓝 w)) (hB : Tendsto B l (𝓝 b))
    (hn : ∀ᶠ i in l, 0 ≤ W i) (hw : 0 ≤ w)
    (ho : Off (b*t) x) (j : ℕ) :
    TendsCAt m l (fun i => Dial.scaled (G i) s (W i) (B i) j)
      (Dial.scaled g s w b j) (e, t, x) := by
  have he := tendsCAt_fst (l := l) (p := (e, t, x)) (n := ↑(m+2))
  have hX := (tendsCAt_snd (l := l) (p := (e, t, x)) (n := ↑(m+2))).snd
  have hL := tendsCAt_const (x := (e, t, x)) (n := ↑(m+2)) hW
  have hD := (tendsCAt_const (x := (e, t, x)) (n := ↑(m+2)) hB).mul tendsCAt_snd.fst
  have hp := he.prodMk (hL.prodMk hD)
  have hy := (hp.prodMk hX).andThen (h.dialed s _ _ _ j)
  have hc := (hp.prodMk hy).andThen (h.charge s _ (h.base.dialed_off _ _ ho j))
  refine (((hL.pow 2).mul hc).of_le (Nat.cast_le.mpr (by omega))).congr ?_ ?_
  · filter_upwards [tendsto_fst.eventually hn, (tendsto_fst.prodMk he.tendsto).eventually h.shape,
      ho.eventually hD.tendsto hX.tendsto] with _ hn hs ho
    exact (hs.tick_scale _ hn ho j).symm
  · filter_upwards [he.contDiffAt.continuousAt.tendsto.eventually h.shape₀,
      ho.eventually hD.contDiffAt.continuousAt hX.contDiffAt.continuousAt] with _ hs ho
    exact (hs.tick_scale _ hw ho j).symm

/-! ## Definition and algebra of the clocks -/

def total (φ : ℝ → ℝ) (s : End) (D a : ℝ) := ∑' j, tick φ s D a j

def correction (φ : ℝ → ℝ) (D a : ℝ) :=
  total φ .unstable D (-a) - toll φ .unstable D (-a) - total φ .stable D a

def reading (φ : ℝ → ℝ) (s : End) (D a : ℝ) :=
  primitive (coef φ) s D a + correction φ D a

lemma reading_slip (hd : 0 < D) :
    reading φ .unstable D a - reading φ .stable D a = Real.pi / D := by
  rw [reading, reading, add_sub_add_right_eq_sub, primitive_slip, abs_of_pos hd]

private lemma total_step (h : Summable (tick φ s D a)) :
    total φ s D a = toll φ s D a + total φ s D (step φ s D a) :=
  h.tsum_eq_zero_add

lemma Shape.reading_abel (h : Shape φ) (s : End) (ho : Off D a)
    (hs : Summable (tick φ .stable D a))
    (hu : Summable (tick φ .unstable D (-step φ .stable D a))) :
    reading φ s D (step φ .stable D a) = reading φ s D a - 1 := by
  unfold reading correction
  rw [total_step hs, total_step hu, h.step_cancel]
  have := toll_split (φ := φ) ho
  rw [defect_eq s] at this
  linarith only [this]

lemma Shape.correction_origin (h : Shape φ) : correction φ 0 0 = 0 := by
  simp [correction, toll_zero, total, h.tick_origin]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Dial
