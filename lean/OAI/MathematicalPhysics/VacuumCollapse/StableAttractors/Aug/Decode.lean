module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Stage
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.PolyAt
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRCKSpace
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.ConeCover.SobRRecover
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.Fld.SobPeriodicFld
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Defs
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierRoll -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierSupport -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobPeriodicPhys -- internal
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcAxes -- internal
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobFourierSobolev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierTest -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRCK -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRCKCompact -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.StateAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.HCones -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomainAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugParameter -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySlice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierSmoothMul -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobCBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev -- internal
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas -- internal
import Mathlib.Analysis.Real.Pi.Bounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcElementaryODE

-- internal

/-!
# The encoding space

Used in our implicit-function argument for the local problem.

* `TimeAt`: keeping track of dependence with separate budgets for parameters
  and time; basic calculus.
* `Slate`: encoding fields on a slab by global arrays. Decoding via recovery:
  an arbitrary array produces a time path in a high spatial norm,
  with precise control of time derivatives.
* `Slate.Script`: printing criterion, including detection of
  approximate kernel by rendered values.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug

set_option autoImplicit false
set_option synthInstance.maxSize 512
open scoped Accelerate FastAdditive

public section
noncomputable section

open Filter Topology Set Torus Scale

/-! ## Time derivatives depending smoothly on the parameters -/

/-- Time derivatives exist locally, and at the named time they are
polynomially smooth functions of the extra parameters. The budget
for time derivatives is `j`, the budget for parameters is `d`.

(For convenience the local regularity field states a neighborhood
of `CAt` as well as `CAt` itself.) -/
structure TimeAt (K : Scale) (d j : ℕ)
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : ℋ (E → ℝ → F)) (x : ℋ E) (t : ℋ ℝ) : Prop where
  reg (y : ℋ E) : K.Negl (y-x) → Ev (∀ᶠ s in 𝓝 t, CAt j (u y) s)
  poly (i : ℕ) : i ≤ j → K.PolyAt d (fun y => deriv^[i] (u y) t) x

variable {K : Scale} {d l j k : ℕ}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : ℋ E} {a t : ℋ ℝ}

namespace TimeAt

variable {F G : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {u : ℋ (E → ℝ → F)} {v : ℋ (E → ℝ → G)}

theorem lower {d' j' : ℕ} (h : TimeAt K d j u x t)
    (hd : d' ≤ d) (hj : j' ≤ j) :
    TimeAt K d' j' u x t := /-impl-/
  ⟨fun y hy => (h.reg y hy).mono fun r => r.mono fun _ c => c.of_le (by exact_mod_cast hj),
   fun i hi => (h.poly i (hi.trans hj)).lower (by exact_mod_cast hd)⟩

theorem pre {u : ℋ (F → ℝ → G)} {f : ℋ (E → F)}
    (hu : TimeAt K d j u (f x) t)
    (hf : K.PolyAt d f x) (hd : 1 ≤ d) :
    TimeAt K d j (fun y r => u (f y) r) x t := /-impl-/ by
  have p : 1 ≤ (d:ℕ∞) := by exact_mod_cast hd
  exact ⟨fun y hy => hu.reg _ (hf.negl p hy), fun i hi => (hu.poly i hi).comp hf p⟩

lemma p0 (h : TimeAt K d j u x t) :
    K.PolyAt d (fun y => u y t) x := /-impl-/ h.poly 0 (Nat.zero_le _)

lemma zero (h : ∀ y : ℋ E, K.Negl (y-x) → Ev (∀ᶠ s in 𝓝 t, CAt 0 (u y) s))
    (hp : K.PolyAt d (fun y => u y t) x) :
    TimeAt K d 0 u x t := /-impl-/
  ⟨h, fun i hi => by obtain rfl := Nat.eq_zero_of_le_zero hi; exact hp⟩

-- begin internal

private lemma iter_congr {t : ℝ} {f g : ℝ → F} (e : f =ᶠ[𝓝 t] g) (i : ℕ) :
    deriv^[i] f t = deriv^[i] g t := by
  simpa only [iteratedDeriv_eq_iterate] using e.iteratedDeriv_eq i

-- end internal

theorem congr {v : ℋ (E → ℝ → F)} (h : TimeAt K d j u x t)
    (e : ∀ y : ℋ E, K.Negl (y-x) → Ev (u y =ᶠ[𝓝 t] v y)) :
    TimeAt K d j v x t := /-impl-/ by
  constructor
  · intro y hy
    evt [h.reg y hy, e y hy] with r e
    filter_upwards [r, e.eventually_nhds] with z hz e
    exact hz.congr_of_eventuallyEq (EventuallyEq.symm e)
  · exact fun i hi => (h.poly i hi).congr fun y hy => (e y hy).mono fun e => iter_congr e i

theorem dt (hu : TimeAt K d j u x t) (hj : k+1 ≤ j) :
    TimeAt K d k (fun y => deriv (u y)) x t := /-impl-/
  ⟨fun y hy => (hu.reg y hy).mono fun r => r.mono fun _ c =>
      c.derivWithin (by exact_mod_cast hj),
    fun i hi => hu.poly (i+1) (by omega)⟩

theorem primitive {v : ℋ (E → ℝ → F)} (hv : TimeAt K d j v x t)
    (hp : K.PolyAt d (fun y => u y t) x)
    (hd : ∀ y : ℋ E, K.Negl (y-x) →
      Ev (∀ᶠ r in 𝓝 t, HasDerivAt (u y) (v y r) r)) :
    TimeAt K d (j+1) u x t := /-impl-/ by
  constructor
  · intro y hy
    evt [hv.reg y hy, hd y hy] with r h
    filter_upwards [r, h.eventually_nhds] with _ hr h
    rw [Nat.cast_add, Nat.cast_one]
    exact CAt.succ_of_hasDerivAt h hr
  · intro i hi
    cases i with
    | zero => exact hp
    | succ i =>
      refine (hv.poly i (by omega)).congr fun y hy => ?_
      evt [hd y hy] with h
      exact iter_congr (g := deriv (u y)) (h.mono fun _ hr => hr.deriv.symm) i

lemma derivatives (h : TimeAt K d (j+1) u x t) (y : ℋ E) (hy : K.Negl (y-x)) :
    Ev (∀ᶠ s in 𝓝 t, HasDerivAt (u y) (deriv (u y) s) s) := /-impl-/
  (h.reg y hy).mono fun r => r.mono fun _ c => (c.differentiableAt (by simp)).hasDerivAt

theorem const {f : ℋ (E → F)} (h : K.PolyAt d f x) :
    TimeAt K d j (fun y _ => f y) x t := /-impl-/ by
  induction j generalizing f with
  | zero => exact zero (fun _ _ => Ev.all (Eventually.of_forall fun _ => contDiffAt_const)) h
  | succ j ih =>
    exact (ih Scale.PolyAt.zero).primitive h fun _ _ =>
      Ev.all (Eventually.of_forall fun _ => hasDerivAt_const _ _)

theorem clock (ht : K.Modt t) : TimeAt K d j (fun (_ : E) r => r) x t := /-impl-/ by
  cases j with
  | zero => exact zero (fun _ _ => Ev.all (Eventually.of_forall fun _ => contDiffAt_id)) (.const ht)
  | succ j =>
    exact (const (.const (const_m (1:ℝ)))).primitive (.const ht)
      fun _ _ => Ev.all (Eventually.of_forall fun _ => hasDerivAt_id _)

theorem prodMk (hu : TimeAt K d j u x t) (hv : TimeAt K d j v x t) :
    TimeAt K d j (fun y r => (u y r, v y r)) x t := /-impl-/ by
  induction j generalizing u v with
  | zero =>
    refine zero ?_ (hu.p0.prodMk hv.p0)
    intro y hy
    evt [hu.reg y hy, hv.reg y hy] with c r
    filter_upwards [c, r] with _ c r
    exact c.prodMk r
  | succ j ih =>
    refine (ih (hu.dt le_rfl) (hv.dt le_rfl)).primitive (hu.p0.prodMk hv.p0) ?_
    intro y hy
    evt [hu.derivatives y hy, hv.derivatives y hy] with c r
    filter_upwards [c, r] with _ c r
    exact c.prodMk r

/-- Through a nonlinear operation: supply `d+j` smoothness for the
operation (we want `d` even after time differentiation `j` times). -/
theorem post (hu : TimeAt K d j u x t) {f : ℋ (F → G)}
    (hf : K.PolyAt (d+j : ℕ) f (u x t)) (hd : 1 ≤ d) :
    TimeAt K d j (fun y r => f (u y r)) x t := /-impl-/ by
  have p : 1 ≤ (d:ℕ∞) := by exact_mod_cast hd
  induction j generalizing F with
  | zero =>
    rw [add_zero] at hf
    refine zero ?_ (hu.p0.thenPost hf p)
    intro y hy
    evt [hu.reg y hy, (hf.transfer (hu.p0.negl p hy)).reg 0 zero_le] with c r
    have m := c.self_of_nhds
    filter_upwards [c, m.continuousAt.eventually (r.eventually (by simp))] with _ c r
    exact r.comp _ c
  | succ j ih =>
    let q : ℋ (F × F) := (u x t, deriv (u x) t) -- Cur pair
    have pair := (hu.lower le_rfl (show j ≤ _ by omega)).prodMk (hu.dt le_rfl)
    have id : K.PolyAt (d+j:ℕ) (fun y => y) q := .id pair.p0.val
    have pd := hf.fderiv (m := (d+j:ℕ)) (by exact_mod_cast le_rfl)
    have pd' := (pd.via_fst (x := q)).clm_apply id.snd
    refine (ih pair pd').primitive (hu.p0.thenPost (hf.lower (by simp)) p) ?_
    intro y hy
    have pf := (hf.transfer (hu.p0.negl p hy)).reg 1 (by norm_cast; omega)
    evt [hu.derivatives y hy, pf] with c r
    filter_upwards [c, c.self_of_nhds.continuousAt.eventually (r.eventually (by simp))]
      with _ c r
    exact (r.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt _ c

theorem recenter (h : TimeAt K d j u x t) {y : ℋ E} (hy : K.Negl (y-x)) :
    TimeAt K d j u y t := /-impl-/
  ⟨fun _ hz => h.reg _ (hz.trans hy), fun i hi => (h.poly i hi).transfer hy⟩

theorem clm (hu : TimeAt K d j u x t) {L : ℋ (F →L[ℝ] G)}
    (hL : K.Modt L) (hd : 1 ≤ d) :
    TimeAt K d j (fun y r => L (u y r)) x t := /-impl-/
  hu.post ((PolyAt.id hu.p0.val).clm hL) hd

end TimeAt

-- begin internal

/-- From time jets (even pointwise bounds) for a family of linear
operators, get joint estimates, sacrificing one derivative. -/
private lemma joint {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {L : ℝ → E →L[ℝ] F}
    (h : ∀ (v : ℋ E), K.Modt v → ∀ t : ℋ ℝ,
      TimeAt K 0 j (fun v r => L r v) v t)
    (hx : K.Modt x) (hd : d < j) :
    K.PolyAt d (fun p => L p.2 p.1) (x, t) := by
  have hf := (PolyAt.id (n := d) hx).via_fst (x := (x, t)) (f := fun y => y)
  suffices K.PolyAt d L t from this.via_snd.clm_apply hf
  refine poly_op fun v hv y _ n hn => ?_
  have ht := h v ((const_m _).mono_norm hv) y
  have hle : n ≤ j := le_trans (by exact_mod_cast hn) hd
  refine ⟨(ht.reg v .refl).mono fun hr =>
    hr.self_of_nhds.of_le (by exact_mod_cast hle), ?_⟩
  refine (ht.poly n hle).val.norm.mono_norm (Ev.all fun [_] => ?_)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate]

-- end internal

/-! ## Painting into periodic space -/

section
open Metric

-- begin internal

private def ink : ContDiffBump (0 : X 3) :=
  ⟨2, 3, by norm_num, by norm_num⟩

-- end internal

/-- A smooth spatial cutoff. -/
def dye : X 3 → ℝ := /-impl-/ ink

theorem dye_reg : ContDiff ℝ (↑(⊤ : ℕ∞)) dye := /-impl-/ ink.contDiff

theorem dye_one {x : X 3} (hx : ‖x‖ ≤ 2) : dye x = 1 := /-impl-/
  ink.one_of_mem_closedBall (by simpa [ink])

/-- Smoothly localize and periodize. -/
@[expose] def paint (f : X 3 → E) := roll (fun x => dye x • f x)

theorem per_paint (f : X 3 → E) : Per (paint f) := /-impl-/ per_roll _

theorem support_dye (f : X 3 → E) :
    Function.support (fun x => dye x • f x) ⊆ cube 3 := /-impl-/ by
  intro x hx
  have h : x ∈ Function.support (ink : X 3 → ℝ) := fun e =>
    hx (by simp only [show dye x = 0 from e, zero_smul])
  exact ball_subset_cube _ (ball_subset_ball Real.pi_gt_three.le (ink.support_eq ▸ h))

theorem paint_eq (f : X 3 → E) {x} (hx : ‖x‖ ≤ 2) :
    paint f x = f x := /-impl-/ by
  have hc := mem_cube_of_lt (lt_of_le_of_lt hx (by linarith only [Real.pi_gt_three]))
  simp only [paint, roll_eqOn_cube (support_dye f) hc, dye_one hx, one_smul]

end

/-! ## Slate and decoding -/

@[expose] section
/-- Global spacetime arrays. Ideally all entries on the domain are spatial
derivatives of a single function; in general they are independent. For
a valid stage and sufficiently large budgets, we recover (linearly) a
global field at each time with a gain of `l` spatial derivatives over
`L²`; if the entries were coherent on a slice, recovery is correct there.
This lets us work with a fixed Banach space irrespective of slab. -/
def Slate (_s : Stage) (l j : ℕ) :=
  ConeCover.Word 3 l → CKSpace j (Set.univ : Set (X 4)) (ER.Ten ℝ)

local instance wordFintype (l : ℕ) : Fintype (ConeCover.Word 3 l) :=
  Fintype.ofFinite _

instance (s : Stage) (l j : ℕ) : NormedAddCommGroup (Slate s l j) :=
  inferInstanceAs <| NormedAddCommGroup (_ → _)

instance (s : Stage) (l j : ℕ) : NormedSpace ℝ (Slate s l j) :=
  inferInstanceAs <| NormedSpace ℝ (_ → _)
end
attribute [local instance] wordFintype

instance (s : Stage) (l j : ℕ) : CompleteSpace (Slate s l j) := /-impl-/
  inferInstanceAs (CompleteSpace (_ → _))

namespace Slate
open Torus.ConeCover ER
variable {s : Stage}

-- begin internal

private abbrev Words (l) := Word 3 l
private abbrev Mat (l) := Words l → Ten ℝ
private abbrev Global (j) := CKSpace j (univ : Set (X 4)) (Ten ℝ)
private def entry (w : Words l) : Slate s l j →L[ℝ] Global j :=
  ContinuousLinearMap.proj w

/- Read at each time by sampling at a bounded set of representatives.
We use continuous functions on a closed ball (sup norm), to which we
can apply a recovery operator as a last step. -/

private def screen : X 3 → X 3 := paint id

private lemma screen_reg : ContDiff ℝ 1 screen :=
  contDiff_roll (.of_support_subset_isCompact (isBounded_cube 3).isCompact_closure
    ((support_dye id).trans subset_closure))
    ((dye_reg.of_le (by simp)).smul contDiff_id)

private lemma screen_bd : ∃ C, ∀ x, ‖screen x‖ ≤ C :=
  let ⟨_, _, h⟩ := (per_paint id).bounded screen_reg.continuous
  ⟨_, h⟩

private abbrev Ball := Metric.closedBall (0 : X 3) screen_bd.choose
private def z (x : X 3) : Ball := ⟨screen x, by simpa [Ball] using screen_bd.choose_spec x⟩

private abbrev Picture (l) := C(Ball, Mat l)

private def fetch (u : Slate s l j) (i : ℕ) (x : X 4) : Mat l :=
  fun w => (entry w u).jet (List.replicate i 0) x

private lemma fetch_c (u : Slate s l j) (i) : Continuous (fetch u i) :=
  continuous_pi fun w => by simpa using! (entry w u).good.continuousOn (List.replicate i 0)

private lemma fetch_bd (u : Slate s l j) (i) (x) : ‖fetch u i x‖ ≤ ‖u‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun w =>
    ((entry w u).bound _ _).trans (norm_le_pi_norm (show _ → _ from u) w)

private def imageL (s : Stage) (l j i : ℕ) (r : ℝ) : Slate s l j →ₗ[ℝ] Picture l where
  toFun u := ⟨fun x => fetch u i (X.cons r x), (fetch_c u i).comp (by fun_prop)⟩
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

private lemma image_bd (i r) (u : Slate s l j) : ‖imageL s l j i r u‖ ≤ 1 * ‖u‖ := by
  rw [one_mul]
  exact (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x => fetch_bd ..

private def read (s : Stage) (l j i : ℕ) (r : ℝ) : Slate s l j →L[ℝ] Picture l :=
  (imageL s l j i r).mkContinuous 1 (image_bd i r)

private lemma read_c (u : Slate s l j) (i) :
    Continuous (fun r => read s l j i r u) :=
  ContinuousMap.continuous_of_continuous_uncurry _ ((fetch_c u i).comp
    (f := fun p : ℝ × Ball => X.cons p.1 p.2.val) (by fun_prop))

private def sample (x : Ball) (w : Words l) : Picture l →L[ℝ] Ten ℝ :=
  (ContinuousLinearMap.proj w).comp (ContinuousMap.evalCLM ℝ x)

private lemma vertical (r q : ℝ) (x : X 3) :
    X.cons r x + (q-r) • axis (X 4) 0 = X.cons q x := by
  rw [axis_pi]
  ext i
  cases i using Fin.cases <;> simp

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] in
private theorem der_ext [CompleteSpace E] [CompleteSpace F] {ι : Type} {f g : ℝ → E}
    (c : Continuous g) (L : ι → E →L[ℝ] F)
    (ext : ∀ x y, (∀ i, L i x = L i y) → x = y)
    (der : ∀ i t, HasDerivAt (fun s => L i (f s)) (L i (g t)) t)
    (t) : HasDerivAt f (g t) t := by
  have d := (intervalIntegral.integral_hasDerivAt_right
    (c.intervalIntegrable t t) (c.stronglyMeasurableAtFilter _ _) c.continuousAt).add_const (f t)
  refine d.congr_of_eventuallyEq (Eventually.of_forall fun r => ext _ _ fun i => ?_)
  rw [map_add, ← ContinuousLinearMap.intervalIntegral_comp_comm (L i) (c.intervalIntegrable t r)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => der i x)
    (((L i).continuous.comp c).intervalIntegrable t r), sub_add_cancel]

private lemma read_der (u : Slate s l j) {i : ℕ} (hi : i < j) (t : ℝ) :
    HasDerivAt (fun r => read s l j i r u) (read s l j (i+1) t u) t := by
  refine der_ext (read_c u (i+1))
    (fun z : Ball × Words l => sample z.1 z.2)
    (fun _ _ h => ContinuousMap.ext fun x => funext fun w => h (x, w)) ?_ t
  rintro ⟨x, w⟩ r
  have d := (entry w u).good.deriv 0 (List.replicate i 0) (by simpa)
    (X.cons r x.val) (by simp)
  unfold HasLineDerivAt at d
  rw [← sub_self r] at d
  have d' := d.comp_sub_const r r
  simp only [vertical] at d'
  exact d'

private lemma time_read (i : ℕ) (hi : i+k ≤ j) {u : ℋ (Slate s l j)} (hu : K.Modt u) :
    TimeAt K d k (fun v t => read s l j i t v) u t := by
  have v (n) : K.PolyAt d (fun w => read s l j n t w) u :=
    (PolyAt.id hu).clm ((const_m 1).mono_norm (Ev.all
      ((read ..).opNorm_le_bound zero_le_one (image_bd n t))))
  induction k generalizing i with
  | zero =>
    exact .zero (fun w _ => Ev.all (Eventually.of_forall fun _ =>
      (contDiff_zero.mpr (read_c w i)).contDiffAt)) (v i)
  | succ k ih =>
    exact (ih _ (by omega : i+1+k ≤ _)).primitive (v i)
      fun w _ => Ev.all (Eventually.of_forall (read_der w (by omega)))

/- Turn a picture into a high-regularity spatial field, componentwise by
recovery. -/

private abbrev T0 := (tor 3).Space 0
private def color (i : IdS) : Ten ℝ →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)

private def obs (p : Picture l) (i : IdS) (w : Words l) (x : X 3) : ℂ :=
  color i (p (z x) w)

private lemma per (p : Picture l) (i w) : Per (obs p i w) := by
  have hz : Per z := fun x k => Subtype.ext (per_paint id x k)
  exact hz.comp (fun y => color i (p y w))

private lemma obs_c (p : Picture l) (i w) : Continuous (obs p i w) :=
  (color i).continuous.comp ((continuous_apply w).comp
    (p.continuous.comp (screen_reg.continuous.subtype_mk _)))

private lemma obs_bd (p : Picture l) (i w) :
    (tor 3).Bd 0 (fc (obs p i w)) ‖p‖ :=
  (CBdD.of_fc (per p i w) (CBd.zero_iff.mpr ⟨obs_c p i w, fun _ =>
    (Complex.norm_real _).le.trans ((norm_le_pi_norm _ i).trans
      ((norm_le_pi_norm _ w).trans (p.norm_coe_le_norm _)))⟩)).bd_zero

private def obsL (i : IdS) (w : Words l) : Picture l →L[ℝ] T0 :=
  let lm : Picture l →ₗ[ℝ] T0 := {
    toFun := fun p => ⟨_, (obs_bd p i w).has⟩
    map_add' := fun p q =>
      HScale.Space.ext (fcr_add_cont (Complex.continuous_re.comp (obs_c p i w))
        (Complex.continuous_re.comp (obs_c q i w)))
    map_smul' := fun r p =>
      HScale.Space.ext (fcr_smul_real r (fun x => (obs p i w x).re))
  }
  lm.mkContinuous 1 fun p => (obs_bd p i w).norm_le.trans (one_mul _).ge

private theorem recover_op (s : Stage) (l : ℕ) :
    ((tor 3).pi (Words l)).Op 0 (tor 3) l (s.cover.recover l)
      (recConst 3 l * s.cover.loss l) := by
  simpa only [zero_add] using s.cover.recover_op l l (j := 0) (by simp)

private def load (s : Stage) (l) (i : IdS) :
    Picture l →L[ℝ] (tor 3).Space l :=
  (((recover_op s l).clm.comp ((tor 3).piMk _)).restrictScalars ℝ).comp
    (ContinuousLinearMap.pi (obsL i))

private abbrev High (l : ℕ) := (↑(3:ℕ):ℝ)/2 < l

private def finish (s : Stage) (l : ℕ) : Picture l →L[ℝ] Fld 3 l (Ten ℝ) :=
  if h : High l then
    Fld.pi.comp (ContinuousLinearMap.pi fun i => (synrCLM h).comp (load s l i))
  else 0

-- end internal

/-- Decode at a given time, already a spatial Sobolev field. -/
def atTime (s : Stage) (l j : ℕ) (r : ℝ) :
    Slate s l j →L[ℝ] Fld 3 l (Ten ℝ) := /-impl-/
  (finish s l).comp (read s l j 0 r)

/-- Decoded field. -/
@[expose] def render (u : Slate s l j) : Tensor ℝ :=
  fun y => (atTime s l j (y 0) u).val (X.tail y)

theorem time {u : ℋ (Slate s l j)} (hu : K.Modt u) :
    TimeAt K d j (fun v t => atTime s l j t v) u t := /-impl-/
  ((time_read 0 (by simp) hu).clm (const_m _) (Nat.succ_pos d)).lower (Nat.le_succ _) le_rfl

theorem poly (hd : d < j) {u : ℋ (Slate s l j)} (hu : K.Modt u) :
    K.PolyAt d (fun v => atTime s l j v.2 v.1) (u, t) := /-impl-/
  (joint (fun _ hv _ => time_read 0 (by simp) hv) hu hd).fixL (finish s l)

-- begin internal
/- Recovery on a slice by intrinsic Fourier recovery. -/

private theorem high (hl : 20 ≤ l) : High l := by
  unfold High; exact lt_of_lt_of_le (by norm_num : _ < (20:ℝ)) (by exact_mod_cast hl)

private lemma decode_val (hl : 20 ≤ l) (u : Slate s l j) (r : ℝ) (x : X 3) (i : IdS) :
    (atTime s l j r u).val x i =
      synr (load s l i (read s l j 0 r u)).val x := by
  rw [atTime, finish, dite_eq_left (high hl)]
  rfl

section
variable {D : Set (X 3)}

private lemma dp_chain (f : Words l → X 3 → ℂ) (per : ∀ w, Per (f w))
    (r : ∀ w, ContDiff ℝ 1 (f w))
    (h : ∀ i w (hw : (i::w).length ≤ l), EqOn (f ⟨i::w, hw⟩)
      (pd i (f ⟨w, Nat.le_of_succ_le hw⟩)) (interior D))
    (w : Words l) :
    EqIn (fc (f w)) (w.val.foldr dp (fc (f ⟨[], Nat.zero_le _⟩))) D := by
  obtain ⟨w, hw⟩ := w
  induction w with
  | nil => exact EqIn.refl _ _
  | cons i w ih =>
    have len : w.length ≤ l := Nat.le_of_succ_le hw
    refine EqIn.trans ?_ ((ih len).dp i)
    rw [← fc_pd (per _) (r _)]
    refine (eqIn_fc_cont_iff (per _) (r _).continuous ((per _).pd i) ?_).mpr (h i w hw)
    exact ((r _).continuous_fderiv (by simp)).clm_apply continuous_const

private lemma recover_eq (hs : s.cover.Valid D) (dense : D ⊆ closure (interior D))
    (hl : 20 ≤ l) (p : Picture l) (i : IdS)
    (r : ∀ w, ContDiff ℝ 1 (obs p i w))
    (h : ∀ a w (hw : (a::w).length ≤ l), EqOn (obs p i ⟨a::w, hw⟩)
      (pd a (obs p i ⟨w, Nat.le_of_succ_le hw⟩)) (interior D)) :
    EqOn (syn (load s l i p).val) (obs p i ⟨[], Nat.zero_le _⟩) D := by
  have su := (load s l i p).property.tor_summable (high hl)
  refine (EqOn.closure ?_ (continuous_syn su) (r _).continuous).mono dense
  apply (eqIn_fc_cont_iff (per_syn _) (continuous_syn su) (per p i _) (r _).continuous).mp
  rw [fc_syn su]
  exact hs.eqIn_recover (slow_fc _) _ (fun _ => slow_fc _) (dp_chain _ (per p i) r h)

/-- If slate words agree with spatial derivatives of a field on a
slice then the recovered field agrees there. -/
private theorem decode_eq (hs : s.cover.Valid D) (dense : D ⊆ closure (interior D))
    (small : ∀ x ∈ D, ‖x‖ ≤ 1)
    (hl : 20 ≤ l) (hj : 2 ≤ j) (u : Slate s l j) (t : ℝ) (g : X 3 → Ten ℝ)
    (he : ∀ w : Words l, ∀ x ∈ D, (entry w u).val (X.cons t x) = pds w.val g x) :
    EqOn (atTime s l j t u).val g D := by
  let f (w : Words l) (x) := (entry w u).val (X.cons t (screen x))
  have e (w) : EqOn (f w) (pds w.val g) D := by
    intro x hx
    have h : screen x = x := paint_eq id ((small x hx).trans (by norm_num))
    unfold f; rw [h]; exact he w x hx
  have r (w) : ContDiff ℝ 1 (f w) := by
    have a : ContDiff ℝ 1 (entry w u).val := contDiff_iff_contDiffAt.mpr
      fun _ => ((entry w u).cOn _ (by simp)).of_le (by norm_cast; omega)
    exact a.comp (by have := screen_reg; fun_prop)
  intro x hx
  ext i
  rw [decode_val hl, ← show f ⟨[], Nat.zero_le _⟩ x = g x from e _ hx]
  refine congrArg Complex.re (recover_eq hs dense hl _ i
    (fun w => (color i).contDiff.comp (r w)) ?_ hx)
  intro a w hw y hy
  let v : Words l := ⟨w, Nat.le_of_succ_le hw⟩
  have ev : f v =ᶠ[𝓝 y] pds w g :=
    (isOpen_interior.eventually_mem hy).mono fun _ h => e _ (interior_subset h)
  change color i (f ⟨_, hw⟩ y) = pd a (fun z => color i (f v z)) y
  rw [pd_clm _ _ ((r v).differentiable (by simp) y), pd_congr a ev, e _ (interior_subset hy)]
  rfl

end

-- end internal

end Slate

/-! ## Encoding

Work first with pages on the actual slab; the encode extends these to
global pages using cones.
-/

open Torus.ConeCover ER

abbrev Slate.I (s : Stage) (a : ℝ) := Icc a (a+s.L)
abbrev Slate.sheet (s : Stage) (a : ℝ) := s.slab (I s a)
@[expose] def Slate.layer (f : Tensor ℝ) (w : List (Fin 3)) (x : X 4) :=
  pds w (Wave.slice f (x 0)) (X.tail x)

/-- Class for encoding: `l` spatial derivatives, each of spacetime
class `C^j` on the slab. -/
@[expose] def Printable (s : Stage) (l j : ℕ) (a : ℝ) (f : Tensor ℝ) : Prop :=
  ∀ w : Word 3 l, COn j (Slate.layer f w) (Slate.sheet s a)

namespace Slate

variable {s : Stage}

-- begin internal

private def lift (w : List (Fin 3)) := w.map Fin.succ

private lemma layer_ev {f : Tensor ℝ} {x} (c : CAt k f x)
    (w : Words l) (h : l ≤ k) :
    layer f w =ᶠ[𝓝 x] pds (lift w) f := by
  filter_upwards [c.ev_nat] with y hy
  have h' := CAt.lower hy (Nat.cast_le.mpr (w.property.trans h))
  simpa only [layer, lift, X.cons_tail] using Wave.pds_slice (x := X.tail y) (t := y 0)
    w.val (u := f) (by simpa only [X.cons_tail] using h')

-- end internal

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.printable {a : ℝ} {f : Tensor ℝ}
    (hf : COn (l+j : ℕ) f (s.slab (Icc a (a+s.L)))) :
    Printable s l j a f := /-impl-/ by
  intro w x hx
  have len : j + (lift w).length ≤ l+j := by
    simpa only [lift, List.length_map, add_comm l j] using Nat.add_le_add_left w.property j
  exact CAt.congr ((hf x hx).pds _ (by exact_mod_cast len))
    (layer_ev (hf x hx) w (by omega))

-- begin internal

private abbrev Page (s : Stage) (j : ℕ) (a : ℝ) := CKSpace j (sheet s a) (Ten ℝ)
private def page (s : Stage) (j : ℕ) (a : ℝ) (f : Tensor ℝ) (w : Words l) : Page s j a :=
  ckRep j (layer f w) (sheet s a)

section Extension

variable (hs : s.Valid) {a₀ : ℝ}
include hs

private lemma has_cones : ∃ p : ℝ × ℝ, ∀ a, CKCones (sheet s a) univ p.1 p.2 := by
  obtain ⟨δ, pos, cone⟩ := hs.cones
  refine ⟨(min (min δ 1) (s.L/8), min δ 1 / 4), fun a => ?_⟩
  have h := lt_add_of_pos_right a hs.pos
  simpa only [add_sub_cancel_left] using! (cone.mono (min_le_left δ 1)).ck_slab (lt_min pos one_pos)
    (min_le_right ..) ordConnected_Icc (left_mem_Icc.mpr h.le) (right_mem_Icc.mpr h.le) h

private lemma shape (a) : CKCones (sheet s a) univ (has_cones hs).choose.1 (has_cones hs).choose.2 :=
  (has_cones hs).choose_spec a

private lemma full (a) : closure (interior (sheet s a)) = sheet s a := by
  rw [(shape hs a).lipDomain.closure_interior]
  exact (hs.compact_slab isCompact_Icc).isClosed.closure_eq

private lemma comp (a) : IsCompact (closure (interior (sheet s a))) := by
  rw [full hs]
  exact hs.compact_slab isCompact_Icc

open Classical in
omit hs in
private def send (s : Stage) (j : ℕ) (a : ℝ) : Page s j a →L[ℝ] Global j :=
  if hs : s.Valid then (shape hs a).ckCLM j _ else 0

private lemma send_val (p : Page s j a₀) :
    EqOn (send s j a₀ p).val p.val (sheet s a₀) := by
  rw [send, dite_eq_left hs, (shape hs _).ckCLM_val]
  exact ((shape hs a₀).ckExtend_eqOn _).mono subset_closure

private lemma send_m (j) : K.Modt (send s j a) := by
  unfold send
  simp only [dite_eq_left hs]
  exact (const_m _).mono_norm (Ev.all (shape hs a).ckCLM_bound)

private lemma page_val {f} (c : Printable s l j a₀ f) (w : Words l) :
    EqOn (page s j a₀ f w).val (layer f w) (sheet s a₀) :=
  (CKOn.of_cOn (comp hs a₀) (by rw [full hs]; exact c w)).rep.mono (full hs a₀).symm.subset

private lemma page_jet {f} (c : Printable s l j a₀ f) (w : Words l)
    (v : List (Fin 4)) (hv : v.length ≤ j) {x} (hx : x ∈ interior (sheet s a₀)) :
    (page s j a₀ f w).jet v x = pds v (layer f w) x := by
  rw [CKSpace.jet_eq_pds _ v hv hx]
  exact pds_congr v ((page_val hs c w).eventuallyEq_of_mem (mem_interior_iff_mem_nhds.mp hx))

end Extension

-- end internal

/-- Write a field into a slate; guaranteed on printable fields. -/
def write (s : Stage) (l j : ℕ) (a : ℝ) (f : Tensor ℝ) : Slate s l j := /-impl-/
  show _ → _ from fun w => send s j a (page s j a f w)

lemma layer_congr {f g : Tensor ℝ} {x} (e : f =ᶠ[𝓝 x] g) (w : List (Fin 3)) :
    layer f w =ᶠ[𝓝 x] layer g w := /-impl-/ by
  filter_upwards [e.eventually_nhds] with x h
  have ht : Tendsto (X.cons (x 0)) (𝓝 (X.tail x)) (𝓝 x) := by
    simpa using (show Continuous (X.cons (x 0)) by fun_prop).tendsto (X.tail x)
  exact pds_congr w ((show f =ᶠ[𝓝 x] g from h).comp_tendsto ht)

theorem render_write (hs : s.Valid) (hl : 20 ≤ l) (hj : 2 ≤ j) {a : ℝ} {f : Tensor ℝ}
    (hf : Printable s l j a f) :
    EqOn (write s l j a f).render f (sheet s a) := /-impl-/ by
  intro x hx
  have hy : X.tail x ∈ s.slice (x 0) := by simpa [Stage.slice] using hx.1
  refine Eq.trans (decode_eq (hs.cover (x 0))
    (by rw [(hs.lip_slice _).closure_interior]; exact subset_closure)
    (fun _ => norm_slice hs.small) hl hj _ _ (Wave.slice f (x 0)) ?_ hy) ?_
  · intro w y hy
    have h : X.cons (x 0) y ∈ sheet s a := ⟨hy, hx.2⟩
    simpa only [layer, X.cons_zero, X.tail_cons] using!
      ((send_val hs _).trans (page_val hs hf w)) h
  · simp [Wave.slice]

theorem write_congr (hs : s.Valid) {a : ℝ} {f g : Tensor ℝ}
    (hf : Printable s l j a f) (hg : Printable s l j a g)
    (he : EqOn f g (sheet s a)) :
    write s l j a f = write s l j a g := /-impl-/ by
  funext w
  refine congrArg (send ..) (CKSpace.ext (fun x hx => ?_))
  rw [page_val hs hf w (interior_subset hx), page_val hs hg w (interior_subset hx)]
  exact (layer_congr (he.eventuallyEq_of_mem (mem_interior_iff_mem_nhds.mp hx)) _).self_of_nhds

-- begin internal

private lemma max_entry (u : ℋ (Slate s l j)) :
    ∃ w : Words l, Ev (‖u‖ ≤ ‖entry w u‖) := by
  have : Nonempty (Words l) := ⟨⟨[], Nat.zero_le _⟩⟩
  have h : Ev (∃ w ∈ (univ : Set (Words l)), ‖u‖ ≤ ‖entry w u‖) := by
    evt []
    obtain ⟨w, h⟩ := Finite.exists_max (fun w => ‖entry w u‖)
    exact ⟨w, trivial, (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr h⟩
  simpa using (Ev.exists_mem_finite (toFinite univ)).mp h

private lemma spritz (hs : s.Valid) (w : Words l)
    (v : List (Fin 4)) (hv : v.length ≤ j) (x : ℋ (X 4)) (hx : Ev (x ∈ interior (sheet s a))) :
    ∃ u : List (Fin 4), u.length ≤ l+j ∧ Ev (x ∈ sheet s a) ∧
      ∀ f : ℋ (Tensor ℝ), Ev (COn (l+j : ℕ) f (sheet s a)) →
        Ev (pds u f x = (page s j a f w).jet v x) := by
  have len : (v ++ lift w).length ≤ l+j := by
    simpa only [lift, List.length_append, List.length_map, add_comm l j] using Nat.add_le_add hv w.property
  refine ⟨_, len, hx.mono (fun h => interior_subset h), fun f hf => ?_⟩
  evt [hx, hf]
  rw [page_jet hs (printable hf) w v hv hx, pds_append]
  exact pds_congr v (layer_ev (hf x (interior_subset hx)) w (by omega)).symm

-- end internal

theorem modt (hs : s.Valid) {f : ℋ (Tensor ℝ)}
    (hf : Ev (COn (l+j : ℕ) f (sheet s a)))
    (h : ∀ y : ℋ (X 4), Ev (y ∈ sheet s a) →
      ∀ w : List (Fin 4), w.length ≤ l+j → K.Modt (pds w f y)) :
    K.Modt (write s l j a f) := /-impl-/ by
  obtain ⟨w, e⟩ := max_entry (write s l j a f)
  suffices K.Modt (page s j a f w) from ((send_m hs _).at_modt this).norm.mono_norm e
  refine modt_ck fun v hv x hx => ?_
  obtain ⟨u, hu, hm, he⟩ := spritz hs w v hv x hx
  exact (h x hm u hu).congr (he f hf)

theorem negl (hs : s.Valid) {f g : ℋ (Tensor ℝ)}
    (hf : Ev (COn (l+j : ℕ) f (sheet s a)))
    (hg : Ev (COn (l+j : ℕ) g (sheet s a)))
    (h : ∀ y : ℋ (X 4), Ev (y ∈ sheet s a) →
      ∀ w : List (Fin 4), w.length ≤ l+j → K.Negl (pds w f y - pds w g y)) :
    K.Negl (write s l j a f - write s l j a g) := /-impl-/ by
  obtain ⟨w, e⟩ := max_entry (write s l j a f - write s l j a g)
  suffices K.Negl (page s j a f w - page s j a g w) from
    (((send_m hs _).at_negl this).congr (Ev.all (map_sub ..))).norm.mono_norm e
  refine negl_ck fun v hv x hx => ?_
  obtain ⟨u, hu, hm, he⟩ := spritz hs w v hv x hx
  refine (h x hm u hu).congr ?_
  evt [he f hf, he g hg] with p q
  rw [p, q]
  rfl

/-! ## A printing criterion

Jetwise polynomial dependence (with one parameter derivative to spare)
of a more regular sheet implies polynomial printing, compact derivative,
and detection of its tangent by values.
-/

/-- Hypotheses for polynomial printing. -/
structure Script (K : Scale) (s : Stage) (l j d : ℕ) (a : ℋ ℝ)
    (F : ℋ (E → Tensor ℝ)) (x : ℋ E) : Prop where
  valid : s.Valid
  hl : 20 ≤ l
  hj : 2 ≤ j
  hd : 1 ≤ (d : ℕ∞)
  print : ∀ y : ℋ E, K.Negl (y-x) → Ev (Printable s l (j+1) a (F y))
  jets : ∀ w : Word 3 l,
    ∀ z : ℋ (X 4), Ev (z ∈ interior (sheet s a)) →
      ∀ v : List (Fin 4), v.length ≤ j+1 →
        K.PolyAt (d+1) (fun y => pds v (layer (F y) w) z) x

namespace Script

/-- Print a family of fields. -/
abbrev printMap (s : Stage) (l j) (a : ℝ) (f : E → Tensor ℝ) (x : E) :=
  write s l j a (f x)

-- begin internal

private lemma lower_print {a : ℝ} {f} (c : Printable s l j a f) (h : k ≤ j) :
    Printable s l k a f :=
  fun w => COn.lower (c w) (Nat.cast_le.mpr h)

private abbrev piece (s : Stage) (j) (a : ℝ) (f : E → Tensor ℝ) (w : Words l) (x : E) :=
  page s j a (f x) w

-- end internal

variable {f : ℋ (E → Tensor ℝ)} (h : Script K s l j d a f x)
include h

theorem printable {y : ℋ E} (hy : K.Negl (y-x)) :
    Ev (Printable s l j a (f y)) := /-impl-/
  (h.print _ hy).mono fun r => lower_print r (by omega)

-- begin internal

private lemma poly_piece (hk : k ≤ j+1) (w : Words l) :
    K.PolyAt d (piece s k a f w) x :=
  poly_ck fun v hv z hz =>
    (h.jets w z hz v (hv.trans hk)).congr fun y hy =>
      (hz.and (h.print y hy)).mono fun ⟨hz, hy⟩ =>
        (page_jet h.valid (lower_print hy hk) w v hv hz).symm

-- end internal

theorem poly : K.PolyAt d (printMap s l j a f) x := /-impl-/ by
  unfold Slate
  exact PolyAt.pi (V := fun _ => Global j) fun w =>
    (h.poly_piece (Nat.le_succ j) w).clm (send_m h.valid _)

/-! For compactness and detection keep track of tangents of
the stronger, local pages. -/

local notation "D" => (fderiv ℝ (printMap s l j a f) x)

-- begin internal

private abbrev reduce (s : Stage) (j) (a : ℝ) : Page s (j+1) a →L[ℝ] Page s j a :=
  CKSpace.restrict (Nat.le_succ j) Subset.rfl

local notation "dot" => (fun w : Words l => fderiv ℝ (piece s (j+1) a f w) x)

private lemma cut (w : Words l) :
    Ev (∀ v, entry w (D v) = send s j a (reduce s j a (dot w v))) := by
  refine h.poly.pass (h.poly_piece le_rfl w) h.hd (entry w)
    ((send ..).comp (reduce ..)) (fun y hy => (h.print y hy).mono fun r => ?_)
  refine congrArg (send ..) (CKSpace.ext fun z hz => ?_)
  rw [page_val h.valid (lower_print r (Nat.le_succ j)) w (interior_subset hz)]
  exact ((CKSpace.val_restrict _ _ _ (subset_closure hz)).trans
    (page_val h.valid r w (interior_subset hz))).symm

private lemma cut_compact (w : Words l) : Ev (IsCompactOperator (fun v => entry w (D v))) := by
  evt [h.cut w] with e
  have c : IsCompactOperator (reduce s j a) :=
    CKSpace.compact_restrict (Nat.lt_succ_self _) _ (shape h.valid a).lipDomain (comp h.valid a)
  rw [funext e]
  exact (c.comp_clm (dot w)).clm_comp (send ..)

-- end internal

theorem compact : Ev (IsCompactOperator D) := /-impl-/ by
  have hh : Ev (∀ w, IsCompactOperator (fun v => entry w (D v))) :=
    eventually_all.mpr h.cut_compact
  evt [hh]
  choose S hc he using hh
  exact ⟨_, isCompact_pi_infinite hc, eventually_all.mpr he⟩

-- begin internal
/- Higher tangents inherit coherence on the interior. -/

private abbrev base (l) : Words l := ⟨[], Nat.zero_le _⟩

private lemma dot_base (z : ℋ (X 4)) (hz : Ev (z ∈ sheet s a)) :
    Ev (∀ v, (D v).render z = (dot (base l) v).val z) := by
  refine h.poly.pass (h.poly_piece le_rfl (base _)) h.hd
    ((Fld.eval (high h.hl) (X.tail z)).comp (atTime s l j (z 0))) (CKSpace.eval [] z)
    (fun y hy => ?_)
  evt [hz, h.print y hy] with hz r
  refine Eq.trans (render_write h.valid h.hl h.hj (lower_print r (Nat.le_succ j)) hz)
    ((page_val h.valid r (base _) hz).trans ?_).symm
  change f y (X.cons (z 0) (X.tail z)) = _
  rw [X.cons_tail]

omit h in
private lemma cons {a : ℝ} {f} (c : Printable s l (j+1) a f)
    (i : Fin 3) (w : Words l) {z} (hz : z ∈ sheet s a) :
    pd i.succ (layer f w) z = layer f (i::w.val) z := by
  have d := (c w z hz).diff (by simp)
  have e := Wave.pd_slice (x := X.tail z) (t := z 0) (u := layer f w) i
    (by rw [X.cons_tail]; exact d)
  rw [X.cons_tail] at e
  rw [← e, show Wave.slice (layer f w) (z 0) = pds w (Wave.slice f (z 0)) from
    funext fun _ => by simp [Wave.slice, layer]]
  rfl

private lemma dot_cons (i : Fin 3) (w : Words l) (hi : (i::w.val).length ≤ l)
    (z : ℋ (X 4)) (hz : Ev (z ∈ interior (sheet s a))) :
    Ev (∀ v, (dot w v).jet [i.succ] z = (dot ⟨_, hi⟩ v).val z) :=
  (h.poly_piece le_rfl w).pass (h.poly_piece le_rfl ⟨_, hi⟩) h.hd
    (CKSpace.eval [i.succ] z) (CKSpace.eval [] z) fun y hy =>
      (hz.and (h.print y hy)).mono fun ⟨hz, c⟩ =>
        (page_jet h.valid c w [i.succ] (by simp) hz).trans
          ((cons c i w (interior_subset hz)).trans (page_val h.valid c ⟨_, hi⟩ (interior_subset hz)).symm)

/- Interpolate to drop one order with negligible norm, if values negligible.
Uses uniform cones in the interior. -/

omit h in
private lemma reduce_negl (hs : s.Valid) {p : ℋ (Page s (j+1) a)} (hp : K.Modt p)
    (h0 : ∀ z : ℋ (X 4), Ev (z ∈ interior (sheet s a)) → K.Negl (p.val z)) :
    K.Negl (reduce s j a p) :=
  negl_ck_interp (Nat.lt_succ_self _) hp
    ⟨_, lt_min (shape hs 0).rpos (shape hs 0).apos, Ev.all (shape hs a).commonCones⟩ h0
    (Ev.all (fun hz => CKSpace.val_restrict (Nat.le_succ j) Subset.rfl p (subset_closure hz)))

-- end internal

/-- Detect the approximate kernel of the derivative just on rendered
values. -/
theorem kernel {v : ℋ E} (hv : K.Modt v)
    (he : ∀ z : ℋ (X 4), Ev (z ∈ sheet s a) → K.Negl ((D v).render z)) :
    K.Negl (D v) := /-impl-/ by
  have p (w : Words l) : K.Modt (dot w v) :=
    ((h.poly_piece le_rfl w).has h.hd).2.at_modt hv
  have n (w : Words l) : K.Negl (reduce s j a (dot w v)) := by
    obtain ⟨w, hw⟩ := w
    induction w with
    | nil =>
      refine reduce_negl h.valid (p _) fun z hz => ?_
      have hz := hz.mono fun t => interior_subset t
      exact (he z hz).congr ((h.dot_base z hz).mono fun e => e _)
    | cons i w ih =>
      refine reduce_negl h.valid (p _) fun z hz => ?_
      let u : Words l := ⟨w, Nat.le_of_succ_le hw⟩
      have len : [i.succ].length ≤ j := by have := h.hj; simp; omega
      refine (ih u.property).norm.mono_norm ?_
      evt [hz, h.dot_cons i u hw z hz] with hz e
      rw [← e, ← CKSpace.jet_restrict (Nat.le_succ j) Subset.rfl _ _ len (subset_closure hz)]
      exact CKSpace.bound ..
  obtain ⟨w, e⟩ := max_entry (D v)
  exact (((send_m h.valid j).at_negl (n w)).congr
    ((h.cut w).mono fun q => (q v).symm)).norm.mono_norm e

end Slate.Script

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug
