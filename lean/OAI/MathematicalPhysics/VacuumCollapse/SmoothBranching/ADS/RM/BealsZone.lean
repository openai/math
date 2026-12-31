module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsBealsAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSymbolAlgebraAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsRoughAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSymbolDomain
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsErgoMatcalc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Auction.Price
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrame
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Beals, part 1: algebra and plane waves

First part of the proof of the `BealsAPI` contract (smooth calculus
for ADS XLocal).

Our version of the commutator criterion works uniformly in the cylinder
period. Recall the hypothesis `Touches` (all Sobolev shifts of iterated
commutators with frame derivatives, sphere coordinates and clock
modes). We prove the algebra for these tests and begin the crucial
implication:

* test bounds on T ⇒ symbol bounds on the exact response
  (local probing of T at arbitrary chart frequencies).

Here we prove the sharp pointwise estimate `rsp_bound`, working on the
cylinder. The key to it is a recurrence differentiating responses:
the differentiated phases come with **differences** of coefficients;
commute these in, gaining a test and recovering the apparent order loss
(`d_form`). This recurrence will also be used for the full mixed jet
bounds.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix Matcalc

open Micro Ultra
open scoped Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open Filter
open scoped Topology

variable {I J K : Type} {b c : Budget} {A B : Hy ℝ} {m n : ℝ}

-- We keep a uniform set of low-level assumptions for internal lemmas
-- used to implement the contract.

set_option linter.unusedSectionVars false

variable [BaseAPI] [RoughAPI] [LocalGeoAPI] [LocalSobAPI]
  [SymbolAlg] [TorAPI]
variable [Fintype I] [Fintype J] [Fintype K]

/-! ## Algebra for the finite touch alphabet -/

namespace Touch

theorem steps_concatB (l : List Touch) (u : Touch) :
    steps (l ++ [u]) = steps l + u.gain := by simp [steps]

variable [Period]

theorem test_concatB (l : List Touch) (u : Touch) (T : COp I J) :
    test (l ++ [u]) T = test l (u.ad T) := by
  induction l <;> simp_all

theorem test_addB (l : List Touch) (T U : COp I J) :
    test l (T + U) = test l T + test l U := by
  induction l with
  | nil => simp
  | cons u l ih =>
    simp only [test_cons, ih, ad]
    matcalc

theorem test_subB (l : List Touch) (T U : COp I J) :
    test l (T - U) = test l T - test l U :=
  eq_sub_of_add_eq (by rw [← test_addB, sub_add_cancel])

end Touch

section
variable [HPeriod] {T U : Hy (COp I J)}

theorem Touch.readyB (u : Touch) : Ready Full Full (u.op (I := I)) := by
  cases u with
  | frame i => exact (Smooth.frameOp (b := .base) i).ready
  | coord i => exact (coeff_coord (b := .base) i).ofReal.smooth_scalarOp.ready
  | clock f => exact (coeff_clockFn (b := .base) f).smooth_scalarOp.ready

namespace Touches

theorem shiftB (h : Touches b A m T) : Shift b A m .F .F T := by
  simpa [Touch.steps] using h []

theorem readyB (h : Touches b A m T) : Ready Full Full T :=
  h.shiftB.ready

theorem adB (h : Touches b A m T) (u : Touch) :
    Touches b A (m - u.gain) (u.ad T) := fun l => by
  rw [show m - u.gain - Touch.steps l = m - (Touch.steps l + u.gain) by ring]
  simpa only [Touch.steps_concatB, Touch.test_concatB] using h (l ++ [u])

theorem mono_budgetB (h : Touches b A m T) (hb : b ≤ c) : Touches c A m T :=
  fun l => (h l).mono_budget hb

theorem subB (h : Touches b A m T) (g : Touches b A m U) : Touches b A m (T - U) :=
  fun l => by simpa only [Touch.test_subB] using (h l).sub (g l)

theorem orderB (h : Touches b A m T) (hm : m ≤ n) : Touches b A n T :=
  fun l => (h l).order (by linarith)

theorem mulB {S : Hy (COp J K)} (g : Touches b A m S) (h : Touches b B n T) :
    Touches b (A * B) (m + n) (S ⊚ T) := by
  intro l
  induction l using List.reverseRecOn generalizing m n (@S) (@T) with
  | nil => simpa [Touch.steps] using g.shiftB.mul h.shiftB
  | append_singleton l u ih =>
    simp only [Touch.test_concatB, Touch.steps_concatB]
    have hh : Ev (u.ad (S ⊚ T) = u.ad S ⊚ T + S ⊚ u.ad T) := by
      unfold Touch.ad
      matcalc using [h.readyB, g.readyB, u.readyB (I := I), u.readyB (I := J), u.readyB (I := K)]
    refine Shift.congr (.add ((ih (g.adB u) h).order ?_) ((ih g (h.adB u)).order ?_)) ?_
    · linarith
    · linarith
    · filter_upwards [hh] with _ he; rw [he, Touch.test_addB]

end Touches

theorem Smooth.touch_adB (h : Smooth b A m T) (u : Touch) :
    Smooth b A (m - u.gain) (u.ad T) := by
  cases u with
  | clock f => exact h.ad (g := .clock f) trivial
  | coord i =>
    simpa [Touch.ad, Touch.gain, Touch.op] using h.comm_scalarOp (coeff_coord i).ofReal
  | frame i =>
    simpa [Touch.ad, Touch.gain, Touch.op, diffOp_frameV] using h.comm_diffOp (coeff_frameV i)

theorem Smooth.touchesB (h : Smooth b A m T) : Touches b A m T := by
  intro l
  induction l using List.reverseRecOn generalizing m (@T) with
  | nil => simpa [Touch.steps] using h.shift
  | append_singleton l u ih =>
    simp only [Touch.test_concatB, Touch.steps_concatB]
    exact (ih (h.touch_adB u)).order (by linarith)

end

/-! ## Plane waves -/

namespace Beals
open scoped Ultra.Auction

open scoped ContDiff

section
variable [HPeriod] {d : Hy (V 4 → ℝ)}

theorem cm_plane (hd : Bump b A d) (s : Hy Patch) (ξ : Hy (V 4)) (v : Hy (I → ℂ)) (k : ℕ) :
    Ev (Cm ESU k (s.pushFn d (fun x => plusExp ξ x • v))) := by
  filter_upwards [hd.inCube, hd.cd k] with _ hs hd
  apply s.cm_pushFn hs (by exact_mod_cast le_top (a:= (k:ℕ∞))) hd
  intro x _
  unfold plusExp dotProduct
  change ContDiffAt ℝ _ (fun x => Complex.exp (Complex.I *
    Complex.ofRealCLM (∑ i, ξ i * x i)) • v) x
  fun_prop

theorem full_plane (hd : Bump b A d) (s : Hy Patch) (ξ : Hy (V 4)) (v : Hy (I → ℂ)) :
    Full (s.plane d ξ v) :=
  Full.of_coeff (.of_forall (s.per_pushFn d _)) (cm_plane hd s ξ v)

theorem fn_plane (hd : Bump b A d) (s : Hy Patch) (ξ : Hy (V 4)) (v : Hy (I → ℂ)) :
    Ev (toFn (s.plane d ξ v) = s.pushFn d (fun x => plusExp ξ x • v)) := by
  filter_upwards [cm_plane hd s ξ v 1] with _ h
  exact toFn_coeff (s.per_pushFn _ _) h.continuous

end

/-! ## The chart zone

We'll work with chart coordinates extended smoothly as a function X
on the cylinder. On a closed zone these agree with the coordinates,
and there we have division formulas for differences of X, and for
differences of its frame derivative.
-/

variable [HPeriod]

theorem cap {r : ℝ} (hr : r < 25 / 64) :
    ∃ d : V 4 → ℝ, Bump .base 1 d ∧ ∀ x, ‖x‖ ≤ r → d x = 1 := by
  obtain ⟨R, h, hR⟩ := exists_between hr
  obtain ⟨d, hc, hd, hs⟩ := exists_cube_cap (n := 4) h
  exact ⟨d, Bump.of_standard _ hc hR (fun x hx => hs x hx.le), hd⟩

/-- Patch with two radii, region of interest r, outer R. -/
structure Zone where
  s : Hy Patch
  r : ℝ
  R : ℝ
  lt : r < R
  small : R < 25 / 64
  e : V 4 → ℝ
  bump : Bump .base 1 e
  good : ∀ x, ‖x‖ ≤ R → e x = 1

namespace Zone

theorem exists_zone (s : Hy Patch) {r : ℝ} (hr : r < 25 / 64) :
    ∃ z : Zone, (@z.s) = (@s) ∧ z.r = r := by
  obtain ⟨R, h, hR⟩ := exists_between hr
  obtain ⟨d, hb, hd⟩ := cap hR
  exact ⟨⟨s, r, R, h, hR, d, hb, hd⟩, rfl, rfl⟩

variable (z : Zone)

def region [UIdx] (p : ESU) := z.s.valid p ∧ ‖z.s.focus p‖ ≤ z.r

theorem widen {x} (hx : ‖(x : V 4)‖ ≤ z.r) : ‖x‖ ≤ 25 / 64 :=
  hx.trans (z.lt.trans z.small).le

theorem not_region [UIdx] {p} (hp : ¬ z.region p) : ∀ᶠ q in 𝓝 p, ¬ z.region q := by
  by_cases h : z.s.valid p ∧ ‖z.s.focus p‖ ≤ 25 / 64
  · have hc : ContinuousAt z.s.focus p := (z.s.cdAt_focus h.1 h.2).continuousAt
    have h' : z.r < ‖z.s.focus p‖ := lt_of_not_ge fun a => hp ⟨h.1, a⟩
    filter_upwards [hc.norm.eventually (lt_mem_nhds h')] with q hq using fun a => hq.not_ge a.2
  · filter_upwards [z.s.not_mem_cube h] with q hq using fun a => hq ⟨a.1, z.widen a.2⟩

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def extend [UIdx] (f : V 4 → E) : ESU → E :=
  z.s.pushFn z.e (fun x => z.s.half x • f x)

theorem extend_coeff {f : Hy (V 4 → E)}
    (hf : ∀ x : Hy (V 4), Ev (‖x‖ ≤ 25 / 64) → AllJetAt b 1 f x) :
    Coeff b 1 (z.extend f) := by
  simpa [extend] using (z.bump.mono_budget b.base_le).coeff_pushFn z.s
    (fun x hx => (Patch.jet_half z.s b hx).smul (hf x hx))

theorem extend_eq' [UIdx] (f : V 4 → E) {p} (hp : z.s.valid p)
    (hr : ‖z.s.focus p‖ ≤ z.R) : z.extend f p = f (z.s.focus p) := by
  simp [extend, Patch.pushFn, hp, z.good _ hr, smul_smul, (z.s.half_pos _).ne']

theorem extend_eq [UIdx] (f : V 4 → E) {p} (hp : z.region p) :
    z.extend f p = f (z.s.focus p) :=
  z.extend_eq' f hp.1 (hp.2.trans z.lt.le)

end

def X [UIdx] : ESU → V 4 := z.extend id

theorem coeff_X (b : Budget) : Coeff b 1 z.X :=
  z.extend_coeff fun _ h => AllJetAt.id (by aprice [h])

theorem X_eq [UIdx] {p} (hp : z.region p) : z.X p = z.s.focus p :=
  z.extend_eq id hp

theorem X_pt [UIdx] {x : V 4} (hx : ‖x‖ ≤ z.R) : z.X (z.s.pt x) = x := by
  have e := z.s.focus_pt (hx.trans z.small.le)
  rw [X, z.extend_eq' _ (z.s.valid_pt x) (by rwa [e]), e]; rfl

theorem move_pt [UIdx] {E : Type} {f : ESU → E} (hf : Per f) {p} (hp : z.s.valid p) :
    f (z.s.pt (z.s.focus p)) = f p := by
  rw [← hf.wrap, cdist_zero_iff.mp (z.s.pt_focus hp), hf.wrap]

def DX [UIdx] (i j : Fin 4) : ESU → ℝ := Ederiv i (fun p => z.X p j)

theorem DX_eq (i j : Fin 4) :
    Ev (∀ p, z.region p → z.DX i j p = z.s.freq (z.s.focus p) i j) := by
  have g := (z.coeff_X .base).apply j
  filter_upwards [g.cm 1, (g.ederiv i).per] with _ g gp p hp
  have h : (fun y => z.X (z.s.pt y) j) =ᶠ[𝓝 (z.s.focus p)] fun y => y j := by
    filter_upwards [continuous_norm.continuousAt.eventually
      (gt_mem_nhds (hp.2.trans_lt z.lt))] with y hy
    rw [z.X_pt hy.le]
  rw [DX, ← z.move_pt gp hp.1, z.s.deriv_pt (by simpa using g _), h.fderiv_eq]
  simp [fderiv_apply, Pi.single_apply]

end Zone

/-- Coordinates: the scalar letters of the test alphabet. -/
inductive Axis
 | coord (i : Fin 4)
 | clock (forward : Bool)

def Axis.fn : Axis → [UIdx] → ESU → ℂ
 | .coord i => fun p => p.2.val i
 | .clock f => clockFn f

def Axis.touch : Axis → Touch
 | .coord i => .coord i
 | .clock f => .clock f

theorem Axis.op (a : Axis) [UIdx] :
    a.touch.op (I := I) = scalarOp a.fn := by cases a <;> rfl

theorem Axis.gain (a : Axis) : a.touch.gain = 1 := by cases a <;> rfl

theorem Axis.coeff (a : Axis) : ∃ A : Hy ℝ, Coeff .base A a.fn := by
  cases a with
  | coord i => exact ⟨_, (coeff_coord i).ofReal⟩
  | clock f => exact ⟨_, coeff_clockFn f⟩

namespace Zone

variable (z : Zone)

/-- Write f(x)−f(y) through coordinate differences with separated coefficients,
possibly for restricted x (with y arbitrary within the zone). -/
def Separates (f : Hy (ESU → ℝ)) (P : Hy (ESU → Prop)) : Prop :=
  ∃ (n : ℕ) (u v : Hy (Fin n → ESU → ℂ)) (a : Fin n → Axis),
    (∀ i, Coeff .base 1 (u i) ∧ Coeff .base 1 (v i)) ∧
    Ev (∀ x y, P x → z.region x → z.region y →
      (f x : ℂ) - f y = ∑ i, (u i x * v i y) * ((a i).fn x - (a i).fn y))

theorem std_sp : ∃ s : SPatch, Ev (z.s.sp = s) := by
  have h : Ev (z.s.sp = ⟨false⟩ ∨ z.s.sp = ⟨true⟩) :=
    by apply Ev.of_forall; intro i; obtain ⟨_|_⟩ := z.s.sp <;> simp
  rcases ev_or.mp h with g | g <;> exact ⟨_, g⟩

theorem focus_sp [UIdx] {x} (hx : z.region x) :
    z.s.sp.pt (space (z.s.focus x)) = x.2 := by
  exact z.move_pt (f := fun p => p.2) (fun _ => rfl) hx.1

variable {f : Hy (ESU → ℝ)} {P : Hy (ESU → Prop)}

theorem separates_sp {g : V 3 → ℝ} {s} (hs : Ev (z.s.sp = s)) (hg : s.Separates g)
    (hf : Ev (∀ p, z.region p → f p = g (space (z.s.focus p)))) :
    z.Separates f P := by
  obtain ⟨n, u, v, a, huv, eq⟩ := hg
  have aux {h : V 3 → ℝ} (ch : ContDiff ℝ ∞ h) :
      Coeff .base 1 (fun p => (z.extend (E := ℝ) (fun x => h (space x)) p : ℂ)) := by
    refine Coeff.ofReal (z.extend_coeff fun x hx => AllJetAt.of_compact
      (isCompact_closedBall 0 (25 / 64)) ?_ (by simpa [Metric.mem_closedBall] using hx))
    have g : ContDiff ℝ ∞ (space : V 4 → V 3) := by unfold space; fun_prop
    exact fun _ _ => (ch.comp g).contDiffAt
  refine ⟨n, fun i p => z.extend (E := ℝ) (fun x => u i (space x)) p,
    fun i p => z.extend (E := ℝ) (fun x => v i (space x)) p,
    fun i => .coord (a i), fun i => ⟨aux (huv i).1, aux (huv i).2⟩, ?_⟩
  filter_upwards [hf, hs] with _ hf hs x y _ hx hy
  rw [hf _ hx, hf _ hy, ← Complex.ofReal_sub, eq, ← hs,
    z.focus_sp hx, z.focus_sp hy]
  simp [Axis.fn, z.extend_eq _ hx, z.extend_eq _ hy]

theorem separates_const (c : ℝ) (hf : Ev (∀ p, z.region p → f p = c)) :
    z.Separates f P := by
  refine ⟨0, 0, 0, Fin.elim0, fun i => Fin.elim0 i, ?_⟩
  filter_upwards [hf] with _ hf x y _ hx hy using by simp [hf x hx, hf y hy]

theorem separates_DX (i j : Fin 4) : z.Separates (z.DX i j) (fun _ => True) := by
  obtain ⟨s, hs⟩ := z.std_sp
  have h := z.DX_eq i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact z.separates_const (8⁻¹) h
  · exact z.separates_const 0 (by simpa [Patch.freq, Patch.block, vecT_succ] using h)
  · exact z.separates_const 0 (by simpa [Patch.freq, Patch.block, vecT_succ] using h)
  · rename_i i j
    refine z.separates_sp hs (s.freq_diff i j) ?_
    filter_upwards [h, hs] with _ h hs p hp
    rw [h p hp, ← hs]
    simp [Patch.freq, Patch.block, vecT_succ]

end Zone

/-! ### The clock divided difference

Here we only separate for fixed x.
-/

def tail1 : ℂ → ℂ := dslope Complex.exp 0

def tail2 : ℂ → ℂ := dslope tail1 0

theorem entire_dslope {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Differentiable ℂ (dslope f 0) := by
  rwa [← differentiableOn_univ, Complex.differentiableOn_dslope univ_mem, differentiableOn_univ]

theorem entire_tail1 : Differentiable ℂ tail1 :=
  entire_dslope Complex.differentiable_exp

theorem cd_tail1 : ContDiff ℝ ∞ tail1 := entire_tail1.contDiff.restrict_scalars ℝ

theorem cd_tail2 : ContDiff ℝ ∞ tail2 :=
  (entire_dslope entire_tail1).contDiff.restrict_scalars ℝ

theorem tail1_zero : tail1 0 = 1 := by simp [tail1, dslope_same]

theorem exp_tail1 (z : ℂ) : Complex.exp z = 1 + z * tail1 z := by
  have h := sub_smul_dslope Complex.exp 0 z
  rw [sub_zero, smul_eq_mul, Complex.exp_zero] at h
  rw [tail1, h]; ring

theorem exp_tail2 (z : ℂ) : Complex.exp z = 1 + z + z ^ 2 * tail2 z := by
  have h := sub_smul_dslope tail1 0 z
  rw [sub_zero, smul_eq_mul, tail1_zero] at h
  rw [exp_tail1, tail2, sq, mul_assoc, h]
  ring

theorem tail1_ne {z : ℂ} (h : ‖z‖ ≤ 25 / 4) : tail1 z ≠ 0 := by
  intro e
  have ee : Complex.exp z = 1 := by rw [exp_tail1, e, mul_zero, add_zero]
  obtain ⟨n, hz⟩ := Complex.exp_eq_one_iff.mp ee
  by_cases hn : n = 0
  · simp [hz, hn, tail1_zero] at e
  have hn' : (1:ℝ) ≤ |(n:ℝ)| := by exact_mod_cast Int.one_le_abs hn
  rw [hz] at h
  simp [abs_of_pos Real.pi_pos] at h
  nlinarith [Real.pi_gt_d2]

def turn [UIdx] (x y : ℝ) : ℂ :=
  8 * Complex.I * (y - x) * (Period.rad:ℂ)⁻¹

theorem bound_turn [UIdx] {x y : ℝ} (hx : ‖x‖ ≤ 25 / 64) (hy : ‖y‖ ≤ 25 / 64) :
    ‖turn x y‖ ≤ 25 / 4 := by
  calc
    ‖turn x y‖ = 8*‖y - x‖ * Period.rad⁻¹ := by
      rw [turn, ← Complex.ofReal_sub]
      simp [-Complex.ofReal_sub, abs_of_pos Period.rad_pos]
    _ ≤ 8 * (25 / 64 + 25 / 64) * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans (add_le_add hy hx))
        (by norm_num)) (inv_le_one_of_one_le₀ Period.valid)
        (inv_nonneg.mpr Period.rad_pos.le) (by norm_num)
    _ = _ := by norm_num

def clockDen [UIdx] (x : ℝ) (y : V 4) : ℂ :=
  (tail1 (turn x (y 0)))⁻¹

theorem den_jet {x : Hy ℝ} (hx : Ev (‖x‖ ≤ 25 / 64))
    (y : Hy (V 4)) (hy : Ev (‖y‖ ≤ 25 / 64)) :
    AllJetAt .base 1 (clockDen x) y := by
  have h : AllJetAt .base 1 (fun v : V 4 => turn x (v 0)) y := by
    have hy0 : AllJetAt .base 1 (fun v : V 4 => (v 0 : ℂ)) y :=
      ((AllJetAt.id (by aprice [hy])).apply 0).map Complex.ofRealCLM
    have h1 : AllJetAt .base 1 (fun _ => (8 * Complex.I)) y :=
      AllJetAt.const (by aprice [])
    have h2 : AllJetAt .base 1 (fun _ => (Period.rad:ℂ)⁻¹) y :=
      AllJetAt.const (by simp; aprice [show Ev (1 ≤ Period.rad) from .of_forall Period.valid])
    have hx' : AllJetAt .base 1 (fun _ => (x:ℂ)) y := AllJetAt.const (by simp; aprice [hx])
    simpa [turn] using (h1.mul (hy0.sub hx')).mul h2
  refine h.comp_left (g := fun z => (tail1 z)⁻¹) (AllJetAt.of_compact
    (isCompact_closedBall 0 (25 / 4)) ?_ ?_)
  · exact fun z hz => cd_tail1.contDiffAt.inv (tail1_ne (by simpa [Metric.mem_closedBall] using hz))
  · filter_upwards [hx, hy] with _ hx hy
    simpa [Metric.mem_closedBall] using bound_turn hx ((norm_le_pi_norm y 0).trans hy)

def clockPrem [UIdx] (s : Patch) (x : ℝ) : ℂ :=
  (8 * Complex.I * tchar 1 (s.t + 8 * x))⁻¹

theorem clock_diff [UIdx] (s : Patch) {x y : V 4} (hx : ‖x‖ ≤ 25 / 64) (hy : ‖y‖ ≤ 25 / 64) :
    (x 0 : ℂ) - y 0 = clockPrem s (x 0) * clockDen (x 0) y *
      (clockFn true (s.pt x) - clockFn true (s.pt y)) := by
  have hn := tail1_ne (bound_turn ((norm_le_pi_norm x 0).trans hx) ((norm_le_pi_norm y 0).trans hy))
  have h : tchar 1 (s.t + 8 * y 0) =
      tchar 1 (s.t + 8 * x 0) * Complex.exp (turn (x 0) (y 0)) := by
    unfold tchar tau turn
    push_cast
    rw [← Complex.exp_add]
    congr 1; ring
  have ht : tchar 1 (s.t + 8 * x 0) ≠ 0 := Complex.exp_ne_zero _
  have hr : (Period.rad:ℂ) ≠ 0 := by exact_mod_cast Period.rad_pos.ne'
  simp only [clockPrem, clockDen, clockFn, Patch.pt, ↓reduceIte]
  rw [h, exp_tail1 (turn (x 0) (y 0))]
  generalize tail1 (turn (x 0) (y 0)) = a at *
  unfold turn
  field_simp
  ring

theorem Zone.separates_X (z : Zone) (j : Fin 4) {p : Hy ESU} (hp : Ev (z.region p)) :
    z.Separates (fun q => z.X q j) (fun q => q = p) := by
  cases j using Fin.cases with
  | succ j =>
    obtain ⟨s, hs⟩ := z.std_sp
    refine z.separates_sp hs (s.coord_diff j) (.of_forall ?_)
    intro _ q h
    rw [z.X_eq h]; rfl
  | zero =>
    refine ⟨1, fun _ _ => clockPrem z.s (z.s.focus p 0),
      fun _ => z.extend (clockDen (z.s.focus p 0)), fun _ => .clock true, ?_, ?_⟩
    · intro i
      refine ⟨Coeff.const ?_, z.extend_coeff (den_jet (?_))⟩
      · simp [clockPrem]
        aprice []
      · exact hp.mono fun h => (norm_le_pi_norm _ 0).trans (z.widen h.2)
    · filter_upwards [(coeff_clockFn (b := .base) true).per] with _ hc x y he hx hy
      subst x
      rw [z.X_eq hx, z.X_eq hy, Fin.sum_univ_one, z.extend_eq _ hy]
      unfold Axis.fn
      simpa [z.move_pt hc hx.1, z.move_pt hc hy.1] using
        clock_diff z.s (z.widen hx.2) (z.widen hy.2)

/-! ## Working in physical space

For convenience use the total linear action extended to physical
functions. It agrees with matrix action on smooth fields.
-/

def act [UIdx] (T : COp I J) :
    (ESU → Arr I) →ₗ[ℂ] (ESU → Arr J) :=
  toFn ∘ₗ T.run ∘ₗ coeff

theorem act_apply [UIdx] (T : COp I J) (f : ESU → Arr I) :
    act T f = toFn (T (coeff f)) := rfl

theorem act_sub [UIdx] (T U : COp I J) (f) :
    act (T - U) f = act T f - act U f := by
  rw [act_apply, act_apply, act_apply, MatOp.sub_ap, map_sub]

/-- Smooth fields, in physical space. -/
structure Regular {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Hy (ESU → E)) : Prop where
  per : Ev (Per f)
  cm (k : ℕ) : Ev (Cm ESU k f)

namespace Regular

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Hy (ESU → E)}

theorem cont (h : Regular f) : Ev (Continuous f) := (h.cm 0).mono fun g => g.continuous

theorem cm_one (h : Regular f) : Ev (Cm ESU 1 f) := by simpa using h.cm 1

theorem of_coeff (h : Coeff b A f) : Regular f := ⟨h.per, h.cm⟩

theorem const (x : Hy E) : Regular (fun _ => x) :=
  ⟨.of_forall fun _ => rfl, fun _ => .of_forall cm_const⟩

theorem smul [Module ℂ E] [IsBoundedSMul ℂ E] [IsScalarTower ℝ ℂ E] {g : Hy (ESU → ℂ)}
    (hg : Regular g) (h : Regular f) : Regular (fun p => g p • f p) where
  per := by
    filter_upwards [hg.per, h.per] with _ hg h p
    simp only [hg p, h p]
  cm k := by
    filter_upwards [hg.cm k, h.cm k] with _ hg h using hg.smul h

end

theorem to_fn {u : Hy (CField I)} (h : Full u) : Regular (toFn u) :=
  ⟨h.rep.mono fun g => g.per, h.cm⟩

variable {f : Hy (ESU → Arr I)} {T : Hy (COp I J)}

theorem full (h : Regular f) : Full (coeff f) := Full.of_coeff h.per h.cm

theorem rep (h : Regular f) : Ev (CRep (coeff f) f) := by
  filter_upwards [h.per, h.cont] with _ hp hc using CRep.of_continuous hp hc

theorem fn (h : Regular f) : Ev (toFn (coeff f) = f) := by
  filter_upwards [h.per, h.cont] with _ hp hc using toFn_coeff hp hc

theorem acted (h : Regular f) (t : Ready Full Full T) : Regular (act T f) :=
  to_fn (t.ap h.full)

theorem coeff_act (h : Regular f) (t : Ready Full Full T) :
    Ev (coeff (act T f) = T (coeff f)) := by
  filter_upwards [(t.ap h.full).l2] with _ g using coeff_toFn g

theorem act_mul (h : Regular f) {S : Hy (COp J K)}
    (s : Ready Full Full S) (t : Ready Full Full T) :
    Ev (act (S ⊚ T) f = act S (act T f)) := by
  filter_upwards [h.coeff_act t, s.mul_ap t h.full] with _ e g
  rw [act_apply, act_apply, e, g]

theorem frame (h : Regular f) (i : Fin 4) : Ev (act (frameOp i) f = Ederiv i f) := by
  filter_upwards [h.full 4, h.fn] with _ g e
  rw [act_apply, ← Ederiv_toFn g, e]

theorem act_scalar (h : Regular f) {g : Hy (ESU → ℂ)} (hg : Regular g) :
    Ev (act (scalarOp g) f = fun p => g p • f p) := by
  filter_upwards [hg.cont, h.cont, (hg.smul h).fn] with _ cg cf he
  rw [act_apply, scalarOp_coeff (memLp_cylVol cg) (memLp_cylVol cf), he]

theorem d_act (h : Regular f) (t : Ready Full Full T) (i : Fin 4) :
    Ev (Ederiv i (act T f) = act ((Touch.frame i).ad T) f + act T (Ederiv i f)) := by
  filter_upwards [(h.acted t).frame i, h.frame i, h.act_mul ((Touch.frame i).readyB) t,
    h.act_mul t ((Touch.frame i).readyB)] with _ a d e g
  rw [Touch.ad, act_sub, e, g, Touch.op, a, Touch.op, d, sub_add_cancel]

theorem axis_ad (h : Regular f) (t : Ready Full Full T) (a : Axis) :
    Ev (act (a.touch.ad T) f =
      (fun p => a.fn p • act T f p) - act T (fun p => a.fn p • f p)) := by
  obtain ⟨_, ha⟩ := a.coeff
  have g := Regular.of_coeff ha
  filter_upwards [(h.acted t).act_scalar g, h.act_scalar g, h.act_mul a.touch.readyB t,
    h.act_mul t a.touch.readyB] with _ e d e' g'
  rw [Touch.ad, act_sub, e', g', a.op, e, a.op, d]

end Regular

/-! ## Extended phase and waves -/

theorem phase_norm (ξ x : V 4) : ‖plusExp ξ x‖ = 1 := by simp [plusExp]

theorem phase_add (ξ η x : V 4) :
    plusExp (ξ + η) x = plusExp ξ x * plusExp η x := by
  rw [plusExp, plusExp, plusExp, add_dotProduct, Complex.ofReal_add, mul_add, Complex.exp_add]

theorem phase_sub (ξ x y : V 4) :
    plusExp ξ (y - x) = conj (plusExp ξ x) * plusExp ξ y := by
  rw [plusExp, plusExp, plusExp, dotProduct_sub, ← Complex.exp_conj, ← Complex.exp_add]
  simp; ring_nf

theorem phase_freq (k : Λ 4) (x : V 4) : plusExp (freq k) x = osc k x := by
  rw [plusExp, osc, cis]

theorem cd_phase : ContDiff ℝ ∞ (fun z : PS 4 => plusExp z.1 z.2) := by
  unfold plusExp dotProduct
  change ContDiff ℝ ∞ (fun z : PS 4 => Complex.exp (Complex.I *
    Complex.ofRealCLM (∑ i, z.1 i * z.2 i)))
  fun_prop

theorem limited_jet {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (cf : ContDiff ℝ ∞ f)
    {x : Hy E} (hx : ‖x‖ ≲ 1) : AllJetAt b 1 f x := by
  obtain ⟨r, hr⟩ := hx
  exact AllJetAt.of_compact (isCompact_closedBall 0 r) (fun _ _ => cf.contDiffAt)
    (by simpa [Metric.mem_closedBall] using hr.2)

theorem coeff_smooth {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (cf : ContDiff ℝ ∞ f)
    {g : Hy (ESU → E)} (h : Coeff .base 1 g) :
    Coeff .base 1 (fun p => f (g p)) :=
  h.postcomp fun p => limited_jet cf (by aprice [h.val p])

namespace Zone

variable (z : Zone)

def phase [UIdx] (ξ : V 4) (p : ESU) := plusExp ξ (z.X p)

theorem coeff_phase {ξ : Hy (V 4)} (h : ‖ξ‖ ≲[.base] 1) :
    Coeff .base 1 (z.phase ξ) :=
  coeff_smooth cd_phase ((Coeff.const h).prodMk (z.coeff_X .base))

theorem regular_phase (ξ : Hy (V 4)) : Regular (z.phase ξ) where
  per := by
    filter_upwards [(z.coeff_X .base).per] with _ g p
    simp only [phase, g p]
  cm k := by
    filter_upwards [(z.coeff_X .base).cm k] with _ g
    have h := cd_phase.of_le (show (k:ℕ∞ω) ≤ ∞ by exact_mod_cast le_top (a := (k:ℕ∞)))
    exact ((cm_const (y := ξ)).prodMk g).postcomp h

/-- Smooth amplitude supported in the zone. -/
structure Lit (b : Budget) (d : Hy (ESU → ℂ)) : Prop where
  (coeff : Coeff b 1 d) (supp : Ev (∀ p, ¬ z.region p → d p = 0))

def wave [UIdx] (d : ESU → ℂ) (ξ : V 4) (i : I) (p : ESU) : Arr I :=
  (d p * z.phase ξ p) • unit i

variable {z} {d : Hy (ESU → ℂ)}

theorem Lit.regular (h : z.Lit b d) : Regular d := Regular.of_coeff h.coeff

theorem Lit.regular_wave (h : z.Lit b d) (ξ : Hy (V 4)) (i : I) :
    Regular (z.wave d ξ i) :=
  (h.regular.smul (z.regular_phase ξ)).smul (.const (unit i))

theorem Lit.mul (h : z.Lit b d) {g : Hy (ESU → ℂ)} (hg : Coeff b 1 g) :
    z.Lit b (d * g) := by
  refine ⟨?_, ?_⟩
  · simpa [Pi.mul_def] using h.coeff.mul hg
  · filter_upwards [h.supp] with _ hs p hp using by simp [hs p hp]

theorem Lit.deriv (h : z.Lit b d) (i : Fin 4) : z.Lit b (Ederiv i d) := by
  refine ⟨h.coeff.ederiv i, ?_⟩
  filter_upwards [h.supp] with _ hs p hp
  have e : d =ᶠ[𝓝 p] (fun _ => (0 : ℂ)) :=
    (z.not_region hp).mono fun q hq => hs q hq
  rw [Ederiv, frD_congr _ _ e, frD_const]

theorem close_lattice (ξ : V 4) : ∃ k, ‖ξ - freq k‖ ≤ Real.pi := by
  obtain ⟨k, h⟩ := exists_norm_add_grid_le ((2 * Real.pi)⁻¹ • ξ)
  refine ⟨-k, ?_⟩
  rw [freq_neg, freq_grid, sub_neg_eq_add]
  have g := mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * Real.pi by positivity)
  rw [← norm_smul_of_nonneg (by positivity : 0 ≤ 2 * Real.pi), smul_add,
    smul_smul, mul_inv_cancel₀ (by positivity), one_smul] at g
  exact g.trans (by linarith)

theorem pack_wave (k : Hy (Λ 4)) (s : Hy Patch)
    {e : Hy (V 4 → ℝ)} (he : Bump b 1 e) (i : I) (m : ℝ) :
    OBall b (full m) (s.plane e (freq k) (unit i)) (brk (freq k) ^ m) := by
  have h : OBall b (vsob m) (unit (k, i)) (brk (freq k) ^ m) := by
    exact ⟨brk (freq k) ^ m, .of_forall (ball_unit _ _), by aprice []⟩
  have g := (Patch.omb_push s he m).ap h
  simp only [one_mul] at g
  refine g.congr ?_
  filter_upwards [he.cubeCut] with _ he
  have a := s.rep_push he (TorRep.rep_unit (k, i))
  simp only [Patch.plane, phase_freq]
  exact a.coeff_eq.symm

theorem brk_shift (ξ η : Hy (V 4)) (h : ‖ξ - η‖ ≲[.base] 1) :
    brk ξ ≐ brk η := by
  have a : Ev (|brk ξ - brk η| ≤ Fintype.card (Fin 4)*‖ξ - η‖ ∧
      1 ≤ brk ξ ∧ 1 ≤ brk η) := .of_forall ⟨abs_brk_sub_le .., one_le_brk _, one_le_brk _⟩
  aprice [a, h]

/-- Sobolev bound (for all exponents, including negative).
Write as an implanted torus mode times a smooth coefficient. -/
theorem Lit.sob_wave (hd : z.Lit b d) (ξ : Hy (V 4)) (i : I) (m : ℝ) :
    OBall b (full m) (RM.coeff (z.wave d ξ i)) (brk ξ ^ m) := by
  obtain ⟨k, hk⟩ := ev_exists.mp (.of_forall (close_lattice ξ))
  have hnear : ‖ξ - freq k‖ ≲[.base] 1 := by aprice [hk]
  have he := z.bump.mono_budget b.base_le
  let g : Hy (ESU → ℂ) := fun p =>
    d p * z.phase (ξ - freq k) p * z.extend z.s.half p
  have hg : Coeff b 1 g := by
    simpa [g] using
      (hd.coeff.mul ((z.coeff_phase hnear).mono_budget b.base_le)).mul
        (z.extend_coeff (fun x hx => Patch.jet_half z.s b hx)).ofReal
  have h := (hg.shift_scalarOp.omb (show m + 0 ≤ m by linarith)).ap
    (pack_wave k z.s he i m)
  refine (h.trans_base ?_).congr ?_
  · aprice [brk_shift ξ (freq k) hnear,
      show Ev (1 ≤ brk ξ ∧ 1 ≤ brk (freq k)) from .of_forall ⟨one_le_brk _, one_le_brk _⟩]
  · filter_upwards [hd.supp, hg.cont, cm_plane he z.s (freq k) (unit i) 0] with _ hs hg hc
    rw [Patch.plane, scalarOp_coeff (memLp_cylVol hg) (memLp_cylVol hc.continuous)]
    congr 1
    ext p j
    by_cases hp : z.region p
    · have a := phase_add (ξ - freq k) (freq k) (z.s.focus p)
      rw [sub_add_cancel] at a
      simp only [Patch.pushFn, ite_eq_left hp.1, z.good _ (hp.2.trans z.lt.le),
        wave, g, z.extend_eq _ hp, phase, z.X_eq hp, a, Pi.smul_apply,
        Complex.real_smul, smul_eq_mul]
      push_cast
      have : (z.s.half (z.s.focus p) : ℂ) ≠ 0 := by exact_mod_cast (z.s.half_pos _).ne'
      field_simp
    · simp [wave, g, hs p hp]

/-! ## Response algebra -/

section
variable (z) [UIdx]

/-- Cylinder response in zone z.
Dress the constant input `unit i` by amplitude d and phase;
apply T; dress again by amplitude e and opposite phase. -/
def rsp (T : COp I J) (e d : ESU → ℂ) (i : I) (ξ : V 4) (x : ESU) : Arr J :=
  (e x * z.phase (-ξ) x) • act T (z.wave d ξ i) x

def dispatch (T : COp I J) (i : I) (x : ESU) : (ESU → ℂ) →ₗ[ℂ] Arr J where
  toFun f := act T (fun y => f y • unit i) x
  map_add' f g := by simp [add_smul, ← Pi.add_def]
  map_smul' c f := by simp [mul_smul, ← Pi.smul_def]

def packet (e d : ESU → ℂ) (ξ : V 4) (x y : ESU) : ℂ :=
  plusExp ξ (z.X y - z.X x) * e x * d y

theorem phase_neg (ξ w : V 4) : plusExp (-ξ) w = conj (plusExp ξ w) := by
  rw [plusExp, plusExp, ← Complex.exp_conj]
  simp

theorem dispatch_R (T : COp I J) (e d : ESU → ℂ) (i : I) (ξ x) :
    z.rsp T e d i ξ x = dispatch T i x (z.packet e d ξ x) := by
  rw [rsp, ← Pi.smul_apply, ← map_smul]
  unfold dispatch
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  apply congrArg (fun w => act T w x)
  funext y
  rw [packet, phase_sub, Pi.smul_apply, wave, smul_smul, phase, phase, phase_neg]
  congr 1; ring

/-- Difference of responses, corresponding to the factor
f(x)−f(y), with x the output point, y input.
When f is an axis this gives the response for the corresponding
commutator. -/
def diff (T : COp I J) (e d : ESU → ℂ) (i : I) (f : ESU → ℂ) :=
  z.rsp T (e * f) d i - z.rsp T e (d * f) i

theorem dispatch_diff (T : COp I J) (e d : ESU → ℂ) (i : I) (f : ESU → ℂ) (ξ x) :
    z.diff T e d i f ξ x = dispatch T i x (fun y => z.packet e d ξ x y * (f x - f y)) := by
  rw [diff, Pi.sub_apply, Pi.sub_apply, dispatch_R, dispatch_R, ← map_sub]
  congr 1
  funext y
  simp only [packet, Pi.sub_apply, Pi.mul_apply]
  ring

end

variable {T : Hy (COp I J)} {e : Hy (ESU → ℂ)}

theorem diff_axis (ht : Touches b A m T) (e : Hy (ESU → ℂ)) (hd : z.Lit b d)
    (i : I) (a : Axis) :
    Ev (z.diff T e d i a.fn = z.rsp (a.touch.ad T) e d i) := by
  have h : Ev (∀ ξ, z.diff T e d i a.fn ξ = z.rsp (a.touch.ad T) e d i ξ) := by
    apply ev_forall.mpr
    intro ξ
    filter_upwards [(hd.regular_wave ξ i).axis_ad ht.readyB a] with _ ha
    funext x
    have eq : (fun p => a.fn p • z.wave d ξ i p) = z.wave (d * a.fn) ξ i := by
      funext p
      rw [wave, wave, Pi.mul_apply, smul_smul]
      congr 1; ring
    simp only [diff, Pi.sub_apply, rsp, ha, eq, Pi.mul_apply]
    module
  exact h.mono fun g => funext g

/-- Grammar for output of a differentiation step. -/
inductive Form (z : Zone) (b : Budget) (A : Hy ℝ) (i : I) :
    ℝ → Hy (V 4 → ESU → Arr J) → Prop
  | atom {T : Hy (COp I J)} {m : ℝ} {e d : Hy (ESU → ℂ)}
      (ht : Touches b A m T) (he : z.Lit b e) (hd : z.Lit b d) :
      Form z b (@A) i m (z.rsp T e d i)
  | zero {m : ℝ} : Form z b (@A) i m 0
  | add {m : ℝ} {F G : Hy (V 4 → ESU → Arr J)}
      (hf : Form z b (@A) i m F) (hg : Form z b (@A) i m G) :
      Form z b (@A) i m (F + G)
  | up {m : ℝ} {F : Hy (V 4 → ESU → Arr J)} (k : Fin 4)
      (hf : Form z b (@A) i (m - 1) F) :
      Form z b (@A) i m (fun ξ => (-Complex.I * ξ k) • F ξ)

theorem Form.sum {ι : Type} {s : Finset ι} {F : Hy (ι → V 4 → ESU → Arr J)} {i : I}
    (h : ∀ j, z.Form b A i m (F j)) : z.Form b A i m (∑ j ∈ s, F j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Form.zero
  | @insert j s hj ih => simpa [hj] using (h j).add ih

/-- A difference through a separable coefficient yields an expression
one order lower owing to commutation. -/
theorem separate_form (ht : Touches b A m T) (he : z.Lit b e) (hd : z.Lit b d) (i : I)
    {f : Hy (ESU → ℝ)} {P : Hy (ESU → Prop)} (hs : z.Separates f P) :
    ∃ F : Hy (V 4 → ESU → Arr J), z.Form b A i (m - 1) F ∧
      Ev (∀ ξ x, P x → z.diff T e d i (fun y => f y) ξ x = F ξ x) := by
  obtain ⟨n, u, v, a, h, eq⟩ := hs
  have hu := fun j => he.mul ((h j).1.mono_budget b.base_le)
  have hv := fun j => hd.mul ((h j).2.mono_budget b.base_le)
  refine ⟨∑ j, z.rsp ((a j).touch.ad T) (e * u j) (d * v j) i,
    .sum (fun j => .atom (by simpa [Axis.gain] using ht.adB (a j).touch) (hu j) (hv j)), ?_⟩
  have ea : Ev (∀ j, z.diff T (e * u j) (d * v j) i (a j).fn =
      z.rsp ((a j).touch.ad T) (e * u j) (d * v j) i) :=
    eventually_all.mpr fun j => diff_axis ht _ (hv j) i _
  filter_upwards [eq, ea, he.supp, hd.supp] with _ eq ea ge gd ξ x hx
  simp only [← ea, Finset.sum_apply, dispatch_diff, ← map_sum]
  congr 1
  funext y
  simp only [Finset.sum_apply, packet, Pi.mul_apply]
  by_cases hx' : z.region x
  · by_cases hy : z.region y
    · rw [eq x y hx hx' hy, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro _ _
      ring
    · simp [gd y hy]
  · simp [ge x hx']

theorem regular_rsp (ht : Touches b A m T) (he : z.Lit b e) (hd : z.Lit b d)
    (i : I) (ξ : Hy (V 4)) : Regular (z.rsp T e d i ξ) :=
  (he.regular.smul (z.regular_phase (-ξ))).smul ((hd.regular_wave ξ i).acted ht.readyB)

theorem d_phase (z : Zone) (k : Fin 4) (ξ : Hy (V 4)) :
    Ev (∀ x, Ederiv k (z.phase ξ) x =
      z.phase ξ x * ∑ j, (Complex.I * ξ j) * z.DX k j x) := by
  have hc : Ev (∀ j, Cm ESU 1 (fun p => z.X p j)) :=
    eventually_all.mpr fun j => (Regular.of_coeff ((z.coeff_X .base).apply j)).cm_one
  filter_upwards [hc] with _ hc x
  let g (t : ℝ) := Complex.exp (Complex.I * t)
  have gg (t) : HasDerivAt g (g t * Complex.I) t := by
    simpa [g] using ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I).cexp
  have h (j : Fin 4) : CmAt ESU 1 (fun p => ξ j * z.X p j) x :=
    ((cm_const (M := ESU) (k := 1) (y := ξ j) x).mul (hc j x))
  change frD _ _ k (fun p => g (∑ j, ξ j * z.X p j)) x = _
  rw [frD_postcomp _ (CmAt.sum (fun j _ => h j)) (gg _).differentiableAt,
      (gg _).hasFDerivAt.fderiv, frD_sum _ (fun j _ => h j), map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [frD_mul _ (cm_const (M := ESU) (k := 1) (y := ξ j) x) (hc j x), frD_const]
  simp [DX, Ederiv, phase, plusExp, dotProduct, g]
  ring

def dress [UIdx] (z : Zone) (ξ : V 4) (d : ESU → ℂ) :
    (ESU → Arr I) →ₗ[ℂ] (ESU → Arr I) where
  toFun f := fun x => (d x * z.phase ξ x) • f x
  map_add' f g := by funext; simp [mul_add]
  map_smul' c f := by funext; simp; ring

def dxc [UIdx] (z : Zone) (k j : Fin 4) : ESU → ℂ :=
  fun p => z.DX k j p

theorem d_dress {f : Hy (ESU → Arr I)} (hf : Regular f) (hd : z.Lit b d)
    (ξ : Hy (V 4)) (k : Fin 4) :
    Ev (Ederiv k (z.dress ξ d f) =
      z.dress ξ (Ederiv k d) f + z.dress ξ d (Ederiv k f) +
      ∑ j, (Complex.I * ξ j) • z.dress ξ (d * z.dxc k j) f) := by
  filter_upwards [hf.cm_one, hd.regular.cm_one, (z.regular_phase ξ).cm_one, z.d_phase k ξ]
    with _ cf cd cp dp
  funext x
  simp only [Ederiv] at dp
  simp only [dress, LinearMap.coe_mk, AddHom.coe_mk, Ederiv, Pi.add_apply,
    Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, dxc]
  rw [frD_smul _ ((cd x).mul (cp x)) (cf x), frD_mul _ (cd x) (cp x),
    dp, add_smul, Finset.mul_sum, Finset.mul_sum, Finset.sum_smul]
  rw [add_right_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro _ _
  module

theorem d_wave (hd : z.Lit b d) (i : I) (ξ : Hy (V 4)) (k : Fin 4) :
    Ev (Ederiv k (z.wave d ξ i) =
      z.wave (Ederiv k d) ξ i +
      ∑ j, (Complex.I * ξ j) • z.wave (d * z.dxc k j) ξ i) := by
  filter_upwards [d_dress (.const (unit i)) hd ξ k] with _ h
  have : Ederiv k (fun _ => unit i) = 0 := by
    funext x
    rw [Ederiv, frD_const]; rfl
  rw [this, map_zero, add_zero] at h
  exact h

theorem dress_rsp [UIdx] (T : COp I J) (e d : ESU → ℂ) (ξ : V 4) (i : I) :
    z.dress (-ξ) e (act T (z.wave d ξ i)) = z.rsp T e d i ξ :=
  rfl

/-- Derivative formula. Last term captures the cancellation of
differentiated phases: it involves the *difference* generated by
the coefficient (and hence gains an order by the separation lemma).
-/
theorem d_rsp (ht : Touches b A m T) (he : z.Lit b e) (hd : z.Lit b d)
    (i : I) (ξ : Hy (V 4)) (k : Fin 4) :
    Ev (Ederiv k (z.rsp T e d i ξ) =
      z.rsp T (Ederiv k e) d i ξ +
        (z.rsp ((Touch.frame k).ad T) e d i ξ + z.rsp T e (Ederiv k d) i ξ) +
        ∑ j, (-Complex.I * ξ j) • z.diff T e d i (z.dxc k j) ξ) := by
  have w := hd.regular_wave ξ i
  filter_upwards [d_wave hd i ξ k, w.d_act ht.readyB k, d_dress (w.acted ht.readyB) he (-ξ) k]
    with _ hi ha ho
  rw [← dress_rsp, ho, ha, hi]
  simp only [map_add, map_sum, map_smul, ← dress_rsp, diff, Pi.neg_apply, Complex.ofReal_neg,
    neg_mul, mul_neg, neg_smul, Pi.sub_apply, smul_sub, Finset.sum_neg_distrib,
    Finset.sum_sub_distrib]
  abel

/-- Output differentiation recurrence: derivative of a response of
order m is expressed by a form of the same order. -/
theorem d_form (ht : Touches b A m T) (he : z.Lit b e) (hd : z.Lit b d)
    (i : I) (k : Fin 4) :
    ∃ F : Hy (V 4 → ESU → Arr J), z.Form b A i m F ∧
      Ev (∀ ξ, Ederiv k (z.rsp T e d i ξ) = F ξ) := by
  choose G hg eq using (fun j => separate_form ht he hd i (z.separates_DX k j))
  have hg' : Ev (∀ j, z.diff T e d i (z.dxc k j) = G j) := by
    refine eventually_all.mpr fun j => ?_
    filter_upwards [eq j] with _ g using funext fun ξ => funext fun x => g ξ x trivial
  have hs : Touches b A m ((Touch.frame k).ad T) := by
    simpa [Touch.gain] using ht.adB (Touch.frame k)
  refine ⟨_, ((Form.atom ht (he.deriv k) hd).add ((Form.atom hs he hd).add
    (Form.atom ht he (hd.deriv k)))).add (.sum (s := .univ) fun j => .up j (hg j)), ?_⟩
  refine ev_forall.mpr fun ξ => ?_
  filter_upwards [d_rsp ht he hd i ξ k, hg'] with _ h g
  rw [h]
  simp only [Pi.add_apply, Finset.sum_apply, g]

/-! ## Sobolev estimates for responses -/

theorem rsp_l2 (ht : Touches b A m T) (he : z.Lit b e) (hd : z.Lit b d)
    (i : I) (ξ : Hy (V 4)) :
    OBall b 1 (coeff (z.rsp T e d i ξ)) (A * brk ξ ^ m) := by
  have w := hd.regular_wave ξ i
  have hp := z.regular_phase (-ξ)
  have hpbd : OMB b 1 1 (scalarOp (I := J) (z.phase (-ξ))) 1 := by
    refine ⟨1, ?_, by aprice []⟩
    filter_upwards [hp.cont] with _ g
    exact mbd_scalarOp g.aestronglyMeasurable (.of_forall fun x => (phase_norm ..).le)
  have g := w.acted ht.readyB
  have h : OBall b 1 (coeff (act T (z.wave d ξ i))) (A * brk ξ ^ m) := by
    refine RBall.congr ?_ ((w.coeff_act ht.readyB).mono fun e => e.symm)
    simpa using (ht.shiftB.omb (show 0 + m ≤ m by linarith)).ap (hd.sob_wave ξ i m)
  have a := he.coeff.shift_scalarOp.l2.ap (hpbd.ap h)
  simp only [one_mul] at a
  refine a.congr ?_
  filter_upwards [he.regular.cont, hp.cont, g.cont, (hp.smul g).cont] with _ e' p t u
  rw [scalarOp_coeff (memLp_cylVol p) (memLp_cylVol t),
    scalarOp_coeff (memLp_cylVol e') (memLp_cylVol u)]
  unfold rsp; simp [mul_smul]

theorem Form.bound {r : ℝ} {i : I} {F : Hy (V 4 → ESU → Arr J)}
    (g : z.Form b A i m (@F)) (ξ : Hy (V 4))
    (h : ∀ {n : ℝ} {T : Hy (COp I J)} {e d : Hy (ESU → ℂ)}
      (_ : Touches b A n T) (_ : z.Lit b e) (_ : z.Lit b d),
      OBall b (full r) (coeff (z.rsp T e d i ξ)) (A * brk ξ ^ n)) :
    OBall b (full r) (coeff (F ξ)) (A * brk ξ ^ m) := by
  induction g with
  | atom ht he hd => exact h ht he hd
  | zero => simp only [Pi.zero_apply, map_zero]; exact RBall.zero
  | add _ _ ih ig => simpa using ih.add ig
  | up j _ ih =>
    simp only [map_smul]
    refine (ih.smul (s := brk ξ) ?_).trans ?_
    · simp
      aprice [show Ev (|ξ j| ≤ brk ξ) from .of_forall (abs_le_brk ..)]
    · aprice [show Ev (1 ≤ brk ξ) from .of_forall (one_le_brk _)]

theorem energy_step {u : Hy (CField J)} {r : ℝ} (h : OBall b (full r) u A)
    (g : ∀ k, OBall b (full r) (frameOp k u) A) :
    OBall b (full (r + 1)) u A := by
  obtain ⟨a, ha, ha'⟩ := h
  choose c hc hc' using g
  refine ⟨√(a ^ 2 + ∑ k, c k ^ 2), ?_, ?_⟩
  · have H : Ev (∀ k, Ball (full r) (frameOp k u) (c k)) := eventually_all.mpr hc
    filter_upwards [ha, H] with _ h g using (energy_full r).ball h g
  · simp only [Fin.sum_univ_four]
    aprice [ha', hc' 0, hc' 1, hc' 2, hc' 3]

theorem rsp_sob (ht : Touches b A m T) (he : z.Lit b e) (hd : z.Lit b d)
    (i : I) (ξ : Hy (V 4)) (n : ℕ) :
    OBall b (full n) (coeff (z.rsp T e d i ξ)) (A * brk ξ ^ m) := by
  induction n generalizing m (@T) (@e) (@d) with
  | zero => simpa using rsp_l2 ht he hd i ξ
  | succ n ih =>
    rw [Nat.cast_succ]
    refine energy_step (ih ht he hd) fun k => ?_
    obtain ⟨_, g, h⟩ := d_form ht he hd i k
    refine (g.bound ξ (fun t e d => ih t e d)).congr ?_
    have r := regular_rsp ht he hd i ξ
    filter_upwards [h, r.per, r.cm_one] with _ h p c
    rw [← coeff_Ederiv p c, h]

/-- Pointwise estimate (sharp order). -/
theorem rsp_bound (ht : Touches b A m T) (he : z.Lit b e) (hd : z.Lit b d)
    (i : I) (ξ : Hy (V 4)) (x : Hy ESU) :
    ‖z.rsp T e d i ξ x‖ ≲[b] A * brk ξ ^ m := by
  obtain ⟨f, g⟩ := RBall.iff.mp (rsp_sob ht he hd i ξ 3)
  norm_num at f g
  have h : Ev (‖z.rsp T e d i ξ x‖ ≤ 16 * wnorm (full 3) (coeff (z.rsp T e d i ξ))) := by
    filter_upwards [f, (regular_rsp ht he hd i ξ).fn] with _ f e
    simpa only [e] using norm_toFn_le f x
  aprice [h, g]

end Zone
end Beals

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
