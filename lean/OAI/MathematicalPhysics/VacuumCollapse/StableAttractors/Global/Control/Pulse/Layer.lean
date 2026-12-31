module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Control.Refine
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorHigher
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Variation
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.GeoTensorTactic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.AccSlot
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCoeffAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.PullFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric

/-!
# Profiles for localized variations: expansions and estimates

First half of the WKB pulse construction ([V] R6).
* `bell`: a pulse of prescribed order; differentiation lowers that order.
  Its thickness r is our small parameter.
* Linearized constraint, wave and initial-value operators on such pulses.
* `Sheet`: a partial solution (sum of layers) built from pulses.
  We describe how to add a new layer while improving the remainder
  estimates by an order, under hypotheses on the new amplitudes.
* Regularity and vanishing estimates for the amplitude recurrences —
  in particular for the transport solve, which we do by ODE.

In `Pulse` we use this machinery to construct a localized three-layer
approximation.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Control.Pulse

set_option autoImplicit false
open scoped Accelerate FastAdditive

open CAt.Extensions
open scoped TensRing
open scoped ContDiff
open Correction Torus ER Wave Set Filter Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## Pulse and differentiation

Our pulse has thickness r; its order j denotes the scaling
`r^j`. A derivative costs one order. Normalize the amplitude
of `bell` so order zero at the center is 1 (r ≠ 0).
-/

def bump : ContDiffBump (0 : ℝ) where
  rIn := 1/2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

def shape (x : ℝ) : ℝ := bump x * x^4

def profile (j : ℕ) (x : ℝ) : ℝ := iteratedDeriv (4-j) shape x / 24

/-- One-variable profile at center s, thickness r. We use orders j ≤ 4. -/
public def bell (j : ℕ) (s r x : ℝ) : ℝ :=
  if r = 0 then 0 else r^j * profile j ((x-s)/r)

/-- A building block: modulated profile with phase f and amplitude a. -/
@[expose] public def hit {d : ℕ} (j : ℕ) (f : X d → ℝ) (a : X d → E) (s r : ℝ) (x : X d) : E :=
  bell j s r (f x) • a x

section Bell
theorem smooth (j : ℕ) : ContDiff ℝ ∞ (iteratedDeriv j shape) := by
  induction j with
  | zero =>
    rw [iteratedDeriv_zero]
    exact bump.contDiff.mul (contDiff_id.pow _)
  | succ j ih =>
    rw [iteratedDeriv_succ]
    exact (contDiff_infty_iff_deriv.mp ih).2

theorem profile_reg (j : ℕ) : ContDiff ℝ ∞ (profile j) :=
  (smooth _).div_const _

theorem profile_one : profile 0 0 = 1 := by
  have h : shape =ᶠ[𝓝 0] (fun x => x^4) :=
    bump.eventuallyEq_one.mono fun x h => by rw [shape, h, Pi.one_apply, one_mul]
  rw [profile, h.iteratedDeriv_eq, iteratedDeriv_fun_pow_zero]
  norm_num [Nat.factorial]

theorem profile_off (j : ℕ) {x : ℝ} (h : 1 < |x|) : profile j x = 0 := by
  have he : shape =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [(continuous_abs.tendsto x).eventually (le_mem_nhds h)] with y hy
    rw [shape, bump.zero_of_le_dist (by rw [Real.dist_0_eq_abs]; exact hy), zero_mul]
  rw [profile, he.iteratedDeriv_eq]
  simp

theorem profile_bounded (j : ℕ) : ∃ B, ∀ x, ‖profile j x‖ ≤ B := by
  obtain ⟨B, h⟩ := (isCompact_closedBall (0 : ℝ) 1).exists_bound_of_continuousOn
    (profile_reg j).continuous.continuousOn
  refine ⟨max B 0, fun x => ?_⟩
  rcases le_or_gt |x| 1 with hx | hx
  · exact le_max_of_le_left (h x (by simpa))
  · simp [profile_off _ hx]

theorem profile_deriv {j : ℕ} (hj : j < 4) (x : ℝ) :
    HasDerivAt (profile (j+1)) (profile j x) x := by
  rw [profile, show 4-j = 4-(j+1)+1 by omega, iteratedDeriv_succ]
  exact (((smooth _).differentiable (by simp) x).hasDerivAt.div_const _ : _)

theorem bell_reg (j : ℕ) (s r : ℝ) : ContDiff ℝ ∞ (bell j s r) := by
  unfold bell
  split
  · exact contDiff_const
  · exact contDiff_const.mul ((profile_reg j).comp
      ((contDiff_id.sub contDiff_const).div_const _))

theorem bell_deriv {j : ℕ} (hj : j < 4) (s r x : ℝ) :
    HasDerivAt (bell (j+1) s r) (bell j s r x) x := by
  unfold bell
  split
  · exact hasDerivAt_const ..
  · rename_i hr
    have h := ((profile_deriv hj _).comp x
      (((hasDerivAt_id' x).sub_const s).div_const r)).const_mul (r^(j+1))
    convert! h using 1
    rw [pow_succ]
    field_simp

theorem bell_off (j : ℕ) {s r x : ℝ} (hr : 0 < r) (h : r < |x-s|) :
    bell j s r x = 0 := by
  rw [bell, ite_eq_right hr.ne', profile_off, mul_zero]
  rwa [abs_div, abs_of_pos hr, one_lt_div hr]

theorem bell_zero_limit (s x : ℝ) :
    Tendsto (fun r => bell 0 s r x) thin (𝓝 (if x = s then 1 else 0)) := by
  refine tendsto_const_nhds.congr' ?_
  split
  · subst x
    filter_upwards [self_mem_nhdsWithin] with r hr
    simp [bell, (show 0 < r from hr).ne', profile_one]
  · rename_i ne
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (abs_pos.mpr (sub_ne_zero.mpr ne)))] with r hr h
    exact (bell_off _ hr h).symm

theorem bell_limit {α : Type} {l : Filter α} {r : α → ℝ} (hr : Tendsto r l thin)
    {j : ℕ} (hj : 0 < j) (s : ℝ) (z : α → ℝ) :
    Tendsto (fun i => bell j s (r i) (z i)) l (𝓝 0) := by
  obtain ⟨B, h⟩ := profile_bounded j
  have hb := (((hr.mono_right nhdsWithin_le_nhds).pow j).norm).mul_const B
  rw [zero_pow hj.ne', norm_zero, zero_mul] at hb
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [hr.eventually self_mem_nhdsWithin] with i hi
  rw [bell, ite_eq_right (show 0 < r i from hi).ne', norm_mul]
  gcongr
  exact h _

theorem bell_cv {r x : ℋ ℝ} (hr : Follows r thin)
    {k j : ℕ} (hk : k < j) (hj : j ≤ 4) (s y : ℝ) :
    CvJet k (bell j s r) x 0 y := by
  have hu j (k : ℕ∞) : UCAt k (bell j s r) x :=
    fun _ _ => Ev.all ((bell_reg _ _ _).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
  induction k generalizing j with
  | zero => exact .of_zero (hu j 0) contDiffAt_const (bell_limit hr hk s _)
  | succ k ih =>
    obtain _ | j := j
    · omega
    rw [Nat.cast_add_one]
    refine .of_pd (hu _ _) contDiffAt_const (bell_limit hr (Nat.zero_lt_succ _) s _) (fun _ => ?_)
    refine (ih (j := j) (by omega) (by omega)).congr (Ev.all (.of_forall fun z => ?_))
      (.of_forall fun _ => pd_const _ _)
    rw [pd_real, (bell_deriv hj ..).deriv]

end Bell

section Hit
open scoped PD
variable {d : ℕ} {f : X d → ℝ} {a : X d → E} {x : X d} {m : ℕ}

theorem bell_comp {k : ℕ∞} (hf : CAt k f x) (m s r) :
    CAt k (fun y => bell m s r (f y)) x :=
  hf.thenPost ((bell_reg m s r).of_le (by simp)).contDiffAt

theorem bell_pd (hf : CAt 1 f x) (hm : m < 4) (s r i) :
    PD i (fun y => bell (m+1) s r (f y)) x (fun y => bell m s r (f y) * pd i f y) :=
  (PD.leaf hf).scalar (bell_comp hf _ _ _) (.of_forall (bell_deriv hm s r))

theorem hit_reg {k : ℕ∞} (hf : CAt k f x) (ha : CAt k a x) (m s r) :
    CAt k (hit m f a s r) x :=
  (bell_comp hf m s r).smul ha

/-- Leading coefficient after one derivative. -/
@[expose] public def beat (f : X d → ℝ) (i : Fin d) (a : X d → E) (x : X d) : E := pd i f x • a x

theorem pd_hit (hf : CAt 1 f x) (ha : CAt 1 a x) (hm : m < 4) (s r i) :
    pd i (hit (m+1) f a s r) x =
    hit m f (beat f i a) s r x + hit (m+1) f (pd i a) s r x := by
  simp only [hit, beat, ← mul_smul]
  exact ((bell_pd hf hm s r i).smul (.leaf ha)).eq

theorem hit_faint {k : ℕ} (hf : CAt k f x) (ha : CAt k a x)
    (hk : k < m) (hm : m ≤ 4) (s : ℝ) : Faint k (hit m f a s) x := by
  intro r y hr hy
  have h := ((bell_cv hr hk hm s _).comp (.fixed hf hy)).smul (.fixed ha hy)
  simpa only [Function.comp_apply, Pi.zero_apply, zero_smul] using! h

/-- The coefficient from landing exactly once on the pulse shape. -/
def middle (f : X d → ℝ) (a : X d → E) (x : X d) (i j : Fin d) : E :=
  pds [i, j] f x • a x + pd i f x • pd j a x + pd j f x • pd i a x

theorem hess_hit (hf : CAt 2 f x) (ha : CAt 2 a x) (hm : m ≤ 2) (s r i j) :
    pds [i, j] (hit (m+2) f a s r) x =
    bell m s r (f x) • ((pd i f x * pd j f x) • a x) +
    bell (m+1) s r (f x) • middle f a x i j +
    bell (m+2) s r (f x) • pds [i, j] a x := by
  have hp := bell_pd (hf.lower (by decide)) (show m < 4 by omega) s r
  have hq := bell_pd (hf.lower (by decide)) (show m+1 < 4 by omega) s r
  unfold hit
  simp only [middle, pds_cons, pds_nil]
  pdiff
  module

end Hit

theorem hess_limit {f : X 4 → ℝ} {a : X 4 → T} {y : X 4} {m : ℕ}
    (hf : CAt 2 f y) (ha : CAt 2 a y) (hm : m ≤ 2) (s i j) :
    Tendsto (fun r => pds [i, j] (hit (m+2) f a s r) y) thin
      (𝓝 (symbol f (if m = 0 then a else 0) s y i j)) := by
  simp_rw [hess_hit hf ha hm]
  have van (n) (hn : 0 < n) (u : T) :
      Tendsto (fun r => bell n s r (f y) • u) thin (𝓝 0) := by
    simpa only [zero_smul] using! (bell_limit tendsto_id hn s (fun _ => f y)).smul_const u
  rw [← add_zero (symbol _ _ _ _ i j), ← add_zero (symbol _ _ _ _ i j)]
  refine Tendsto.add (Tendsto.add ?_ (van _ (by omega) _)) (van _ (by omega) _)
  split
  · subst m
    simpa only [ite_smul, one_smul, zero_smul, symbol] using
      (bell_zero_limit s (f y)).smul_const ((pd i f y * pd j f y) • a y)
  · simpa [symbol] using van m (by omega) _

/-! ## Wave expansion -/

public abbrev Eqn := LinearEq IdS
public abbrev Amp := X 4 → T

/-- Vector field transporting amplitudes, raised phase gradient (in wave normalization). -/
@[expose] public def stream (L : Eqn) (f : X 4 → ℝ) (x : X 4) : X 4 :=
  (L x).p.ell.mv (gradCov f x)

def lap (L : Eqn) (f : X 4 → ℝ) (x : X 4) : ℝ :=
  ∑ i, ∑ j, (L x).p.ell i j * pds [i, j] f x

def front (f : X 4 → ℝ) (x : X 4) (v : T) : Option (Fin 4) → T
  | none => 0
  | some i => pd i f x • v

def reaction (L : Eqn) (f : X 4 → ℝ) (x : X 4) (v : T) : T :=
  lap L f x • v - (L x).lower (front f x v)

/-- Full transport operator, including lower order terms. -/
public def transport (L : Eqn) (f : X 4 → ℝ) (a : Amp) (x : X 4) : T :=
  (2 : ℝ) • fderiv ℝ a x (stream L f x) + reaction L f x (a x)

section Expansion
variable (L : Eqn) {f : X 4 → ℝ} {a : Amp} {x : X 4} {m : ℕ}

theorem wave_formula (ha : CAt 2 a x) :
    (L x).lhs a x = (∑ i, ∑ j, (L x).p.ell i j • pds [i, j] a x) -
      (L x).lower (Wave.jet a (pd 0 a) x) := by
  rw [Coeff.lhs, Coeff.acc, Coeff.vel, ← sub_sub]
  exact congrArg (· - _) ((L x).p.acc_eq_trace ha)

theorem jet_hit (hf : CAt 1 f x) (ha : CAt 1 a x) (hm : m < 4) (s r) :
    Wave.jet (hit (m+1) f a s r) (pd 0 (hit (m+1) f a s r)) x =
      bell m s r (f x) • front f x (a x) +
      bell (m+1) s r (f x) • Wave.jet a (pd 0 a) x := by
  funext k
  rcases k with _ | i
  · simp [Wave.jet, front, hit]
  · simp only [jet_pd, Pi.add_apply, Pi.smul_apply]
    exact pd_hit hf ha hm s r i

theorem stream_expansion :
    fderiv ℝ a x (stream L f x) =
      ∑ i, (∑ j, (L x).p.ell i j * pd j f x) • pd i a x :=
  fderiv_eq_sum _ _ _

theorem lower_smul (c : ℝ) (j) :
    (L x).lower (c • j) = c • ((L x).lower j : T) :=
  (L x).lower_clm (c • ContinuousLinearMap.id ℝ ℝ) j

/-- Expansion for each phase, after eikonal cancellation. -/
theorem wave_hit (hf : CAt 2 f x) (ha : CAt 2 a x) (hm : m ≤ 2)
    (hg : (L x).p.Good) (hn : (L x).p.ell.bil (gradCov f x) (gradCov f x) = 0) (s r) :
    (L x).lhs (hit (m+2) f a s r) x =
    bell (m+1) s r (f x) • transport L f a x +
    bell (m+2) s r (f x) • (L x).lhs a x := by
  have h1 : (1 : ℕ∞) ≤ 2 := by decide
  rw [wave_formula L (hit_reg hf ha _ s r), wave_formula L ha,
    jet_hit (hf.lower h1) (ha.lower h1) (by omega),
    Coeff.lower_add, lower_smul, lower_smul, transport, stream_expansion]
  funext k
  simp only [hess_hit hf ha hm, middle, reaction, lap, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  unfold Mat.bil gradCov at hn
  tens_ring [hg.ell_symm, hn]

end Expansion

/-! ## Slice-data expansion

Displacement-field variable starts at pulse order two, velocity
variable at order one. (These are variations of H and K, respectively.)
One slice layer is `onSlice m`, with a pair `d` of amplitudes. We
expand its constraint defect (orders m, m+1, m+2) and its generated
wave data (orders m+1, m+2).
-/

public abbrev Buttons := X 3 → Setters

@[expose] public def onSlice (m : ℕ) (c : X 3 → ℝ) (d : PairFn) (s r : ℝ) : PairFn :=
  fun x => (hit (m+2) c (parts d).1 s r x, hit (m+1) c (parts d).2 s r x)

/-- Principal constraint symbol. -/
@[expose] public def mark (ξ : X 3) (v : Duo) : HK.Y :=
  (v.1.bil ξ ξ, v.2.mv ξ)

/-- Leading coefficient of the slice-data jet. -/
@[expose] public def sharp (c : X 3 → ℝ) (d : PairFn) (x : X 3) : Fiber :=
  (0, (fun i => pd i c x • (d x).1), (d x).2)

/-- Trailing jet coefficient. -/
def soft (d : PairFn) (x : X 3) : Fiber :=
  ((d x).1, (fun i => pd i (parts d).1 x), 0)

/-- Middle coefficient of constraint. -/
public def mid (B : Buttons) (c : X 3 → ℝ) (d : PairFn) (x : X 3) : HK.Y :=
  (∑ i, ∑ j, middle c (parts d).1 x i j i j,
   fun i => ∑ j, pd j (parts d).2 x i j) + (B x).react (sharp c d x)

/-- Trailing constraint coefficient. -/
public def tail (B : Buttons) (d : PairFn) (x : X 3) : HK.Y :=
  (∑ i, ∑ j, pds [i, j] (parts d).1 x i j, 0) + (B x).react (soft d x)

/-- Leading velocity coefficient. -/
@[expose] public def high (B : Buttons) (c : X 3 → ℝ) (d : PairFn) (x : X 3) : T :=
  (B x).vel (sharp c d x)

/-- Trailing velocity coefficient. -/
public def slow (B : Buttons) (d : PairFn) (x : X 3) : T :=
  (B x).vel (soft d x)

section Slice
variable {c : X 3 → ℝ} {d : PairFn} (B : Buttons) {x : X 3}

theorem onSlice_reg {k : ℕ∞} (hc : CAt k c x) (hd : CAt k d x) (m s r) :
    CAt k (onSlice m c d s r) x :=
  (hit_reg hc hd.fst _ s r).prodMk (hit_reg hc hd.snd _ s r)

theorem onSlice_symm (h : symmetricVal (d x)) (m s r) :
    symmetricVal (onSlice m c d s r x) :=
  ⟨h.1.smul _, h.2.smul _⟩

theorem onSlice_mask {s r : ℝ} (hr : 0 < r) (h : c x < s-r) (m : ℕ) :
    onSlice m c d s r x = 0 := by
  have h' : r < |c x - s| := lt_of_lt_of_le (by linarith only [h]) (neg_le_abs _)
  simp [onSlice, hit, bell_off _ hr h']

theorem onSlice_X (m s r) :
    setX B (onSlice m c d s r) x = bell (m+2) s r (c x) • setX B d x :=
  (B x).ini.map_smul _ _

variable (hc : CAt 2 c x) (hd : CAt 2 d x) {m : ℕ} (hm : m ≤ 2)
include hc hd hm

theorem onSlice_jet (s r) :
    traceJet (onSlice m c d s r) x =
      bell (m+1) s r (c x) • sharp c d x + bell (m+2) s r (c x) • soft d x := by
  simp only [traceJet, HK.valJet, HK.jet, sharp, soft]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [onSlice, hit]
  · funext i
    exact pd_hit (hc.lower (by decide)) (hd.lower (by decide)).fst
      (by omega : m+1 < 4) s r i
  · simp [onSlice, hit]

theorem onSlice_V (s r) :
    setV B (onSlice m c d s r) x =
      bell (m+1) s r (c x) • high B c d x + bell (m+2) s r (c x) • slow B d x := by
  rw [setV, onSlice_jet hc hd hm, map_add, map_smul, map_smul]
  rfl

theorem onSlice_test (s r) :
    test B (onSlice m c d s r) x =
      bell m s r (c x) • mark (gradCov c x) (d x) +
      bell (m+1) s r (c x) • mid B c d x + bell (m+2) s r (c x) • tail B d x := by
  have h2 (i j) : pd i (pd j (parts (onSlice m c d s r)).1) x = _ :=
    hess_hit hc hd.fst hm s r i j
  have h1 (j) : pd j (parts (onSlice m c d s r)).2 x = _ :=
    pd_hit (hc.lower (by decide)) (hd.lower (by decide)).snd (by omega : m < 4) s r j
  rw [test, onSlice_jet hc hd hm, map_add, map_smul, map_smul]
  simp_rw [HK.L, h2, h1]
  refine Prod.ext ?_ (funext fun i => ?_)
  all_goals
    simp only [hit, beat, mid, tail, mark, gradCov, Mat.bil, Mat.mv, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
    tens_ring

end Slice

section Add
variable (B : Buttons) {u v : PairFn} {x : X 3}

theorem symmetricVal_add {a b : Duo} (ha : symmetricVal a) (hb : symmetricVal b) :
    symmetricVal (a+b) := ⟨ha.1.add hb.1, ha.2.add hb.2⟩

theorem setX_add : setX B (u+v) x = setX B u x + setX B v x := map_add (B x).ini _ _

variable (hu : CAt 4 u x) (hv : CAt 4 v x)
include hu hv

theorem traceJet_add : traceJet (u+v) x = traceJet u x + traceJet v x :=
  HK.valJet_add (v := parts u) (w := parts v)
    (hu.lower (by decide)).fst (hv.lower (by decide)).fst

theorem setV_add : setV B (u+v) x = setV B u x + setV B v x := by
  rw [setV, traceJet_add hu hv, map_add]; rfl

theorem test_add : test B (u+v) x = test B u x + test B v x := by
  have h : HK.L (parts (u+v)) x = _ := HK.L_add (v := parts u) (w := parts v)
    (hu.lower (by decide)).fst (hu.lower (by decide)).snd
    (hv.lower (by decide)).fst (hv.lower (by decide)).snd
  rw [test, traceJet_add hu hv, map_add, h, add_add_add_comm]
  rfl

end Add

/-! ## Recurrences

A sheet records a finite sum of layers in the ansatz, together
with coefficients of its defects. The induction variable m is
the current order of constraint defect; wave and matching
defects are then one order better.

We put both phases into u. `false` is the plus phase (rising to
future), `true` the back phase. `amp` is the leading plus amplitude.
-/

/-- Ingredients independent of the layer number. -/
public structure Frame where
  B : Buttons
  L : Eqn
  f : Bool → X 4 → ℝ

/-- Ansatz carrying the coefficients of its residuals. -/
public structure Sheet where
  /-- Slice variation. -/
  v : ℝ → ℝ → PairFn
  /-- Spacetime variation. -/
  u : ℝ → ℝ → Amp
  /-- Leading plus amplitude. -/
  amp : Amp
  /-- Leading constraint residual. -/
  e : X 3 → HK.Y
  /-- Trailing constraint residual. -/
  rest : X 3 → HK.Y
  /-- Velocity mismatch coefficient. -/
  seam : X 3 → T
  /-- Both wave residuals. -/
  w : Bool → Amp

/-- Validity of an ansatz on the slice (data and seam). -/
public structure Base (t : ℝ) (c : X 3 → ℝ) (F : Frame)
    (m : ℕ) (S : Sheet) (x : X 3) : Prop where
  reg : ∀ s r, CAt 4 (S.v s r) x
  symm : ∀ s r, symmetricVal (S.v s r x)
  mask : ∀ s r, 0 < r → c x < s-r → S.v s r x = 0
  constraint : ∀ s r, test F.B (S.v s r) x =
    bell m s r (c x) • S.e x + bell (m+1) s r (c x) • S.rest x
  position : ∀ s r, setX F.B (S.v s r) x = S.u s r (X.cons t x)
  velocity : ∀ s r, setV F.B (S.v s r) x - pd 0 (S.u s r) (X.cons t x) =
    bell (m+1) s r (c x) • S.seam x

/-- Validity in spacetime, including asymptotics. -/
public structure Air (F : Frame) (m : ℕ) (S : Sheet) (y : X 4) : Prop where
  reg : ∀ s r, CAt 5 (S.u s r) y
  equation : ∀ s r, (F.L y).lhs (S.u s r) y =
    bell (m+1) s r (F.f false y) • S.w false y +
    bell (m+1) s r (F.f true y) • S.w true y
  faint : ∀ s, Faint 1 (S.u s) y
  limit : ∀ s, F.f true y ≠ s → ∀ i j,
    Tendsto (fun r => pds [i, j] (S.u s r) y) thin
      (𝓝 (symbol (F.f false) S.amp s y i j))

@[expose] public def blank : Sheet := ⟨0, 0, 0, 0, 0, 0, 0⟩

public theorem base_blank (t c F x) : Base t c F 0 blank x where
  reg _ _ := contDiffAt_const
  symm _ _ := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  mask _ _ _ _ := rfl
  constraint _ _ := by simp [blank, test_zero]
  position _ _ := (F.B x).ini.map_zero
  velocity _ _ := by
    have e : pd 0 (0 : Amp) (X.cons t x) = 0 := pd_const _ _
    simp [blank, setV, traceJet_zero, e]

public theorem air_blank (F y) : Air F 0 blank y where
  reg _ _ := contDiffAt_const
  equation _ _ := by simp [blank, Coeff.lhs_zero]
  faint _ := Faint.zero
  limit _ _ _ _ := by
    have e (w) : pds w (0 : Amp) y = 0 := pds_zero _
    simp [blank, symbol, e]

/-- Add the order m layer to the sheet. The principal defect
coefficients are expected to cancel after this addition. -/
@[expose] public def addLayer (t : ℝ) (c : X 3 → ℝ) (F : Frame) (m : ℕ) (S : Sheet)
    (d : PairFn) (a : Bool → Amp) : Sheet where
  v s r := S.v s r + onSlice m c d s r
  u s r := S.u s r + (hit (m+2) (F.f false) (a false) s r +
    hit (m+2) (F.f true) (a true) s r)
  amp := S.amp + if m = 0 then a false else 0
  e := mid F.B c d + S.rest
  rest := tail F.B d
  seam := slow F.B d - (slice (pd 0 (a false)) t + slice (pd 0 (a true)) t)
  w b x := (F.L x).lhs (a b) x

section Improve
variable {t : ℝ} {c : X 3 → ℝ} {F : Frame} {m : ℕ} {S : Sheet}
  {d : PairFn} {a : Bool → Amp} {x : X 3} {y : X 4}

theorem deriv_sum {x y z : Amp} {w}
    (hx : CAt 1 x w) (hy : CAt 1 y w) (hz : CAt 1 z w) :
    pd 0 (x+(y+z)) w = pd 0 x w + (pd 0 y w + pd 0 z w) :=
  ((PD.leaf hx).add ((PD.leaf hy).add (.leaf hz))).eq

/-- Cancel the slice defects to leading order. -/
public theorem Base.improve (h : Base t c F m S x) (hm : m ≤ 2)
    (hs : Air F m S (X.cons t x))
    (hc : CAt 4 c x) (hd : CAt 4 d x)
    (hf : ∀ b, CAt 1 (F.f b) (X.cons t x))
    (ha : ∀ b, CAt 1 (a b) (X.cons t x))
    (hp : ∀ b, F.f b (X.cons t x) = c x)
    (symm : symmetricVal (d x))
    (moment : mark (gradCov c x) (d x) = -S.e x)
    (pos : a false (X.cons t x) + a true (X.cons t x) = setX F.B d x)
    (vel : beat (F.f false) 0 (a false) (X.cons t x) +
      beat (F.f true) 0 (a true) (X.cons t x) = high F.B c d x + S.seam x) :
    Base t c F (m+1) (addLayer t c F m S d a) x := by
  have h2 : (2 : ℕ∞) ≤ 4 := by decide
  refine ⟨fun s r => (h.reg s r).add (onSlice_reg hc hd _ _ _),
    fun s r => symmetricVal_add (h.symm s r) (onSlice_symm symm _ _ _), ?_, ?_, ?_, ?_⟩
  all_goals intro s r; dsimp only [addLayer]
  · intro hr hm
    rw [Pi.add_apply, h.mask s r hr hm, onSlice_mask hr hm, add_zero]
  · rw [test_add _ (h.reg s r) (onSlice_reg hc hd _ _ _),
      h.constraint, onSlice_test _ (hc.lower h2) (hd.lower h2) hm, moment,
      Pi.add_apply, smul_add, smul_neg]
    abel
  · rw [setX_add, onSlice_X, h.position, ← pos, Pi.add_apply, Pi.add_apply,
      hit, hit, hp, hp, smul_add]
  · have hr b := hit_reg (hf b) (ha b) (m+2) s r
    have hd' b := pd_hit (hf b) (ha b) (by omega : m+1 < 4) s r 0
    rw [setV_add _ (h.reg s r) (onSlice_reg hc hd _ _ _),
      deriv_sum ((hs.reg s r).lower (by decide)) (hr _) (hr _),
      add_sub_add_comm, h.velocity, hd', hd',
      onSlice_V _ (hc.lower h2) (hd.lower h2) hm]
    simp only [hit, hp, Pi.sub_apply, Pi.add_apply, slice]
    rw [add_add_add_comm (_ • _) (_ • _), ← smul_add, vel]
    simp only [smul_add, smul_sub]
    abel

/-- Cancel the spacetime defect to leading order. -/
public theorem Air.improve (h : Air F m S y) (hm : m ≤ 2)
    (hf : ∀ b, CAt 5 (F.f b) y)
    (ha : ∀ b, CAt 5 (a b) y)
    (hg : (F.L y).p.Good)
    (hn : ∀ b, (F.L y).p.ell.bil (gradCov (F.f b) y) (gradCov (F.f b) y) = 0)
    (move : ∀ b, transport F.L (F.f b) (a b) y = -S.w b y) :
    Air F (m+1) (addLayer t c F m S d a) y := by
  have h2 : (2 : ℕ∞) ≤ 5 := by decide
  have hu s r := (h.reg s r).lower h2
  have hr b s r := hit_reg (hf b) (ha b) (m+2) s r
  have ht b s r := (hr b s r).lower h2
  refine ⟨fun s r => (h.reg s r).add ((hr false s r).add (hr true s r)), ?_, ?_, ?_⟩
  · intro s r
    have hw b := wave_hit F.L ((hf b).lower h2) ((ha b).lower h2) hm hg (hn b) s r
    have hv : CAt 2 (hit (m+2) (F.f false) (a false) s r + hit (m+2) (F.f true) (a true) s r) y :=
      (ht false s r).add (ht true s r)
    dsimp only [addLayer]
    rw [Coeff.lhs_add _ (hu s r) hv, Coeff.lhs_add _ (ht false s r) (ht true s r), h.equation,
      hw, hw, move, move, smul_neg, smul_neg]
    abel
  · intro s
    have hh b := hit_faint (k := 1) ((hf b).lower (by decide)) ((ha b).lower (by decide))
      (by omega : 1 < m+2) (by omega) s
    exact ((h.faint s).add ((hh false).add (hh true)) : _)
  · intro s ne i j
    have hh b := hess_limit ((hf b).lower h2) ((ha b).lower h2) hm s i j
    have hz := (h.limit s ne i j).add ((hh false).add (hh true))
    dsimp only [addLayer]
    simp only [symbol, ite_eq_right ne, add_zero, Pi.add_apply, smul_add, ite_add_ite] at hz ⊢
    refine hz.congr fun r => ?_
    rw [← pds_add [i, j] (ht false s r) (ht true s r)]
    exact (pds_add [i, j] (hu s r) ((ht false s r).add (ht true s r))).symm

/-! ### Reading out at order three -/

public theorem Base.sliceOK (h : ∀ᶠ z in 𝓝 x, Base t c F 3 S z)
    (hc : CAt 3 c x) (he : CAt 2 S.e x) (hr : CAt 2 S.rest x)
    (hv : CAt 3 S.seam x) :
    ∀ s, SliceOK t F.B (S.v s) (S.u s) x := by
  have hx := h.self_of_nhds
  refine fun s => ⟨hx.reg s, hx.symm s, ?_, hx.position s, ?_⟩
  · have hc' : CAt 2 c x := hc.lower (by decide)
    exact ((hit_faint (k := 2) (m := 3) hc' he (by decide) (by decide) s).add
      (hit_faint (m := 4) hc' hr (by decide) (by decide) s)).congr
      (h.mono fun _ h r => (h.constraint s r).symm)
  · exact (hit_faint (k := 3) (m := 4) hc hv (by decide) (by decide) s).congr
      (h.mono fun _ h r => (h.velocity s r).symm)

public theorem Air.waveOK (h : ∀ᶠ z in 𝓝 y, Air F 3 S z)
    (hf : ∀ b, CAt 3 (F.f b) y)
    (hw : ∀ b, CAt 3 (S.w b) y) (s : ℝ) :
    WaveOK F.L (S.u s) y := by
  have ha b := hit_faint (k := 3) (m := 4) (hf b) (hw b) (by decide) (by decide) s
  exact ⟨h.self_of_nhds.reg s, ((ha false).add (ha true)).congr
    (h.mono fun _ h r => (h.equation s r).symm)⟩

end Improve

/-! ## Toolkit for local solution of the recurrences

From now on we work with parameters (a Banach parameter p).
All constructions will be uniform in germs with respect to both
p and x, so that we can use them simultaneously across a whole
patch.

`Here` tracks regularity; `Live` also tracks vanishing near the
edge in order to localize. The flag D will mean that we are at
an edge.
-/

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {D : Prop} {k l : ℕ}
open Function (uncurry)

public section

section Regularity
variable {d : ℕ} {z : P × X d} {u v : P → X d → E}

abbrev Here (k : ℕ) (u : P → X d → E) (z : P × X d) : Prop :=
  CAt k (uncurry u) z

/-- Here-regular, with germ zero in case D. -/
structure Live (D : Prop) (k : ℕ) (u : P → X d → E) (z : P × X d) : Prop where
  reg : Here k u z
  edge : D → uncurry u =ᶠ[𝓝 z] 0

namespace Here

theorem lower (h : Here k u z) (hl : l ≤ k) : Here l u z :=
  CAt.lower h (by exact_mod_cast hl)

theorem near (h : Here k u z) : ∀ᶠ w in 𝓝 z, Here k u w := CAt.ev_nat h

theorem freeze (h : Here k u z) : CAt k (u z.1) z.2 :=
  h.right

theorem fixed {f : X d → E} (h : CAt k f z.2) : Here k (fun _ => f) z :=
  contDiffAt_snd.thenPost h

theorem dx (h : Here (k+1) u z) (i : Fin d) : Here k (fun p => pd i (u p)) z :=
  h.pd_snd i (by simp)

theorem grad {a : P → X d → ℝ} (h : Here (k+1) a z) :
    Here k (fun p => gradCov (a p)) z :=
  contDiffAt_pi.mpr (h.dx ·)

theorem entry {ι : Type} [Fintype ι] {f : P → X d → ι → E} (h : Here k f z) (i : ι) :
    Here k (fun p x => f p x i) z :=
  contDiffAt_pi.mp h i

end Here

section
variable {B : P → Buttons} {z : P × X 3}

/-- Operator-valued specialization to limit instance search. -/
abbrev OpHere {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (k : ℕ)
    (L : P → X d → E →L[ℝ] G) := Here k L

/-- Regularity of the slice setters. -/
structure Tuned (k : ℕ) (B : P → Buttons) (z : P × X 3) : Prop where
  react : OpHere k (fun p x => (B p x).react) z
  ini : OpHere k (fun p x => (B p x).ini) z
  vel : OpHere k (fun p x => (B p x).vel) z

theorem Tuned.lower (h : Tuned k B z) (hl : l ≤ k) : Tuned l B z :=
  ⟨h.react.lower hl, h.ini.lower hl, h.vel.lower hl⟩

theorem Tuned.near (h : Tuned k B z) : ∀ᶠ w in 𝓝 z, Tuned k B w := by
  filter_upwards [h.react.near, h.ini.near, h.vel.near] with _ a b c using ⟨a, b, c⟩

end

namespace Live

theorem lower (h : Live D k u z) (hl : l ≤ k) : Live D l u z :=
  ⟨h.reg.lower hl, h.edge⟩

theorem zero : Live D k (fun (_ : P) (_ : X d) => (0:E)) z :=
  ⟨contDiffAt_const, fun _ => EventuallyEq.rfl⟩

theorem add (h : Live D k u z) (hv : Live D k v z) :
    Live D k (fun p x => u p x + v p x) z :=
  ⟨h.reg.add hv.reg, fun d => by simpa only [zero_add] using! (h.edge d).add (hv.edge d)⟩

theorem neg (h : Live D k u z) : Live D k (fun p x => -u p x) z :=
  ⟨h.reg.neg, fun d => by simpa only [neg_zero] using! (h.edge d).neg⟩

theorem sub (h : Live D k u z) (hv : Live D k v z) :
    Live D k (fun p x => u p x - v p x) z := by
  simp only [sub_eq_add_neg]
  exact h.add hv.neg

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem pair {v : P → X d → G} (h : Live D k u z) (hv : Live D k v z) :
    Live D k (fun p x => (u p x, v p x)) z :=
  ⟨h.reg.prodMk hv.reg, fun d => ((h.edge d).and (hv.edge d)).mono
    fun _ ⟨a, b⟩ => Prod.ext a b⟩

theorem fst {f : P → X d → E × G} (h : Live D k f z) :
    Live D k (fun p x => (f p x).1) z :=
  ⟨h.reg.fst, fun d => (h.edge d).mono fun _ => congrArg Prod.fst⟩

theorem snd {f : P → X d → E × G} (h : Live D k f z) :
    Live D k (fun p x => (f p x).2) z :=
  ⟨h.reg.snd, fun d => (h.edge d).mono fun _ => congrArg Prod.snd⟩

theorem applyCL {L : P → X d → E →L[ℝ] G} (h : Live D k u z) (hl : OpHere k L z) :
    Live D k (fun p x => L p x (u p x)) z :=
  ⟨hl.clm_apply h.reg, fun d => (h.edge d).mono fun w a =>
    (congrArg (L w.1 w.2) a).trans (map_zero _)⟩

theorem scale {c : P → X d → ℝ} (h : Live D k u z) (hc : Here k c z) :
    Live D k (fun p x => c p x • u p x) z :=
  ⟨hc.smul h.reg, fun d => (h.edge d).mono fun w a =>
    (congrArg (c w.1 w.2 • ·) a).trans (smul_zero _)⟩

variable {ι : Type} [Fintype ι]

theorem entry {f : P → X d → ι → E} (h : Live D k f z) (i : ι) :
    Live D k (fun p x => f p x i) z :=
  ⟨h.reg.entry i, fun d => (h.edge d).mono fun _ a => congrFun a i⟩

theorem pi {f : P → X d → ι → E}
    (h : ∀ i, Live D k (fun p x => f p x i) z) : Live D k f z :=
  ⟨contDiffAt_pi.mpr fun i => (h i).reg, fun d =>
    (eventually_all.mpr fun i => (h i).edge d).mono fun _ a => funext a⟩

theorem sum {f : ι → P → X d → E} (h : ∀ i, Live D k (f i) z) :
    Live D k (fun p x => ∑ i, f i p x) z :=
  ⟨ContDiffAt.sum (fun i _ => (h i).reg), fun d =>
    (eventually_all.mpr fun i => (h i).edge d).mono fun _ e => Finset.sum_eq_zero fun i _ => e i⟩

theorem dx (h : Live D (k+1) u z) (i : Fin d) :
    Live D k (fun p => pd i (u p)) z :=
  ⟨h.reg.dx i, fun d => (h.edge d).eventually_nhds.mono fun w hw =>
    let hs : u w.1 =ᶠ[𝓝 w.2] (fun _ => 0) :=
      (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hw
    (pd_congr i hs).trans (pd_const _ _)⟩

end Live

end Regularity

@[expose] def join (t : ℝ) (z : P × X 3) : P × X 4 := (z.1, X.cons t z.2)

theorem join_reg (t : ℝ) (z : P × X 3) : CAt k (join t) z :=
  contDiffAt_fst.prodMk (contDiffAt_snd.thenPost (cAt_cons _ _))

theorem join_cont (t : ℝ) (z : P × X 3) : ContinuousAt (join t) z :=
  (join_reg (k := 0) t z).continuousAt

theorem Here.slice {t : ℝ} {z : P × X 3} {u : P → X 4 → E}
    (h : Here k u (join t z)) :
    Here k (fun p => slice (u p) t) z :=
  (join_reg t z).thenPost h

theorem Live.slice {t : ℝ} {z : P × X 3} {u : P → X 4 → E}
    (h : Live D k u (join t z)) :
    Live D k (fun p => slice (u p) t) z :=
  ⟨h.reg.slice, fun d => (join_cont t z).eventually (h.edge d)⟩

end

/-! ### Regularity of the recurrence operators -/

namespace Live
section Initial

variable {b : P → Buttons} {c : P → X 3 → ℝ} {d : P → PairFn} {z : P × X 3}

public theorem place (hd : Live D k d z) (hb : Tuned k b z) :
    Live D k (fun p => setX (b p) (d p)) z :=
  hd.fst.applyCL hb.ini

theorem sharp (hd : Live D k d z) (hc : Here (k+1) c z) :
    Live D k (fun p => sharp (c p) (d p)) z := by
  unfold Pulse.sharp
  exact zero.pair ((pi fun i => hd.fst.scale (hc.dx i)).pair hd.snd)

theorem soft (hd : Live D (k+1) d z) :
    Live D k (fun p => soft (d p)) z := by
  unfold Pulse.soft
  exact (hd.lower (by omega)).fst.pair ((pi fun i => hd.fst.dx i).pair zero)

public theorem high (hd : Live D k d z) (hc : Here (k+1) c z) (hb : Tuned k b z) :
    Live D k (fun p => high (b p) (c p) (d p)) z :=
  (hd.sharp hc).applyCL hb.vel

public theorem slow (hd : Live D (k+1) d z) (hb : Tuned k b z) :
    Live D k (fun p => slow (b p) (d p)) z :=
  hd.soft.applyCL hb.vel

public theorem mid (hd : Live D (k+1) d z) (hc : Here (k+2) c z) (hb : Tuned k b z) :
    Live D k (fun p => mid (b p) (c p) (d p)) z := by
  have hc' := hc.lower (show k+1 ≤ _ by omega)
  have hd' := hd.lower (show k ≤ _ by omega)
  have hm (i j : Fin 3) :
      Live D k (fun p x => middle (c p) (parts (d p)).1 x i j) z :=
    ((hd'.fst.scale ((hc.dx j).dx i)).add
      ((hd.fst.dx j).scale (hc'.dx i))).add ((hd.fst.dx i).scale (hc'.dx j))
  unfold Pulse.mid
  exact ((sum fun i => sum fun j => ((hm i j).entry i).entry j).pair
    (pi fun i => sum fun j => ((hd.snd.dx j).entry i).entry j)).add
      ((hd'.sharp hc').applyCL hb.react)

public theorem tail (hd : Live D (k+2) d z) (hb : Tuned k b z) :
    Live D k (fun p => tail (b p) (d p)) z := by
  unfold Pulse.tail
  exact ((sum fun i => sum fun j => (((hd.fst.dx j).dx i).entry i).entry j).pair
    zero).add ((hd.lower (by omega)).soft.applyCL hb.react)

end Initial

public theorem wave {L : P → Eqn} {a : P → Amp} {z}
    (ha : Live D (k+2) a z) (hl : Here k L z) :
    Live D k (fun p x => (L p x).lhs (a p) x) z := by
  have hp (l : List (Fin 4)) (hn : l.length ≤ 2) :
      Live D k (fun p => pds l (a p)) z := by
    match l with
    | [] => exact ha.lower (by omega)
    | [i] => exact (ha.dx i).lower (by omega)
    | [i, j] => exact (ha.dx j).dx i
    | _ :: _ :: _ :: _ => simp at hn
  simp only [Coeff.lhs, Coeff.acc_slots]
  exact (hp [0, 0] le_rfl).sub (sum fun i =>
    (hp _ i.length_part).applyCL (hl.clm (i.form (E := ℝ)) : _))

end Live

section Rate
variable {L : P → Eqn} {f : P → X 4 → ℝ} {z : P × X 4}

theorem Here.ell (hl : Here k L z) :
    Here k (fun p x => (L p x).p.ell) z :=
  hl.fst.thenPost ((WP.cAt_ell _).lower le_top)

public theorem Here.stream (hl : Here k L z) (hf : Here (k+1) f z) :
    Here k (fun p => stream (L p) (f p)) z :=
  (hl.ell.mv hf.grad : _)

theorem Here.lap (hl : Here k L z) (hf : Here (k+2) f z) :
    Here k (fun p => lap (L p) (f p)) z := by
  unfold Here Pulse.lap Function.uncurry
  exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    ((hl.ell.entry i).entry j).mul ((hf.dx j).dx i)

theorem low_reg {l : P → Coeff IdS} {J : P → Option (Fin 4) → T} {x : P}
    (hl : CAt k l x) (hj : CAt k J x) :
    CAt k (fun z => (l z).lower (J z)) x := by
  unfold Coeff.lower Coeff.low
  unfold CAt at *
  fun_prop

theorem reaction_reg (hl : Here k L z) (hf : Here (k+2) f z) (v : T) :
    CAt k (fun w : (P × X 4) × T => reaction (L w.1.1) (f w.1.1) w.1.2 w.2)
      (z, v) := by
  have hp : CAt k Prod.fst (z, v) := contDiffAt_fst
  unfold reaction
  refine ContDiffAt.sub ((hp.thenPost (hl.lap hf)).smul contDiffAt_snd)
    (low_reg (hp.thenPost hl) (contDiffAt_pi.mpr ?_))
  rintro (_ | i)
  · exact contDiffAt_const
  · exact (hp.thenPost ((hf.dx i).lower (by omega))).smul contDiffAt_snd

theorem reaction_zero (L : Eqn) (f : X 4 → ℝ) (x) : reaction L f x 0 = 0 := by
  have h : front f x 0 = 0 := funext (by rintro (_ | i); exact rfl; exact smul_zero _)
  simp [reaction, h]

end Rate

/-! ### The transport solve

Given `transport a = w` and seam amplitude g, we pick a field
a (`send`) valid in any suitably regular germ at the seam.
First (`Ride`): general semilinear transport, integrating
forward along a characteristic from its foot. Second (`drift`):
put our equation in that form by time normalization.
-/

open Ode

theorem flow_near [CompleteSpace P] [CompleteSpace E] {v : P → ℝ → E → E}
    {p : P} {t : ℝ} {x : E} (hk : 1 ≤ k)
    (h : CAt k (fun z : P × ℝ × E => v z.1 z.2.1 z.2.2) (p, t, x)) :
    CAt k (fun z : P × ℝ × ℝ × E => flow (v z.1) z.2.1 z.2.2.1 z.2.2.2) (p, t, t, x) ∧
    ∀ᶠ z in 𝓝 (p, t, t, x), Flows (v z.1) z.2.1 z.2.2.1 z.2.2.2 := by
  refine contDiffAt_flow_param (by exact_mod_cast hk)
    (regular_of_contDiffAt h.right (by exact_mod_cast (by omega : k ≠ 0))).flows ?_
  simpa

/-- Flow from a parameter-dependent initial value, including vanishing if on the edge. -/
theorem evolve [CompleteSpace P] [CompleteSpace E] {p : P} {t : ℝ} {b : P → E}
    {R : P → ℝ → E → E} (hk : 1 ≤ k) (hb : CAt k b p)
    (hr : CAt k (fun w => R w.1 w.2.1 w.2.2) (p, t, b p))
    (he : D → b =ᶠ[𝓝 p] 0) (hz : D → ∀ᶠ w in 𝓝 (p, t), R w.1 w.2 0 = 0) :
    CAt k (fun w => flow (R w.1) t w.2 (b w.1)) (p, t) ∧
    (∀ᶠ w in 𝓝 (p, t), Flows (R w.1) t w.2 (b w.1)) ∧
    (D → ∀ᶠ w in 𝓝 (p, t), flow (R w.1) t w.2 (b w.1) = 0) := by
  obtain ⟨reg, f⟩ := flow_near (v := R) hk hr
  have h : CAt k (fun w => (w.1, t, w.2, b w.1)) (p, t) :=
    contDiffAt_fst.prodMk (contDiffAt_const.prodMk
      (contDiffAt_snd.prodMk (contDiffAt_fst.thenPost hb)))
  have g := h.continuousAt.eventually f
  refine ⟨h.thenPost reg, g, fun d => ?_⟩
  obtain ⟨U, hU, V, hV, sub⟩ := mem_nhds_prod_iff.mp (hz d)
  obtain ⟨l, u, mem, vs⟩ := mem_nhds_iff_exists_Ioo_subset.mp hV
  filter_upwards [g, continuousAt_fst.eventually (inter_mem (he d) hU),
    continuousAt_snd.eventually (isOpen_Ioo.eventually_mem mem)] with w f he hw
  refine f.flow_of_sol (z := fun _ => 0) (fun s hs => ?_) he.1.symm
  rw [show R _ _ _ = 0 from @sub (w.1, s) ⟨he.2, vs (ordConnected_Ioo.uIcc_subset mem hw hs)⟩]
  exact hasDerivWithinAt_const ..

/-- A semilinear transport problem with state T. -/
structure Ride where
  v : X 4 → X 3
  rhs : X 4 → T → T

namespace Ride
open StableAttractors.Extensions

def dx (R : Ride) (s : ℝ) (x : X 3) : X 3 := R.v (X.cons s x)

def foot (R : Ride) (t : ℝ) (y : X 4) : X 3 := flow R.dx (y 0) t y.tail

def path (R : Ride) (t : ℝ) (x : X 3) (s : ℝ) : X 4 :=
  X.cons s (flow R.dx t s x)

def along (R : Ride) (t : ℝ) (x : X 3) (s : ℝ) :=
  R.rhs (R.path t x s)

def solve (R : Ride) (t : ℝ) (g : X 3 → T) (y : X 4) : T :=
  flow (R.along t (R.foot t y)) t (y 0) (g (R.foot t y))

def equation (R : Ride) (u : Amp) (y : X 4) : Prop :=
  fderiv ℝ u y (X.cons 1 (R.v y)) = R.rhs y (u y)

theorem init (R : Ride) (t g x) : R.solve t g (X.cons t x) = g x := by
  simp [solve, foot]

theorem solve_eqn {R : Ride} {t : ℝ} {g : X 3 → T} {y : X 4}
    (hx : Flows R.dx (y 0) t y.tail)
    (ha : Flows (R.along t (R.foot t y)) t (y 0) (g (R.foot t y)))
    (hu : DifferentiableAt ℝ (R.solve t g) y) :
    R.equation (R.solve t g) y := by
  let x := R.foot t y
  have h : Flows R.dx t (y 0) x := hx.symm
  have e : R.path t x (y 0) = y := by simp [path, x, foot, hx.flow_symm]
  have d : HasDerivAt (R.path t x) (X.cons 1 (R.v (R.path t x (y 0)))) (y 0) :=
    (hasDerivAt_id' _).xcons h.hasDerivAt
  rw [e] at d
  suffices HasDerivAt (R.solve t g ∘ R.path t x) (R.rhs y (R.solve t g y)) (y 0) from
    (hu.hasFDerivAt.comp_hasDerivAt_of_eq _ d e.symm).unique this
  rw [show R.rhs y = R.along t x (y 0) by rw [along, e]]
  apply ha.hasDerivAt.congr_of_eventuallyEq
  filter_upwards [isOpen_flows.eventually_mem h] with s hs
  have hs : Flows R.dx t s x := hs
  have u : R.foot t (R.path t x s) = x := by simpa [foot, path] using hs.flow_symm
  rw [Function.comp_apply, solve, u]
  rfl

theorem run [CompleteSpace P] {R : P → Ride} {g : P → X 3 → T}
    {t : ℝ} {z : P × X 3} (hk : 1 ≤ k)
    (hv : Here k (fun p => (R p).v) (join t z))
    (hr : ∀ v, CAt k (fun w : (P × X 4) × T =>
      (R w.1.1).rhs w.1.2 w.2) (join t z, v))
    (hz : D → ∀ᶠ w in 𝓝 (join t z), (R w.1).rhs w.2 0 = 0)
    (hg : Live D k g z) :
    Live D k (fun p => (R p).solve t (g p)) (join t z) ∧
    ∀ᶠ w in 𝓝 (join t z),
      (R w.1).equation ((R w.1).solve t (g w.1)) w.2 := by
  obtain ⟨p, x⟩ := z
  let y := X.cons t x
  have j (w : P × ℝ × X 3) : CAt k (fun z => (z.1, X.cons z.2.1 z.2.2)) w := by
    unfold CAt; fun_prop
  obtain ⟨b, fb⟩ := flow_near (v := fun p => (R p).dx) hk ((j (p, t, x)).thenPost hv)

  -- Forward from the slice.
  let line (w : (P × X 3) × ℝ) := (w.1.1, (R w.1.1).path t w.1.2 w.2)
  have row : CAt k (fun w => (w.1.1, t, w.2, w.1.2)) ((p, x), t) := by unfold CAt; fun_prop
  have m : CAt k line ((p, x), t) :=
    (row.fst.prodMk (contDiffAt_snd.prodMk (row.thenPost b))).thenPost (j _)
  have e : line ((p, x), t) = (p, y) := by simp [line, path, y]
  have po : CAt k (fun w => (w.1, w.2.1)) ((p, x), t, g p x) :=
    contDiffAt_fst.prodMk contDiffAt_snd.fst
  have zh : Tendsto line (𝓝 ((p, x), t)) (𝓝 (p, y)) := e ▸ m.continuousAt
  obtain ⟨a, fa, ea⟩ := evolve (t := t) (R := fun z : P × X 3 => (R z.1).along t z.2)
    hk hg.reg (((po.thenPost m).prodMk contDiffAt_snd.snd).thenPost_eq
      (hr (g p x)) (Prod.ext e rfl)) hg.edge (fun d => zh.eventually (hz d))

  -- Backward flow gives the foot.
  let H (w : P × X 4) := (w.1, w.2 0, t, w.2.tail)
  have eH : H (p, y) = (p, t, t, x) := by simp [H, y]
  have hH : CAt k H (p, y) := by unfold H CAt; fun_prop
  let n (w : P × X 4) := ((w.1, (R w.1).foot t w.2), w.2 0)
  have hn : CAt k n (p, y) :=
    (hH.fst.prodMk (hH.thenPost_eq b eH)).prodMk hH.snd.fst
  have en : n (p, y) = ((p, x), t) := by simp [n, y, foot]
  have nt : Tendsto n (𝓝 (p, y)) (𝓝 ((p, x), t)) := en ▸ hn.continuousAt
  have ht : Tendsto H (𝓝 (p, y)) (𝓝 (p, t, t, x)) := eH ▸ hH.continuousAt

  have s : Here k (fun p => (R p).solve t (g p)) (p, y) := hn.thenPost_eq a en
  refine ⟨⟨s, fun d => nt.eventually (ea d)⟩, ?_⟩
  change ∀ᶠ w in 𝓝 (p, y), _
  filter_upwards [ht.eventually fb, nt.eventually fa, s.near] with w hx ha hs
  exact solve_eqn hx ha (hs.freeze.diff (by exact_mod_cast hk))

end Ride

def drift (L : Eqn) (f : X 4 → ℝ) (w : Amp) : Ride where
  v x := (stream L f x 0)⁻¹ • (stream L f x).tail
  rhs x a := (2 * stream L f x 0)⁻¹ • (w x - reaction L f x a)

/-- Amplitude obtained by the ODE. -/
public def send (t : ℝ) (L : Eqn) (f : X 4 → ℝ) (w : Amp) (g : X 3 → T) : Amp :=
  (drift L f w).solve t g

public theorem send_init (t L f w g x) : send t L f w g (X.cons t x) = g x :=
  Ride.init ..

theorem drift_equation {L : Eqn} {f : X 4 → ℝ} {w a : Amp} {x : X 4}
    (h : (drift L f w).equation a x)
    (hne : stream L f x 0 ≠ 0) :
    transport L f a x = w x := by
  have e : stream L f x 0 • X.cons 1 ((drift L f w).v x) = stream L f x := by
    apply X.ext_tail
    · simp
    · simp [drift, smul_smul, hne]
  rw [transport, ← e, map_smul, h]
  dsimp only [drift]
  rw [smul_smul, smul_smul, mul_inv_cancel₀ (mul_ne_zero (by norm_num) hne),
    one_smul, sub_add_cancel]

/-- The amplitude satisfies the inhomogeneous transport equation. -/
public theorem send_ok [CompleteSpace P] {L : P → Eqn} {f : P → X 4 → ℝ}
    {w : P → Amp} {g : P → X 3 → T} {z : P × X 3} {t : ℝ}
    (hk : 1 ≤ k) (hl : Here k L (join t z))
    (hf : Here (k+2) f (join t z))
    (hw : Live D k w (join t z))
    (hg : Live D k g z)
    (hne : stream (L z.1) (f z.1) (X.cons t z.2) 0 ≠ 0) :
    Live D k (fun p => send t (L p) (f p) (w p) (g p)) (join t z) ∧
    ∀ᶠ y in 𝓝 (join t z),
      transport (L y.1) (f y.1) (send t (L y.1) (f y.1) (w y.1) (g y.1)) y.2 = w y.1 y.2 := by
  have hs := hl.stream (hf.lower (by omega))
  have h0 := hs.entry 0
  refine (Ride.run (R := fun p => drift (L p) (f p) (w p))
    (t := t) hk ?_ ?_ ?_ hg).imp id fun he =>
      (he.and (h0.continuousAt.eventually_ne hne)).mono fun _ ⟨a, b⟩ => drift_equation a b
  · exact ((h0.inv hne).smul (hs.thenPost X.contDiff_tail.contDiffAt) : _)
  · intro v
    have hp : CAt k Prod.fst (join t z, v) := contDiffAt_fst
    exact ((((CAt.const (2:ℝ)).mul (hp.thenPost h0)).inv
      (mul_ne_zero (by norm_num) hne)).smul
      ((hp.thenPost hw.reg).sub (reaction_reg hl hf v)) : _)
  · intro edge
    filter_upwards [hw.edge edge] with y hy
    change w y.1 y.2 = 0 at hy
    simp [drift, hy, reaction_zero]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Control.Pulse
