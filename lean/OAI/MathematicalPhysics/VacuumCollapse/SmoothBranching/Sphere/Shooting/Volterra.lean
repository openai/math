module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.UnitInterval
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManFilterTools
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Volterra solver and damping calculus for radial shooting (SB Xb1)

Two ingredients of our analysis of spherical shots.

* A path-space solver `Volterra`, useful for the integro-differential systems
  coming from transport and Einstein.
* Smooth damping as a path functional (`Damp.cdD`), allowing us in turn to
  apply the solver through horizons. In particular the conclusion is joint in
  parameters, even through a marginal horizon that can split or clear. The
  same extension technique will help regularize the radial gas profile
  (`angular` via `Perspective`).

## Solver


We use an endpoint-history formulation to get joint smoothness in parameters
**and time** by the implicit function theorem. A velocity at `t` may depend
on the path `H : s ↦ u (ts)` on [0,1]. If this is a smooth function of the
triple of parameter, time, and continuous path (in a neighborhood of the
actual trajectory), then the solution and its endpoint history are smooth.

* `Hist`: endpoint history triple; `pre`: restriction/reparametrization to
  a fraction of the elapsed time (either orientation); `accum`: integrating
  an endpoint function over that time. Smooth calculus for these functionals.
* `Volterra` problem. `Reach` = existence up to given time, `arg` = solution
  endpoint history, `value` = solution endpoint. Unique, open existence domain,
  joint smoothness, ODE; extension to terminal time under a speed bound and
  admissibility at the limit.
* `Clock` changes the independent variable to a time with nonnegative speed
  (which can occasionally be zero, at singularities).

The derivative needed for IFT has the form identity minus a causal operator
followed by integration. The latter composition has summable powers (ordinary
Volterra factorial estimates). IFT uniqueness upgrades to uniqueness without
a closeness assumption, by restricting to prefixes of the solutions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Shooting

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff unitInterval FastInstances FastInstances.Normed

section

variable {P E F : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ}

-- Here and in similar calculus files we opt in to preferring instances from
-- normed groups, for instance-cost/diamond reasons.

namespace Normed

@[reducible] scoped instance (priority := 1010) normedC {K : Type} [TopologicalSpace K] [CompactSpace K] :
    NormedSpace ℝ C(K,E) := by infer_instance

@[reducible] scoped instance (priority := 1011) topo : TopologicalSpace E :=
  by infer_instance

end Normed
open scoped Normed

/-- A formulation of the implicit function theorem used below. -/
lemma implicit [CompleteSpace P] [CompleteSpace E]
    {f : P × E → E} {p : P} {x : E}
    (hn : 0 < n) (cf : ContDiffAt ℝ n f (p,x))
    (hi : (fderiv ℝ (fun y => f (p,y)) x).IsInvertible) :
    ∃ g : P → E, g p = x ∧ ContDiffAt ℝ n g p ∧
      (∀ᶠ u in 𝓝 p, f (u, g u) = f (p,x)) ∧
      (∀ᶠ z in 𝓝 (p,x), f z = f (p,x) ↔ g z.1 = z.2) := by
  have hn' : (n : ℕ∞ω) ≠ 0 := by exact_mod_cast hn.ne'
  have hd : HasFDerivAt (fun y => (p,y)) (.inr ℝ P E) x :=
    (hasFDerivAt_const p x).prodMk (hasFDerivAt_id x)
  change (fderiv ℝ (f ∘ Prod.mk p) x).IsInvertible at hi
  rw [((cf.differentiableAt hn').hasFDerivAt.comp x hd).fderiv] at hi
  exact ⟨_, cf.implicitFunction_apply_self hn' hi, cf.contDiffAt_implicitFunction hn' hi,
    cf.eventually_apply_implicitFunction hn' hi,
    cf.eventually_apply_eq_iff_implicitFunction hn' hi⟩

/-! ### Paths -/

def clip : ℝ → I := projIcc _ _ zero_le_one

lemma continuous_clip : Continuous clip := continuous_projIcc

@[simp] lemma clip_coe (s : I) : clip s = s := projIcc_of_mem _ s.property

lemma coe_clip {s : ℝ} (hs : s ∈ I) : (clip s : ℝ) = s :=
  congrArg Subtype.val (clip_coe ⟨s,hs⟩)

def intI (f : I → E) (s : I) : E := ∫ u in (0:ℝ)..s, f (clip u)

/-- Convert an interval from zero to an `I` integral. -/
lemma intI_mul (f : ℝ → E) (t : ℝ) (s : I) :
    t • intI (fun u => f (t * u)) s = ∫ r in (0:ℝ)..t*s, f r := by
  have eq : intI (fun u => f (t * u)) s = ∫ r in (0:ℝ)..s, f (t*r) := by
    refine intervalIntegral.integral_congr ?_
    rw [uIcc_of_le s.property.1]
    intro r hr
    dsimp only
    rw [coe_clip ⟨hr.1, hr.2.trans s.property.2⟩]
  rw [eq, intervalIntegral.smul_integral_comp_mul_left, mul_zero]

lemma intI_seg (f : I → E) (s : I) :
    (s:ℝ) • intI (fun u => f (s*u)) 1 = intI f s := by
  have : (fun u => f (s*u)) = (fun u : I => f (clip ((s:ℝ) * u))) :=
    funext fun u => congrArg f (clip_coe (s*u)).symm
  rw [this, intI_mul (fun x => f (clip x)), show ((1:I):ℝ) = 1 from rfl, mul_one]
  rfl

/-- Primitive on the unit interval, as a continuous linear operator. -/
def intIL : C(I,E) →L[ℝ] C(I,E) := by
  have hi (H : C(I,E)) (a b : ℝ) :=
    (H.continuous.comp continuous_clip).intervalIntegrable (μ := volume) a b
  let L : C(I,E) →ₗ[ℝ] C(I,E) :=
    { toFun := fun H => ⟨intI H, (intervalIntegral.continuous_primitive
        (hi H) 0).comp continuous_subtype_val⟩
      map_add' := fun H K => ContinuousMap.ext fun _ =>
        intervalIntegral.integral_add (hi H _ _) (hi K _ _)
      map_smul' := fun c H => ContinuousMap.ext fun _ =>
        intervalIntegral.integral_smul c (fun u => H (clip u)) }
  refine L.mkContinuous 1 fun H => ?_
  rw [one_mul]
  refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun s => ?_
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun u => H (clip u)) (fun _ _ => H.norm_coe_le_norm _)).trans ?_
  rw [sub_zero, abs_of_nonneg s.property.1]
  exact mul_le_of_le_one_right (norm_nonneg H) s.property.2

lemma intIL_apply (H : C(I,E)) (s : I) : intIL H s = intI H s := rfl

lemma evalC {K : Type} [TopologicalSpace K] [CompactSpace K]
    {f : P → C(K,E)} {p : P} (k : K) (h : ContDiffAt ℝ n f p) :
    ContDiffAt ℝ n (fun r => f r k) p :=
  (ContinuousMap.evalCLM ℝ k : C(K,E) →L[ℝ] E).contDiff.contDiffAt.comp _ h

/-! ### Prefix operators -/

/-- Input type for endpoint functions: `((parameter,time), history)`. -/
abbrev Hist (P E : Type) [TopologicalSpace E] := (P × ℝ) × C(I,E)

namespace Hist

section
variable {P E : Type} [TopologicalSpace E]

def pre (z : Hist P E) (s : I) : Hist P E :=
  ((z.1.1, z.1.2 * s), ⟨fun u => z.2 (s*u), z.2.continuous.comp (continuous_const.mul continuous_id)⟩)

def last (z : Hist P E) : E := z.2 1

variable (z : Hist P E) (s : I)

@[simp] lemma last_pre : (z.pre s).last = z.2 s := congrArg z.2 (mul_one s)
@[simp] lemma pre_p : (z.pre s).1.1 = z.1.1 := rfl
@[simp] lemma pre_time : (z.pre s).1.2 = z.1.2 * s := rfl

@[simp] lemma pre_one : z.pre 1 = z :=
  Prod.ext (Prod.ext rfl (mul_one z.1.2)) (ContinuousMap.ext fun u => congrArg z.2 (one_mul u))

lemma pre_pre (u : I) : (z.pre s).pre u = z.pre (s*u) :=
  Prod.ext (Prod.ext rfl (mul_assoc _ _ _))
    (ContinuousMap.ext fun _ => congrArg z.2 (mul_assoc _ _ _).symm)
end

lemma cdLast {z : Hist P E} : ContDiffAt ℝ n last z := evalC 1 contDiffAt_snd

omit [NormedSpace ℝ P] [NormedSpace ℝ E] in
lemma continuous_pre : Continuous (fun r : Hist P E × I => r.1.pre r.2) := by
  refine (continuous_fst.fst.fst.prodMk (continuous_fst.fst.snd.mul
    (continuous_subtype_val.comp continuous_snd))).prodMk ?_
  exact ContinuousMap.continuous_of_continuous_uncurry _
    (continuous_fst.fst.snd.eval (continuous_fst.snd.mul continuous_snd))

def preL : Hist P E →L[ℝ] C(I, Hist P E) where
  toFun z := ⟨z.pre, continuous_pre.comp (continuous_const.prodMk continuous_id)⟩
  map_add' _ _ := ContinuousMap.ext fun _ => Prod.ext (Prod.ext rfl (add_mul ..)) rfl
  map_smul' _ _ := ContinuousMap.ext fun _ => Prod.ext (Prod.ext rfl (mul_assoc ..)) rfl
  cont := ContinuousMap.continuous_of_continuous_uncurry _ continuous_pre

/-- Lift an endpoint function to a path. -/
def path (g : Hist P E → F) (z : Hist P E) : C(I,F) := nem g (preL z)

variable {g : Hist P E → F} {z : Hist P E}

lemma cdPath (hg : ∀ s, ContDiffAt ℝ n g (z.pre s)) :
    ContDiffAt ℝ n (path g) z :=
  (contDiffAt_nem (γ := preL z) hg (by simp)).comp z (preL (P := P) (E := E)).contDiff.contDiffAt

omit [NormedSpace ℝ F] in
lemma path_eval (hg : ∀ s, ContinuousAt g (z.pre s)) (s : I) :
    path g z s = g (z.pre s) :=
  nem_apply_of_continuousAt hg s

/-- Accumulate an endpoint velocity. -/
def accum (g : Hist P E → F) (z : Hist P E) : F :=
  z.1.2 • intI (fun u => g (z.pre u)) 1

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedSpace ℝ E] in
lemma accum_pre (g : Hist P E → F) (z : Hist P E) (s : I) :
    accum g (z.pre s) = z.1.2 • intI (fun u => g (z.pre u)) s := by
  simp only [accum, pre_time, pre_pre, mul_smul,
    intI_seg (fun u => g (z.pre u)) s]

lemma accum_pre' (hg : ∀ s, ContinuousAt g (z.pre s)) (s : I) :
    accum g (z.pre s) = z.1.2 • intIL (path g z) s := by
  rw [accum_pre, intIL_apply, funext (path_eval hg)]

lemma ev_pre {p : Hist P E → Prop}
    (h : ∀ s, ∀ᶠ w in 𝓝 (z.pre s), p w) :
    ∀ᶠ w in 𝓝 z, ∀ s, p (w.pre s) :=
  preL.continuous.continuousAt.eventually (eventually_all_path₀ (γ := preL z) h)

lemma cdAccum (hg : ∀ s, ContDiffAt ℝ n g (z.pre s)) :
    ContDiffAt ℝ n (accum g) z := by
  refine (contDiffAt_fst.snd.smul (evalC 1
    ((intIL (E := F)).contDiff.contDiffAt.comp _ (cdPath hg)))).congr_of_eventuallyEq ?_
  filter_upwards [ev_pre (fun s => (hg s).eventually (by simp))] with w hw
  simpa only [pre_one] using! accum_pre' (fun s => (hw s).continuousAt) 1

end Hist

/-! ### Invertibility on the path variable -/

private lemma invSum (L : F →L[ℝ] F) (h : Summable (fun n : ℕ => L ^ n)) :
    (1 - L).IsInvertible :=
  ⟨ContinuousLinearEquiv.ofUnit
    ⟨1-L, _, h.one_sub_mul_tsum_pow, h.tsum_pow_mul_one_sub⟩, rfl⟩

private lemma invPath [CompleteSpace E] (B : C(I,E) →L[ℝ] C(I,E))
    {K : ℝ} (hK : 0 ≤ K)
    (hB : ∀ (d : C(I,E)) (s : I) (c : ℝ), 0 ≤ c →
      (∀ u : I, (u:ℝ) ≤ s → ‖d u‖ ≤ c) → ‖B d s‖ ≤ K*c) :
    (1 - intIL.comp B).IsInvertible := by
  apply invSum
  let L := intIL.comp B
  suffices bd : ∀ d : C(I,E), ∀ n : ℕ, ∀ s : I,
      ‖(L^n) d s‖ ≤ K^n / n.factorial * ‖d‖ * (s:ℝ)^n by
    apply (Real.summable_pow_div_factorial K).of_norm_bounded
    intro n
    refine (L^n).opNorm_le_bound (by positivity) fun d =>
      (ContinuousMap.norm_le _ (by positivity)).mpr fun s =>
        (bd d n s).trans (mul_le_of_le_one_right (by positivity)
          (pow_le_one₀ s.property.1 s.property.2))
  intro d n
  induction n with
  | zero =>
    intro s
    simp only [Nat.factorial_zero, Nat.cast_one, pow_zero, div_one, one_mul, mul_one]
    exact d.norm_coe_le_norm s
  | succ n ih =>
    intro s
    rw [pow_succ' L]
    let g (x : ℝ) := K * (K^n / n.factorial * ‖d‖ * x^n)
    let f (x : ℝ) := K^(n+1) / (n+1).factorial * ‖d‖ * x^(n+1)
    have df (x : ℝ) : HasDerivAt f (g x) x := by
      convert! (hasDerivAt_pow (n+1) x).const_mul (K^(n+1)/(n+1).factorial * ‖d‖) using 1
      simp only [g, Nat.factorial_succ, Nat.add_sub_cancel, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one, pow_succ]
      field_simp
    have f0 : f 0 = 0 := by simp [f]
    have gi : IntervalIntegrable g volume 0 s :=
      (continuous_const.mul (continuous_const.mul (continuous_id.pow n))).intervalIntegrable _ _
    change ‖∫ x in (0:ℝ)..s, B ((L^n) d) (clip x)‖ ≤ f s
    have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => df x) gi
    rw [f0, sub_zero] at e
    rw [← e]
    refine intervalIntegral.norm_integral_le_of_norm_le s.property.1
      (.of_forall fun x hx => ?_) gi
    have hx0 := hx.1
    refine hB _ _ _ (by positivity) fun u hu => (ih u).trans ?_
    rw [coe_clip ⟨hx.1.le,hx.2.trans s.property.2⟩] at hu
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ u.property.1 hu n) (by positivity)

open Hist

/-- Linearized lift of an endpoint velocity, restricted to path perturbations. -/
private def liftD (A : C(I, Hist P E →L[ℝ] E)) : C(I,E) →L[ℝ] C(I,E) :=
  nemCLM A ∘L preL ∘L .inr ℝ (P × ℝ) C(I,E)

private lemma invLiftD [CompleteSpace E] (A : C(I, Hist P E →L[ℝ] E)) (t : ℝ) :
    (1 - intIL.comp (t • liftD A)).IsInvertible := by
  apply invPath _ (mul_nonneg (norm_nonneg t) (norm_nonneg A))
  intro d s c hc h
  let v := Hist.pre (P := P) (0,d) s
  change ‖t • A s v‖ ≤ _
  rw [norm_smul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((A s).le_of_opNorm_le_of_le (A.norm_coe_le_norm s)
    (show ‖v‖ ≤ c from ?_)) (norm_nonneg _)
  have h0 : v.1 = 0 := Prod.ext rfl (zero_mul _)
  rw [← Prod.eta (p := v), Prod.norm_mk, h0, norm_zero]
  exact max_le hc ((v.2.norm_le hc).mpr fun u =>
    h (s*u) (mul_le_of_le_one_right s.property.1 u.property.2))

private lemma path_deriv {g : Hist P E → E} {z : Hist P E}
    (h : ∀ s, ContDiffAt ℝ 1 g (z.pre s)) :
    ∃ A : C(I, Hist P E →L[ℝ] E),
      HasFDerivAt (fun H => path g (z.1,H)) (liftD A) z.2 := by
  have hd : HasFDerivAt (fun H => (z.1,H)) (.inr ℝ (P × ℝ) C(I,E)) z.2 :=
    (hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2)
  have hpre := (preL (P := P) (E := E)).hasFDerivAt.comp _ hd
  exact ⟨_, (hasFDerivAt_nem (γ := preL z) h).comp z.2 hpre⟩

/-! ### The solver -/

/-- Velocity, initial data and an admissibility predicate. The last is tested
on all prefixes. -/
structure Volterra (n : ℕ) (P E : Type)
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  velocity : Hist P E → E
  init : P → E
  ok : Hist P E → Prop
  order : 0 < n
  cdVelocity {z : Hist P E} : (∀ s, ok (z.pre s)) → ContDiffAt ℝ n velocity z
  cdInit {z : Hist P E} : (∀ s, ok (z.pre s)) → ContDiffAt ℝ n init z.1.1
  evOk {z : Hist P E} : (∀ s, ok (z.pre s)) → ∀ᶠ w in 𝓝 z, ok w

namespace Volterra

variable (v : Volterra n P E)

def Good (z : Hist P E) : Prop := ∀ s, v.ok (z.pre s)

/-- Admissible solution on a segment. -/
structure Sol (z : Hist P E) : Prop where
  good : v.Good z
  eqn (s : I) : z.2 s = v.init z.1.1 + accum v.velocity (z.pre s)

private def res (z : Hist P E) : C(I,E) :=
  z.2 - intIL (z.1.2 • path v.velocity z) - pathConstL _ (v.init z.1.1)

variable {v} {z : Hist P E}

lemma Good.pre (hz : v.Good z) (s : I) : v.Good (z.pre s) := by
  intro u
  rw [pre_pre]
  exact hz _

lemma Good.ok (hz : v.Good z) : v.ok z := by simpa only [pre_one] using hz 1

lemma Good.eventually (hz : v.Good z) : ∀ᶠ w in 𝓝 z, v.Good w :=
  ev_pre (fun s => v.evOk (hz.pre s))

lemma Sol.pre (hz : v.Sol z) (s : I) : v.Sol (z.pre s) := by
  refine ⟨hz.good.pre s, fun u => ?_⟩
  rw [pre_pre]
  exact hz.eqn _

private lemma Good.sol_iff (hz : v.Good z) : v.Sol z ↔ v.res z = 0 := by
  rw [res, sub_eq_zero, sub_eq_iff_eq_add, map_smul, ContinuousMap.ext_iff]
  change _ ↔ ∀ s, z.2 s = v.init z.1.1 + z.1.2 • intIL _ s
  simp_rw [← accum_pre' (fun s => (v.cdVelocity (hz.pre s)).continuousAt)]
  exact ⟨Sol.eqn, fun he => ⟨hz,he⟩⟩

private lemma Good.cd (hz : v.Good z) : ContDiffAt ℝ n v.res z :=
  (contDiffAt_snd.sub ((intIL (E := E)).contDiff.contDiffAt.comp _
    (contDiffAt_fst.snd.smul (cdPath fun s => v.cdVelocity (hz.pre s))))).sub
    ((pathConstL (E := E) I).contDiff.contDiffAt.comp _
      ((v.cdInit hz).comp z (f := fun z => z.1.1) contDiffAt_fst.fst))

private lemma Sol.localSol [CompleteSpace P] [CompleteSpace E] (hz : v.Sol z) :
    ∃ g : P × ℝ → C(I,E), ContDiffAt ℝ n g z.1 ∧
      (∀ᶠ r in 𝓝 z.1, v.Sol (r,g r)) ∧
      (∀ᶠ w : Hist P E in 𝓝 z, v.Sol w → g w.1 = w.2) := by
  have hn : (1 : ℕ∞ω) ≤ n := by exact_mod_cast (show 1 ≤ n from v.order)
  obtain ⟨A,dA⟩ := path_deriv (fun s => (v.cdVelocity (hz.good.pre s)).of_le hn)
  have hd : HasFDerivAt (fun H => v.res (z.1,H))
      (1 - intIL.comp (z.1.2 • liftD A)) z.2 :=
    ((hasFDerivAt_id z.2).sub
      ((intIL (E := E)).hasFDerivAt.comp _ (dA.const_smul z.1.2))).sub_const
      (pathConstL _ (v.init z.1.1))
  have hi : (fderiv ℝ (fun H => v.res (z.1,H)) z.2).IsInvertible := by
    rw [hd.fderiv]
    exact invLiftD ..
  obtain ⟨g,hg,cg,hsol,huniq⟩ := implicit v.order hz.good.cd hi
  have hr : v.res z = 0 := hz.good.sol_iff.mp hz
  have hc : Tendsto (fun r => (r,g r)) (𝓝 z.1) (𝓝 z) :=
    tendsto_id.prodMk_nhds (hg ▸ cg.continuousAt.tendsto)
  refine ⟨g,cg,?_,?_⟩
  · filter_upwards [hsol,hc.eventually hz.good.eventually] with r he h
    exact h.sol_iff.mpr (he.trans hr)
  · exact huniq.mono fun w he h => he.mp ((h.good.sol_iff.mp h).trans hr.symm)

lemma Sol.start (hz : v.Sol z) : z.2 0 = v.init z.1.1 := by
  rw [hz.eqn 0, accum, pre_time, show ((0:I):ℝ) = 0 by rfl, mul_zero, zero_smul, add_zero]

lemma Sol.unique [CompleteSpace P] [CompleteSpace E] {w : Hist P E}
    (hz : v.Sol z) (hw : v.Sol w) (he : z.1 = w.1) : z = w := by
  have he' (s : I) : (z.pre s).1 = (w.pre s).1 := by simp only [Hist.pre, he]
  have ca : Continuous z.pre := (preL z).continuous
  have cb : Continuous w.pre := (preL w).continuous
  have cc : IsClopen {s | z.pre s = w.pre s} := by
    refine ⟨isClosed_eq ca cb, isOpen_iff_mem_nhds.mpr fun s (hs : z.pre s = w.pre s) => ?_⟩
    obtain ⟨g,_,_,h⟩ := (hz.pre s).localSol
    filter_upwards [ca.continuousAt.eventually h, cb.continuousAt.eventually (hs ▸ h)] with t ha hb
    exact Prod.ext (he' t) ((ha (hz.pre t)).symm.trans ((congrArg g (he' t)).trans (hb (hw.pre t))))
  have e0 : z.pre 0 = w.pre 0 := Prod.ext (he' 0) (ContinuousMap.ext fun u => by
    change z.2 (0*u) = w.2 (0*u)
    rw [zero_mul, hz.start, hw.start, he])
  have e1 : z.pre 1 = w.pre 1 := (cc.eq_univ ⟨0,e0⟩).ge (mem_univ 1)
  simpa only [pre_one] using e1

variable (v)

def Reach (p : P) (t : ℝ) := ∃ H, v.Sol ((p,t),H)

def arg (p : P) (t : ℝ) : Hist P E :=
  ((p,t), Classical.epsilon (fun H => v.Sol ((p,t),H)))

def value (p : P) (t : ℝ) := (v.arg p t).last

def start (p : P) : Hist P E := ((p,0), ContinuousMap.const _ (v.init p))

@[simp] lemma arg_p (p : P) (t : ℝ) : (v.arg p t).1.1 = p := rfl
@[simp] lemma arg_t (p : P) (t : ℝ) : (v.arg p t).1.2 = t := rfl

variable {v} {p : P} {t : ℝ}

lemma Sol.reach (hz : v.Sol z) : v.Reach z.1.1 z.1.2 := ⟨z.2, hz⟩

lemma sol_zero (h : v.ok (v.start p)) : v.Sol (v.start p) := by
  have he (s : I) : (v.start p).pre s = v.start p :=
    Prod.ext (Prod.ext rfl (zero_mul _)) rfl
  refine ⟨fun s => (he s).symm ▸ h, fun s => ?_⟩
  rw [he, accum, show (v.start p).1.2 = 0 by rfl, zero_smul, add_zero]
  rfl

lemma reach_zero (h : v.ok (v.start p)) : v.Reach p 0 := (sol_zero h).reach

lemma Reach.sol (h : v.Reach p t) : v.Sol (v.arg p t) := Classical.epsilon_spec h

lemma Reach.ok (h : v.Reach p t) : v.ok (v.arg p t) := h.sol.good.ok

lemma Reach.mul (h : v.Reach p t) (s : I) : v.Reach p (t*s) := (h.sol.pre s).reach

lemma Reach.value_zero (h : v.Reach p 0) : v.value p 0 = v.init p := by
  rw [value, Hist.last, h.sol.eqn, pre_one, accum, arg_t, zero_smul, add_zero, arg_p]

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Shooting.seg_mul {x : ℝ} (hx : x ∈ uIcc 0 t) :
    ∃ s : I, x = t * s := by
  rw [← segment_eq_uIcc, segment_eq_image] at hx
  obtain ⟨s,hs,rfl⟩ := hx
  exact ⟨⟨s,hs⟩, by simp [mul_comm]⟩

lemma Reach.seg (h : v.Reach p t) {x : ℝ} (hx : x ∈ uIcc 0 t) : v.Reach p x := by
  obtain ⟨s,rfl⟩ := seg_mul hx
  exact h.mul s

lemma Reach.early (h : v.Reach p t) {x : ℝ} (h0 : 0 ≤ x) (hx : x ≤ t) : v.Reach p x :=
  h.seg (Icc_subset_uIcc ⟨h0,hx⟩)

variable [CompleteSpace P] [CompleteSpace E]

lemma Sol.arg (hz : v.Sol z) : v.arg z.1.1 z.1.2 = z :=
  hz.reach.sol.unique hz rfl

lemma Reach.arg_pre (h : v.Reach p t) (s : I) : (v.arg p t).pre s = v.arg p (t*s) :=
  (h.sol.pre s).arg.symm

lemma Reach.arg_eval (h : v.Reach p t) (s : I) : (v.arg p t).2 s = v.value p (t*s) := by
  rw [value, ← h.arg_pre, last_pre]

lemma Reach.eventually (h : v.Reach p t) :
    ∀ᶠ r in 𝓝 (p,t), v.Reach r.1 r.2 := by
  obtain ⟨_,_,hg,_⟩ := h.sol.localSol
  exact hg.mono fun _ h => h.reach

lemma Reach.eventually_t (h : v.Reach p t) : ∀ᶠ x in 𝓝 t, v.Reach p x :=
  (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually h.eventually

lemma Reach.cdArg (h : v.Reach p t) :
    ContDiffAt ℝ n (Function.uncurry v.arg) (p,t) := by
  obtain ⟨g,cg,hg,_⟩ := h.sol.localSol
  exact (contDiffAt_id.prodMk cg).congr_of_eventuallyEq (hg.mono fun _ h => h.arg)

lemma Reach.contArg (h : v.Reach p t) : ContinuousAt (v.arg p) t :=
  h.cdArg.continuousAt.comp (continuousAt_const.prodMk_nhds continuousAt_id)

lemma Reach.cdValue (h : v.Reach p t) :
    ContDiffAt ℝ n (Function.uncurry v.value) (p,t) :=
  cdLast.comp _ h.cdArg

lemma Reach.accum_eq (h : v.Reach p t) (g : Hist P E → F) :
    accum g (v.arg p t) = ∫ x in (0:ℝ)..t, g (v.arg p x) := by
  simp_rw [accum, h.arg_pre, arg_t]
  rw [intI_mul (fun x => g (v.arg p x)), show ((1:I):ℝ) = 1 by rfl, mul_one]

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Shooting.int_deriv [CompleteSpace F] {g : ℝ → F} {a b : ℝ}
    (hg : ContinuousOn g (uIcc a b))
    (hb : ∀ᶠ x in 𝓝 b, ContinuousAt g x) :
    HasDerivAt (fun y => ∫ x in a..y, g x) (g b) b := by
  refine intervalIntegral.integral_hasDerivAt_right hg.intervalIntegrable ?_ hb.self_of_nhds
  obtain ⟨u,hu,ou,h⟩ := mem_nhds_iff.mp hb
  exact ContinuousOn.stronglyMeasurableAtFilter ou (fun x hx =>
    (show ContinuousAt g x from hu hx).continuousWithinAt) b h

lemma Reach.dAccum [CompleteSpace F] (h : v.Reach p t) {g : Hist P E → F}
    (hg : ∀ s, ContDiffAt ℝ n g ((v.arg p t).pre s)) :
    HasDerivAt (fun x => accum g (v.arg p x)) (g (v.arg p t)) t := by
  refine (int_deriv (a := 0) (b := t) (g := fun x => g (v.arg p x)) ?_ ?_).congr_of_eventuallyEq
    (h.eventually_t.mono fun _ h => h.accum_eq g)
  · intro x hx
    obtain ⟨s,rfl⟩ := seg_mul hx
    have hc := hg s
    rw [h.arg_pre] at hc
    exact (hc.continuousAt.comp (h.mul s).contArg).continuousWithinAt
  · have hc := hg 1
    rw [pre_one] at hc
    filter_upwards [h.eventually_t, h.contArg.eventually (hc.eventually (by simp))]
      with x hx hg
    exact hg.continuousAt.comp hx.contArg

lemma Reach.deriv (h : v.Reach p t) : HasDerivAt (v.value p) (v.velocity (v.arg p t)) t := by
  have d := h.dAccum (fun s => v.cdVelocity (h.sol.good.pre s))
  refine (d.const_add (v.init p)).congr_of_eventuallyEq ?_
  exact h.eventually_t.mono fun x hx => by rw [value, Hist.last, hx.sol.eqn, pre_one, arg_p]

/-! ### Continuation -/

/-- If the speed is bounded toward a terminal time, the solver arguments tend
to a limiting history. Checking admissibility there suffices to continue. -/
structure Limit (v : Volterra n P E) (p : P) (T : ℝ) (z : Hist P E) : Prop where
  pos : 0 < T
  fst : z.1 = (p,T)
  reach : ∀ x ∈ Ico 0 T, v.Reach p x
  tendsto : Tendsto (v.arg p) (𝓝[<] T) (𝓝 z)

variable {T : ℝ}

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Shooting.uc_limit {X : Type} [UniformSpace X] [CompleteSpace X]
    {f : ℝ → X} (hT : 0 < T) (h : UniformContinuousOn f (Ico 0 T)) :
    ∃ x, Tendsto f (𝓝[<] T) (𝓝 x) := by
  suffices hc : Cauchy (map f (𝓝[<] T)) from ⟨_, hc.le_nhds_lim⟩
  have hc : Cauchy (𝓝[<] T) := cauchy_nhds.mono nhdsWithin_le_nhds
  exact cauchy_map_iff.mpr ⟨hc.1, Tendsto.mono_left h (le_inf hc.2
    (le_principal_iff.mpr (prod_mem_prod (Ico_mem_nhdsLT hT) (Ico_mem_nhdsLT hT))))⟩

lemma exists_limit (hT : 0 < T) (hr : ∀ x ∈ Ico 0 T, v.Reach p x)
    (hb : ∃ B, ∀ x ∈ Ico 0 T, ‖v.velocity (v.arg p x)‖ ≤ B) :
    ∃ z, v.Limit p T z := by
  obtain ⟨B,hB⟩ := hb
  have hv : LipschitzOnWith B.toNNReal (v.value p) (Ico 0 T) :=
    (convex_Ico ..).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun x hx => (hr x hx).deriv.hasDerivWithinAt)
      (fun x hx => NNReal.coe_le_coe.mp ((hB x hx).trans (le_max_left B 0)))
  have hH : LipschitzOnWith B.toNNReal (fun x => (v.arg p x).2) (Ico 0 T) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy =>
      (ContinuousMap.dist_le (by positivity)).mpr fun s => ?_
    rw [(hr _ hx).arg_eval, (hr _ hy).arg_eval]
    have hm {x : ℝ} (hx : x ∈ Ico 0 T) : x * s ∈ Ico 0 T :=
      ⟨mul_nonneg hx.1 s.property.1, (mul_le_of_le_one_right hx.1 s.property.2).trans_lt hx.2⟩
    refine (hv.dist_le_mul _ (hm hx) _ (hm hy)).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [Real.dist_eq, Real.dist_eq, ← sub_mul, abs_mul, abs_of_nonneg s.property.1]
    exact mul_le_of_le_one_right (abs_nonneg _) s.property.2
  obtain ⟨H,cH⟩ := uc_limit hT hH.uniformContinuousOn
  exact ⟨((p,T),H), hT, rfl, hr,
    (tendsto_const_nhds.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)).prodMk_nhds cH⟩

lemma Limit.early (h : v.Limit p T z) {s : I} (hs : (s:ℝ) < 1) :
    v.Sol (z.pre s) := by
  have hr := h.reach (T*s) ⟨mul_nonneg h.pos.le s.property.1,
    mul_lt_of_lt_one_right h.pos hs⟩
  have ha := hr.contArg.tendsto.comp
    ((show Tendsto id (𝓝[<] T) (𝓝 T) from tendsto_id.mono_left nhdsWithin_le_nhds).mul_const (s:ℝ))
  have hb : Tendsto (fun x => (v.arg p x).pre s) (𝓝[<] T) (𝓝 (z.pre s)) :=
    ((preL (P := P) (E := E)).continuous.continuousAt.tendsto.comp h.tendsto).eval tendsto_const_nhds
  have he : z.pre s = v.arg p (T*s) :=
    tendsto_nhds_unique (hb.congr' (eventually_mem_set.mpr (Ico_mem_nhdsLT h.pos) |>.mono
      fun x hx => (h.reach _ hx).arg_pre s)) ha
  exact he ▸ hr.sol

lemma Limit.extend (h : v.Limit p T z) (hok : v.ok z) : v.Reach p T := by
  have hg : v.Good z := by
    intro s
    rcases s.property.2.lt_or_eq with hs|hs
    · exact (h.early hs).good.ok
    · rwa [show s = 1 from Subtype.ext hs, pre_one]
  have hz : v.Sol z := by
    refine hg.sol_iff.mpr (tendsto_nhds_unique
      (hg.cd.continuousAt.tendsto.comp h.tendsto) (tendsto_const_nhds.congr' ?_))
    filter_upwards [Ico_mem_nhdsLT h.pos] with x hx
    have hs := (h.reach _ hx).sol
    exact (hs.good.sol_iff.mp hs).symm
  simpa only [h.fst] using hz.reach

end Volterra

/-! ### Inverting a possibly stalled clock -/

lemma implicit_scalar [CompleteSpace P] {f : P × ℝ → ℝ} {p : P} {x d : ℝ}
    (hn : 0 < n) (cf : ContDiffAt ℝ n f (p,x))
    (df : HasDerivAt (fun y => f (p,y)) d x) (hd : d ≠ 0) :
    ∃ g : P → ℝ, g p = x ∧ ContDiffAt ℝ n g p ∧
      (∀ᶠ u in 𝓝 p, f (u, g u) = f (p,x)) ∧
      (∀ᶠ z in 𝓝 (p,x), f z = f (p,x) ↔ g z.1 = z.2) := by
  apply implicit hn cf
  rw [df.hasFDerivAt.fderiv]
  exact ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 d hd), rfl⟩

lemma removable {f g : ℝ → E} {x : ℝ} (hf : ContinuousAt f x)
    (hg : ContinuousAt g x) (hd : ∀ᶠ y in 𝓝[≠] x, HasDerivAt f (g y) y) :
    HasDerivAt f (g x) x := by
  have hd' : DifferentiableOn ℝ f {y | HasDerivAt f (g y) y} :=
    fun y (h : HasDerivAt f (g y) y) => h.differentiableAt.differentiableWithinAt
  have h : Tendsto (deriv f) (𝓝[≠] x) (𝓝 (g x)) :=
    (hg.tendsto.mono_left nhdsWithin_le_nhds).congr' (hd.mono fun _ hy => hy.deriv.symm)
  have hl := hasDerivWithinAt_Iic_of_tendsto_deriv hd' hf.continuousWithinAt
    (nhdsLT_le_nhdsNE x hd) (h.mono_left (nhdsLT_le_nhdsNE x))
  have hr := hasDerivWithinAt_Ici_of_tendsto_deriv hd' hf.continuousWithinAt
    (nhdsGT_le_nhdsNE x hd) (h.mono_left (nhdsGT_le_nhdsNE x))
  exact (hl.union hr).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)

namespace Volterra

variable {v : Volterra n P E} {p : P} {a b t y : ℝ}

lemma ordReach : OrdConnected {t | v.Reach p t} := by
  refine ⟨fun a (ha : v.Reach p a) b (hb : v.Reach p b) t ht => ?_⟩
  rcases le_total t 0 with h|h
  · exact ha.seg (by rw [uIcc_comm]; exact Icc_subset_uIcc ⟨ht.1,h⟩)
  exact hb.early h ht.2

structure Clock (v : Volterra n P E) where
  read : P → ℝ → ℝ
  speed : P → ℝ → ℝ
  cd {p : P} {t : ℝ} : v.Reach p t → ContDiffAt ℝ n (Function.uncurry read) (p,t)
  deriv {p : P} {t : ℝ} : v.Reach p t → HasDerivAt (read p) (speed p t) t
  nonneg {p : P} {t : ℝ} : v.Reach p t → 0 ≤ speed p t
  punctured {p : P} {t : ℝ} : v.Reach p t → ∀ᶠ x in 𝓝[≠] t, 0 < speed p x

namespace Clock

variable (c : Clock v)

def Shows (p : P) (y : ℝ) := ∃ t, v.Reach p t ∧ c.read p t = y

def time (p : P) (y : ℝ) := Classical.epsilon (fun t => v.Reach p t ∧ c.read p t = y)

lemma mono : StrictMonoOn (c.read p) {t | v.Reach p t} := by
  have hm : MonotoneOn (c.read p) {t | v.Reach p t} :=
    monotoneOn_of_hasDerivWithinAt_nonneg ordReach.convex
      (fun _ h => (c.deriv h).continuousAt.continuousWithinAt)
      (fun _ h => (c.deriv (interior_subset (s := {t | v.Reach p t}) h)).hasDerivWithinAt)
      (fun _ h => c.nonneg (interior_subset (s := {t | v.Reach p t}) h))
  intro a ha b hb hab
  by_contra! he
  obtain ⟨t,ht,hpos⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hab)).and
    ((c.punctured ha).filter_mono (nhdsGT_le_nhdsNE a))).exists
  have sub := ordReach.out ha hb
  refine hpos.ne' ((c.deriv (sub (Ioo_subset_Icc_self ht))).unique
    ((hasDerivAt_const t (c.read p a)).congr_of_eventuallyEq ?_))
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with u hu
  exact ((hm (sub hu) hb hu.2).trans he).antisymm (hm ha (sub hu) hu.1)

lemma shows (h : v.Reach p t) : c.Shows p (c.read p t) := ⟨t,h,rfl⟩

variable {c}

lemma Shows.reach (h : c.Shows p y) : v.Reach p (c.time p y) := (Classical.epsilon_spec h).1
lemma Shows.read (h : c.Shows p y) : c.read p (c.time p y) = y := (Classical.epsilon_spec h).2

lemma inv {t : ℝ} (ht : v.Reach p t) (hy : c.read p t = y) : c.time p y = t :=
  let h : c.Shows p y := ⟨_,ht,hy⟩
  c.mono.injOn h.reach ht (h.read.trans hy.symm)

lemma time_read (c : Clock v) (h : v.Reach p t) : c.time p (c.read p t) = t := inv h rfl

lemma between (ha : v.Reach p a) (hb : v.Reach p b)
    (hy : y ∈ Icc (c.read p a) (c.read p b)) :
    c.Shows p y ∧ c.time p y ∈ Icc a b := by
  have sub := ordReach.out ha hb
  obtain ⟨t,ht,rfl⟩ := intermediate_value_Icc ((c.mono.le_iff_le ha hb).mp (hy.1.trans hy.2))
    (fun _ hx => (c.deriv (sub hx)).continuousAt.continuousWithinAt) hy
  exact ⟨c.shows (sub ht), by rwa [c.time_read (sub ht)]⟩

variable [CompleteSpace P] [CompleteSpace E]

private lemma Shows.nbhd (h : c.Shows p y) {U : Set ℝ} (hU : U ∈ 𝓝 (c.time p y)) :
    ∀ᶠ z in 𝓝 (p,y), c.Shows z.1 z.2 ∧ c.time z.1 z.2 ∈ U := by
  obtain ⟨a,b,_,hab,hsub⟩ := exists_Icc_mem_subset_of_mem_nhds (inter_mem hU h.reach.eventually_t)
  rw [← mem_interior_iff_mem_nhds, interior_Icc] at hab; obtain ⟨hat,htb⟩ := hab
  have ha : v.Reach p a := (hsub (left_mem_Icc.mpr (hat.trans htb).le)).2
  have hb : v.Reach p b := (hsub (right_mem_Icc.mpr (hat.trans htb).le)).2
  have h1 := c.mono ha h.reach hat
  have h2 := c.mono h.reach hb htb
  rw [h.read] at h1 h2
  have T (s : ℝ) : Tendsto (fun z => (z.1,s)) (𝓝 (p,y)) (𝓝 (p,s)) :=
    continuousAt_fst.prodMk_nhds tendsto_const_nhds
  filter_upwards [(T a).eventually ha.eventually, (T b).eventually hb.eventually,
    ((c.cd ha).continuousAt.tendsto.comp (T a)).eventually_lt continuousAt_snd h1,
    continuousAt_snd.tendsto.eventually_lt ((c.cd hb).continuousAt.tendsto.comp (T b)) h2]
    with z ha hb h1 h2
  obtain ⟨hs,ht⟩ := between ha hb ⟨h1.le,h2.le⟩
  exact ⟨hs,(hsub ht).1⟩

lemma Shows.eventually (h : c.Shows p y) : ∀ᶠ z in 𝓝 (p,y), c.Shows z.1 z.2 :=
  (h.nbhd univ_mem).mono fun _ hz => hz.1

lemma Shows.contTime (h : c.Shows p y) : ContinuousAt (Function.uncurry c.time) (p,y) :=
  fun _ hu => (h.nbhd hu).mono fun _ hz => hz.2

lemma Shows.cdTime (h : c.Shows p y) (hs : c.speed p (c.time p y) ≠ 0) :
    ContDiffAt ℝ n (Function.uncurry c.time) (p,y) := by
  let f (r : (P × ℝ) × ℝ) := c.read r.1.1 r.2 - r.1.2
  have hf : ContDiffAt ℝ n f ((p,y), c.time p y) :=
    ((c.cd h.reach).comp ((p,y), c.time p y) (f := fun r => (r.1.1,r.2))
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)).sub contDiffAt_fst.snd
  obtain ⟨g,_,cg,_,he⟩ := implicit_scalar v.order hf ((c.deriv h.reach).sub_const y) hs
  refine cg.congr_of_eventuallyEq ?_
  filter_upwards [h.eventually,(tendsto_id.prodMk_nhds h.contTime.tendsto).eventually he]
    with z hz he
  refine (he.mp ?_).symm
  simp only [f, id, Function.uncurry, hz.read, h.read, sub_self]

lemma Shows.eventually_y (h : c.Shows p y) : ∀ᶠ x in 𝓝 y, c.Shows p x :=
  (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually h.eventually

lemma Shows.dTime (h : c.Shows p y) (hs : c.speed p (c.time p y) ≠ 0) :
    HasDerivAt (c.time p) (c.speed p (c.time p y))⁻¹ y :=
  (c.deriv h.reach).of_local_left_inverse
    (h.contTime.comp (continuousAt_const.prodMk_nhds continuousAt_id)) hs
    (h.eventually_y.mono fun _ hx => hx.read)

end Clock
end Volterra
end

open SmoothBranching.Extensions
open scoped RealArith
open scoped Normed

variable {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

/-! ## Smooth extension by rescaling

To extend by zero across a set, look at points approaching the set, and
display the germ there on a small scale. If scaled germs have representatives
tending smoothly to zero, after dividing by enough powers of the scale,
one gets smoothness right through the set.
-/

private def Zoom (n : ℕ) (f : E → F) (x : E) (l : Filter E) : Prop :=
  ∃ (r : E → ℝ) (g : E → E → F),
    (∀ᶠ y in l, 0 < r y ∧ r y ≤ ‖y - x‖ ∧
      ∀ᶠ z in 𝓝 0, f (y + r y • z) = r y ^ (n+1) • g y z) ∧
    TendsCAt n l g (fun _ => (0:F)) 0

private lemma Zoom.small {f : E → F} {x : E} {l : Filter E} (hx : l ≤ 𝓝 x)
    (h : Zoom n f x l) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ y in l, ‖f y‖ ≤ c * ‖y-x‖ := by
  obtain ⟨r,g,hr,hg⟩ := h
  have h1 : ∀ᶠ y in 𝓝 x, ‖y-x‖ ≤ (1:ℝ) :=
    (continuousAt_id.sub continuousAt_const).norm.eventually (ge_mem_nhds (by simp))
  filter_upwards [hr, hx h1, (hg.tendsto_apply tendsto_const_nhds).norm.eventually
    (ge_mem_nhds (by simpa only [norm_zero] using hc))] with y hy h1 hg
  have he := hy.2.2.self_of_nhds
  rw [smul_zero, add_zero] at he
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hy.1 _), mul_comm c, pow_succ]
  exact mul_le_mul ((mul_le_of_le_one_left hy.1.le
    (pow_le_one₀ hy.1.le (hy.2.1.trans h1))).trans hy.2.1) hg (norm_nonneg _) (norm_nonneg _)

private lemma Zoom.deriv {f : E → F} {x : E} {l : Filter E}
    (h : Zoom (n+1) f x l)
    (hf : ∀ᶠ y in l, ∀ᶠ w in 𝓝 y, DifferentiableAt ℝ f w) :
    Zoom n (fderiv ℝ f) x l := by
  obtain ⟨r,g,hr,hg⟩ := h
  rw [Nat.cast_add, Nat.cast_one] at hg
  have ht := hg.fderiv_right le_rfl
  rw [show fderiv ℝ (fun _ : E => (0:F)) = (fun _ => 0) from
    funext fun y => (hasFDerivAt_const _ _).fderiv] at ht
  refine ⟨r,_,?_,ht⟩
  filter_upwards [hf,hr,(hg.eventually_contDiffAt (k := 1) le_add_self (by simp)).curry]
    with y hf hr hg
  refine ⟨hr.1,hr.2.1,?_⟩
  have ha : Tendsto (fun z => y + r y • z) (𝓝 0) (𝓝 y) := by
    simpa only [smul_zero,add_zero] using!
      (tendsto_const_nhds (x := y)).add ((tendsto_id (x := 𝓝 (0:E))).const_smul (r y))
  filter_upwards [ha.eventually hf,hg,eventually_eventually_nhds.mpr hr.2.2] with z df dg he
  have d₁ := df.hasFDerivAt.comp z (((hasFDerivAt_id z).const_smul (r y)).const_add y)
  have d₂ := dg.differentiableAt_one.hasFDerivAt.const_smul (r y ^ (n+1+1))
  have eq := d₁.unique (d₂.congr_of_eventuallyEq he)
  apply smul_right_injective _ hr.1.ne'
  dsimp only
  rw [← mul_smul, ← pow_succ', ← eq]
  exact ContinuousLinearMap.ext fun w => (map_smul _ _ w).symm

private structure ZoomRegion (n : ℕ) (f : E → F) (U S : Set E) : Prop where
  op : IsOpen U
  regular : ∀ x ∈ U, x ∈ S → ContDiffAt ℝ n f x
  zero : ∀ x ∈ U, x ∉ S → f x = 0
  zoom : ∀ x ∈ U, x ∉ S → ∀ u : Ultrafilter E, ↑u ≤ 𝓝 x → S ∈ u → Zoom n f x u

private lemma ZoomRegion.dzero {f : E → F} {U S : Set E} (h : ZoomRegion n f U S)
    {x : E} (hx : x ∈ U) (hx' : x ∉ S) :
    HasFDerivAt f (0 : E →L[ℝ] F) x := by
  rw [hasFDerivAt_iff_isLittleO, h.zero x hx hx', Asymptotics.isLittleO_iff]
  simp only [zero_apply, sub_zero]
  refine fun c hc => ev_ultra fun u hu => ?_
  by_cases hs : S ∈ u
  · exact (h.zoom x hx hx' u hu hs).small hu hc
  · filter_upwards [hu (h.op.mem_nhds hx), u.compl_mem_iff_notMem.mpr hs] with y hy hy'
    rw [h.zero y hy hy', norm_zero]
    positivity

private lemma ZoomRegion.cd {f : E → F} {U S : Set E} (h : ZoomRegion n f U S)
    {x : E} (hx : x ∈ U) : ContDiffAt ℝ n f x := by
  induction n generalizing F with
  | zero =>
    rw [Nat.cast_zero]
    suffices hf : ContDiffOn ℝ 0 f U from hf.contDiffAt (h.op.mem_nhds hx)
    rw [contDiffOn_zero]
    intro y hy
    by_cases hs : y ∈ S
    · exact (h.regular y hy hs).continuousAt.continuousWithinAt
    · exact (h.dzero hy hs).continuousAt.continuousWithinAt
  | succ n ih =>
    have df (y) (hy : y ∈ U) : DifferentiableAt ℝ f y := by
      by_cases hs : y ∈ S
      · exact (h.regular y hy hs).differentiableAt (by simp)
      · exact (h.dzero hy hs).differentiableAt
    rw [Nat.cast_succ, contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨fderiv ℝ f, ⟨U,h.op.mem_nhds hx,fun y hy => (df y hy).hasFDerivAt⟩,
      ih ⟨h.op,?_,fun _ hy hs => (h.dzero hy hs).fderiv,?_⟩⟩
    · exact fun y hy hs => (h.regular y hy hs).fderiv_right (by simp)
    · intro y hy hy' u hu hs
      refine (h.zoom y hy hy' u hu hs).deriv ?_
      filter_upwards [hu (h.op.mem_nhds hy)] with z hz
      filter_upwards [h.op.mem_nhds hz] with w hw using df w hw

/-! ## Damping along paths

For `q' = b`, `q(0) = q₀ > 0`, consider
`D = exp(-∫ a/q)` when `q` stays positive on the unit interval, and cut
it to zero otherwise. As a functional of `(q₀,b,a)`, this is smooth
to high order through a grazing zero, if `a` is positive on zeros
and dominates possible negative slopes there.
-/

namespace Damp

local notation "R" => C(I,ℝ)

private def recip : R → R := nem (fun x => x⁻¹)

private lemma recip_eval {q : R} (h : ∀ s, 0 < q s) (s : I) :
    recip q s = (q s)⁻¹ :=
  nem_apply_of_continuousAt (g := fun x => x⁻¹) (fun s => continuousAt_inv₀ (h s).ne') s

private lemma cdRecip {q : R} (h : ∀ s, 0 < q s) :
    ContDiffAt ℝ n recip q :=
  contDiffAt_nem (fun s => contDiffAt_id.inv (h s).ne') (by simp)

abbrev Input := (ℝ × R) × R

/-- The weight path. -/
def q : Input →L[ℝ] R :=
  (pathConstL I ∘L .fst ℝ _ _ + intIL ∘L .snd ℝ _ _) ∘L .fst ℝ _ _

lemma q_eval (x : Input) (s : I) : q x s = x.1.1 + intI x.1.2 s := rfl

lemma q_zero (x : Input) : q x 0 = x.1.1 := by
  simp [q_eval, intI]

def Ok (x : Input) := ∀ s, 0 < q x s

lemma ok_ev {x : Input} (h : Ok x) : ∀ᶠ y in 𝓝 x, Ok y :=
  q.continuous.continuousAt.eventually (eventually_all_path₀ (fun s => lt_mem_nhds (h s)))

private def J (x a : R) : R := intIL (a * recip x)

private lemma J_eval {x : R} (h : ∀ s, 0 < x s) (a : R) (s : I) :
    J x a s = intI (fun u => a u / x u) s := by
  rw [J,intIL_apply]
  congr 1
  exact funext fun u => by rw [ContinuousMap.mul_apply, recip_eval h, div_eq_mul_inv]

private lemma log_eq {x : Input} (h : Ok x) (s : I) :
    J (q x) x.1.2 s = Real.log (q x s) - Real.log x.1.1 := by
  let b (r : ℝ) := x.1.2 (clip r)
  have cb : Continuous b := x.1.2.continuous.comp continuous_clip
  let f (r : ℝ) := Real.log (x.1.1 + ∫ t in (0:ℝ)..r, b t)
  let g (r : ℝ) := b r / q x (clip r)
  have cg : Continuous g := cb.div ((q x).continuous.comp continuous_clip) (fun _ => (h _).ne')
  have d (r : ℝ) (hr : r ∈ uIcc (0:ℝ) s) : HasDerivAt f (g r) r := by
    rw [uIcc_of_le s.property.1] at hr
    have e : q x (clip r) = x.1.1 + ∫ t in (0:ℝ)..r, b t := by
      rw [q_eval,intI,coe_clip ⟨hr.1,hr.2.trans s.property.2⟩]
    have hd := (int_deriv (a := 0) (b := r) cb.continuousOn
      (.of_forall fun _ => cb.continuousAt)).const_add x.1.1
    dsimp only [g]; rw [e]
    exact hd.log (e ▸ (h _).ne')
  rw [J_eval h]
  change (∫ t in (0:ℝ)..s, g t) = f s - _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d (cg.intervalIntegrable _ _),
    show f 0 = Real.log x.1.1 by simp [f]]

private lemma shift (x : Input) (h : Ok x) (c d : ℝ) (s : I) :
    J (q x) (c • x.2 + d • x.1.2) s =
      c * J (q x) x.2 s + d * (Real.log (q x s) - Real.log x.1.1) := by
  rw [← log_eq h]
  unfold J
  rw [add_mul, smul_mul_assoc, smul_mul_assoc, map_add, map_smul, map_smul]
  rfl

open Classical in
def D (x : Input) : ℝ :=
  if Ok x then Real.exp (-intI (fun u => x.2 u / q x u) 1) else 0

lemma D_ok {x : Input} (h : Ok x) :
    D x = Real.exp (-intI (fun u => x.2 u / q x u) 1) := ite_eq_left h

lemma D_fail {x : Input} (h : ¬ Ok x) : D x = 0 := ite_eq_right h

private lemma D_eq {x : Input} (h : Ok x) :
    D x = Real.exp (-J (q x) x.2 1) := by rw [D_ok h,J_eval h]

lemma D_pos {x : Input} (h : Ok x) : 0 < D x := (D_eq h).symm ▸ Real.exp_pos _

/-- Absorb denominators into the exponent. -/
lemma D_div (x : Input) {k : ℕ} (hk : 0 < k) (j : ℕ) :
    D x ^ k / q x 1 ^ j =
      D (x.1, (k:ℝ) • x.2 + (j:ℝ) • x.1.2) / x.1.1 ^ j := by
  by_cases h : Ok x
  · have h₀ : 0 < x.1.1 := q_zero x ▸ h 0
    rw [D_eq h, D_eq (x := (x.1,(k:ℝ) • x.2 + (j:ℝ) • x.1.2)) h]
    change _ = Real.exp (-J (q x) ((k:ℝ) • x.2 + (j:ℝ) • x.1.2) 1) / _
    rw [shift x h, div_eq_div_iff (pow_ne_zero _ (h 1).ne') (pow_ne_zero _ h₀.ne')]
    have ep {z : ℝ} (hz : 0 < z) : z^j = Real.exp (j * Real.log z) := by
      rw [Real.exp_nat_mul, Real.exp_log hz]
    rw [← Real.exp_nat_mul, ep h₀, ep (h 1), ← Real.exp_add, ← Real.exp_add]
    congr 1
    rarith
  · rw [D_fail h, D_fail (x := (x.1,(k:ℝ) • x.2 + (j:ℝ) • x.1.2)) h, zero_pow hk.ne', zero_div, zero_div]

/-! ### Decay to a grazing path -/

private lemma ratio {x : Input} {f : Input → R} (cf : ContinuousAt f x)
    (hf : ∀ s, q x s = 0 → 0 < f x s) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 x, Ok y → ∀ s, -C ≤ f y s / q y s := by
  refine bd_ultra fun u hC hy => Ultrafilter.eventually_imp.mpr fun hok => ev_all fun s => ?_
  obtain ⟨t,_,hs⟩ := compact_lim (u := u) isCompact_univ (.of_forall fun i => mem_univ (s i))
  have ht := (cf.tendsto.comp hy).eval hs
  by_cases hz : q x t = 0
  · filter_upwards [hok,hC.eventually (eventually_ge_atTop 0),
      ht.eventually (le_mem_nhds (hf t hz))] with i hok hC hf
    exact (neg_nonpos.mpr hC).trans (div_nonneg hf (hok _).le)
  · have h := ht.div (((q.continuous.tendsto x).comp hy).eval hs) hz
    obtain ⟨d,hd⟩ := exists_lt (f x t / q x t)
    filter_upwards [hC.eventually (eventually_ge_atTop (-d)), h.eventually (le_mem_nhds hd)]
      with i hC h
    exact (neg_le.mp hC).trans h

private lemma J_inc {x : Input} (h : Ok x) {a : R} {C : ℝ} (hc : 0 < C)
    (ha : ∀ s, -C ≤ a s / q x s)
    {s t : I} (hst : (s:ℝ) ≤ t) :
    -C ≤ J (q x) a t - J (q x) a s := by
  let r (u : ℝ) := a (clip u) / q x (clip u)
  have cr : Continuous r := (a.continuous.comp continuous_clip).div
    ((q x).continuous.comp continuous_clip) (fun _ => (h _).ne')
  have e := intervalIntegral.integral_add_adjacent_intervals
    (cr.intervalIntegrable (μ := volume) 0 s) (cr.intervalIntegrable s t)
  rw [J_eval h,J_eval h]
  change -C ≤ (∫ u in (0:ℝ)..t, r u) - ∫ u in (0:ℝ)..s, r u
  rw [← e, add_sub_cancel_left]
  refine le_trans ?_ (intervalIntegral.integral_mono_on (f := fun _ => -C) hst
    intervalIntegrable_const (cr.intervalIntegrable ..) (fun _ _ => ha _))
  rw [intervalIntegral.integral_const, smul_eq_mul]
  have : (t:ℝ) - s ≤ 1 := (sub_le_self _ s.property.1).trans t.property.2
  rarith [this * hc]

private lemma decay {x : Input} {L : ℕ} (h₀ : 0 < x.1.1)
    (hf : ∀ s, q x s = 0 → 0 < x.2 s ∧ 0 < x.2 s + L * x.1.2 s) :
    ∃ K, 0 < K ∧ ∀ᶠ y in 𝓝 x, Ok y → ∀ s, D y ≤ K * q y s ^ L := by
  obtain ⟨B,hB,hb⟩ := ratio continuousAt_snd (fun s h => (hf s h).1)
  let a (y : Input) := y.2 + (L:ℝ) • y.1.2
  have ca : ContinuousAt a x := continuousAt_snd.add (continuousAt_fst.snd.const_smul (L:ℝ))
  obtain ⟨C,hC,hc⟩ := ratio ca (fun s h => (hf s h).2)
  let w (y : Input) := (L:ℝ) * Real.log y.1.1
  obtain ⟨d,hd⟩ := exists_lt (w x)
  have cw : ContinuousAt w x := continuousAt_const.mul (continuousAt_fst.fst.log h₀.ne')
  refine ⟨_, Real.exp_pos (B+C-d), ?_⟩
  filter_upwards [hb,hc,cw.eventually (le_mem_nhds hd)] with y hb hc hd
  intro h s
  have hi := J_inc h hC (hc h) (s := 0) (t := s) s.property.1
  have he := shift y h 1 L s
  rw [one_smul,one_mul] at he
  rw [show J (q y) (a y) 0 = 0 by simp [J,intIL_apply,intI], sub_zero, he] at hi
  have hf := J_inc h hB (hb h) (t := 1) s.property.2
  have hp : q y s ^ L = Real.exp (L * Real.log (q y s)) := by
    rw [Real.exp_nat_mul,Real.exp_log (h s)]
  rw [D_eq h,hp,← Real.exp_add,Real.exp_le_exp]
  change d ≤ L * Real.log y.1.1 at hd
  rarith [hi,hf,hd]

/-! ### Rescaling -/

private def factor (r : (Input × R) × Input) : ℝ :=
  let x := r.1.1
  let w := r.1.2
  let z := r.2
  Real.exp (-intIL (w * (q x * z.2 - x.2 * q z) * recip (1 + w * q x * q z)) 1)

private lemma cdFactor (x : Input) : ContDiffAt ℝ n factor ((x,0),0) := by
  let p : (Input × R) × Input := ((x,0),0)
  have cq : ContDiffAt ℝ n (fun r => q r.1.1) p :=
    q.contDiff.contDiffAt.comp p contDiffAt_fst.fst
  have cz : ContDiffAt ℝ n (fun r => q r.2) p :=
    q.contDiff.contDiffAt.comp p contDiffAt_snd
  let d (r : (Input × R) × Input) := 1 + r.1.2 * q r.1.1 * q r.2
  have hd : ∀ s, 0 < d p s := by simp [d,p]
  have cd : ContDiffAt ℝ n d p := contDiffAt_const.add ((contDiffAt_fst.snd.mul cq).mul cz)
  have cr := (cdRecip hd).comp p cd
  exact (evalC 1 ((intIL (E := ℝ)).contDiff.contDiffAt.comp p
    ((contDiffAt_fst.snd.mul ((cq.mul contDiffAt_snd.snd).sub
      (contDiffAt_fst.fst.snd.mul cz))).mul cr))).neg.exp

private lemma factor_eq {x z : Input} (h : Ok x) {r : ℝ} (h' : Ok (x+r • z)) :
    D (x+r • z) = D x * factor ((x,r • (recip (q x))^2),z) := by
  let y := x+r • z
  let w := r • (recip (q x))^2
  let d := 1 + w * q x * q z
  have ew (s : I) : w s = r * (q x s)⁻¹ ^ 2 := by
    simp only [w, ContinuousMap.smul_apply, ContinuousMap.pow_apply, recip_eval h, smul_eq_mul]
  have ey (s : I) : q y s = q x s + r * q z s := by
    simp only [y, map_add, map_smul,
      ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
  have ed (s : I) : d s = q y s / q x s := by
    have := h s
    change 1 + w s * q x s * q z s = _
    rw [ey,ew]
    field_simp
  have hd (s : I) : 0 < d s := (ed s).symm ▸ div_pos (h' s) (h s)
  have eq : y.2 * recip (q y) = x.2 * recip (q x) + w * (q x * z.2 - x.2 * q z) * recip d := by
    refine ContinuousMap.ext fun s => ?_
    have hx := h s
    have hy : 0 < q y s := h' s
    simp only [ContinuousMap.add_apply,ContinuousMap.mul_apply,ContinuousMap.sub_apply,
      recip_eval h, recip_eval (show Ok y from h'), recip_eval hd, ed, ew]
    rw [show y.2 s = x.2 s + r * z.2 s from rfl]
    field_simp
    rw [ey]
    rarith
  dsimp only [factor]
  rw [D_eq h',D_eq h,J,eq,map_add,ContinuousMap.add_apply,neg_add,Real.exp_add]
  rfl

/-- Sufficient coefficient at zeros for damping to order `n`. -/
def loss (n : ℕ) := 3 * (n+1) + 1

private lemma zoom {x : Input} (hx : ¬ Ok x)
    {l : Filter Input} (hl : l ≤ 𝓝 x) (hok : ∀ᶠ y in l, Ok y)
    {K : ℝ} (hb : ∀ᶠ y in l, ∀ s, D y ≤ K * q y s ^ loss n) :
    Zoom n D x l := by
  let M := ‖q‖
  choose t _ ht using fun y : Input =>
    isCompact_univ.exists_isMinOn univ_nonempty (q y).continuous.continuousOn
  let m y := q y (t y)
  have hm y s : m y ≤ q y s := ht y (mem_univ s)
  have hm' y : m y ≤ M * ‖y-x‖ := by
    obtain ⟨s,hs⟩ := not_forall.mp hx
    calc
      m y ≤ q y s := hm ..
      _ ≤ ‖q y s - q x s‖ := by
        rw [Real.norm_eq_abs]
        refine le_trans ?_ (le_abs_self _)
        rarith [not_lt.mp hs]
      _ ≤ ‖q y - q x‖ := (q y - q x).norm_coe_le_norm s
      _ ≤ _ := by rw [← map_sub]; exact q.le_opNorm _
  have tl : Tendsto (fun y => y) l (𝓝 x) := tendsto_id.mono_left hl
  have t0 : Tendsto (fun y => M * ‖y-x‖) l (𝓝 0) := by
    simpa only [sub_self,norm_zero,mul_zero] using
      (tl.sub (tendsto_const_nhds (x := x))).norm.const_mul M
  have tm : Tendsto m l (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds t0 (hok.mono fun _ h => (h _).le) (.of_forall hm')
  let r y := m y ^ 3
  let w y := r y • (recip (q y))^2
  let c y := D y / r y ^ (n+1)
  have tw : Tendsto w l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ tm
    filter_upwards [hok] with y h
    have hmy : 0 < m y := h _
    refine ((w y).norm_le hmy.le).mpr fun s => ?_
    simp only [w,r, ContinuousMap.smul_apply, ContinuousMap.pow_apply, recip_eval h,
      smul_eq_mul, Real.norm_eq_abs]
    have hs := h s
    rw [abs_of_pos (by positivity)]
    field_simp
    exact pow_le_pow_left₀ hmy.le (hm y s) 2
  have tc : Tendsto c l (𝓝 0) := by
    have tK := tm.const_mul K
    rw [mul_zero] at tK
    refine squeeze_zero_norm' ?_ tK
    filter_upwards [hok,hb] with y h hb
    have hmy : 0 < m y := h _
    have hr : 0 < r y := pow_pos hmy _
    have hc : 0 < c y := div_pos (D_pos h) (pow_pos hr _)
    rw [Real.norm_eq_abs, abs_of_pos hc]
    refine (div_le_iff₀ (pow_pos hr _)).mpr ((hb (t y)).trans_eq ?_)
    change K * m y ^ loss n = K * m y * (m y ^ 3) ^ (n+1)
    rw [loss, pow_succ', pow_mul, mul_assoc]
  have hF : TendsCAt n l (fun y z => factor ((y,w y),z)) (fun z => factor ((x,0),z)) 0 :=
    ((tendsCAt_const (tl.prodMk_nhds tw)).prodMk tendsCAt_id).andThen
      (cdFactor x).tendsCAt
  have hg := (tendsCAt_const tc).mul hF
  simp only [zero_mul] at hg
  refine ⟨r,_,?_,hg⟩
  filter_upwards [hok, ((tm.pow 2).mul_const M).eventually
    (ge_mem_nhds (show (0:ℝ)^2*M < 1 by simp))] with y h hs
  have hr : 0 < r y := pow_pos (h _) _
  refine ⟨hr,?_,?_⟩
  · change m y ^ 2 * m y ≤ _
    exact (mul_le_mul_of_nonneg_left (hm' y) (sq_nonneg _)).trans (by
      rw [← mul_assoc]; exact mul_le_of_le_one_left (norm_nonneg _) hs)
  · have tt : Tendsto (fun z => y + r y • z) (𝓝 0) (𝓝 y) := by
      simpa only [smul_zero,add_zero] using!
        (tendsto_const_nhds (x := y)).add
          ((tendsto_id (x := 𝓝 (0:Input))).const_smul (r y))
    filter_upwards [tt.eventually (ok_ev h)] with z hz
    dsimp only [c]
    rw [smul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ (pow_pos hr (n+1)).ne']
    exact factor_eq h hz

lemma cdD {x : Input} (h₀ : 0 < x.1.1)
    (hf : ∀ s, q x s = 0 → 0 < x.2 s ∧ 0 < x.2 s + loss n * x.1.2 s) :
    ContDiffAt ℝ n D x := by
  obtain ⟨K,_,hk⟩ := decay h₀ hf
  obtain ⟨U,hU,oU,hx⟩ := mem_nhds_iff.mp hk
  refine ZoomRegion.cd (S := {y | Ok y}) ⟨oU, ?_, fun _ _ hy => D_fail hy, ?_⟩ hx
  · intro y _ hy
    have cd := contDiffAt_snd.mul ((cdRecip (n := n) hy).comp y q.contDiff.contDiffAt)
    exact (evalC 1 ((intIL (E := ℝ)).contDiff.contDiffAt.comp _ cd)).neg.exp.congr_of_eventuallyEq
      ((ok_ev hy).mono fun _ h => D_eq h)
  · intro y hy h u hu hs
    apply zoom h hu hs (K := K)
    filter_upwards [hu (oU.mem_nhds hy),hs] with y hy h
    exact hU hy h

/-! ### Positive-side powers -/

private def affine (p : ℝ × ℝ) : Input :=
  let b := pathConstL I (p.1 - 1)
  ((1,b), (-p.2) • b)

private lemma q_affine (p : ℝ × ℝ) (s : I) :
    q (affine p) s = 1 + s * (p.1 - 1) := by
  rw [q_eval]
  change 1 + (∫ _ in (0:ℝ)..s, p.1 - 1) = _
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]

private lemma affine_one (p : ℝ × ℝ) : q (affine p) 1 = p.1 := by
  rw [q_affine,show ((1:I):ℝ) = 1 by rfl,one_mul,add_sub_cancel]

private lemma affine_eq (p : ℝ × ℝ) :
    D (affine p) = if 0 < p.1 then p.1 ^ p.2 else 0 := by
  split_ifs with h
  · have hok : Ok (affine p) := by
      intro s
      rw [q_affine]
      rcases s.property.1.lt_or_eq with hs|hs
      · rarith [hs * h, s.property.2]
      · rw [← hs,zero_mul,add_zero]; exact one_pos
    have he := shift _ hok 0 (-p.2) 1
    rw [zero_smul,zero_add,zero_mul,zero_add,affine_one, show (affine p).1.1 = 1 from rfl,
      Real.log_one, sub_zero] at he
    rw [D_eq hok, Real.rpow_def_of_pos h]
    congr 1
    change J _ (affine p).2 1 = _ at he
    rw [he, neg_mul,neg_neg,mul_comm]
  · exact D_fail (fun hok => h (affine_one p ▸ hok 1))

lemma cdPosPower {p : ℝ × ℝ} (hp : (loss n : ℝ) < p.2) :
    ContDiffAt ℝ n (fun y : ℝ × ℝ => if 0 < y.1 then y.1 ^ y.2 else 0) p := by
  have cd : ContDiffAt ℝ n D (affine p) := by
    apply cdD (show (0:ℝ) < 1 from one_pos)
    intro s hs
    rw [q_affine] at hs
    have hb : p.1 - 1 < 0 := by
      by_contra! hb
      rarith [hs, s.property.1 * hb]
    have hl : (0:ℝ) ≤ loss n := by positivity
    have ha := hl.trans_lt hp
    change 0 < -p.2 * (p.1 - 1) ∧ 0 < -p.2 * (p.1 - 1) + loss n * (p.1 - 1)
    constructor
    · rarith [ha * hb]
    · rarith [hp * hb]
  have cb : ContDiffAt ℝ n (fun y : ℝ × ℝ => pathConstL I (y.1-1)) p :=
    (pathConstL (E := ℝ) I).contDiff.contDiffAt.comp p (contDiffAt_fst.sub contDiffAt_const)
  have ca : ContDiffAt ℝ n affine p :=
    (contDiffAt_const.prodMk cb).prodMk (contDiffAt_snd.neg.smul cb)
  exact (cd.comp p ca).congr_of_eventuallyEq (.of_forall fun y => (affine_eq y).symm)

end Damp

/-! ## Smooth perspectives

The cut-off gas tail has a smooth energy profile after division by a high
power of `q`. This lemma will control taking `z = √u` and using
`q / √u` as a variable, smoothly through `u = 0`.
-/

namespace Perspective

local notation "X" => E × ℝ × ℝ

def cone (m : ℕ) (f : (E × ℝ) × ℝ → ℝ) (x : X) :=
  √x.2.2 ^ m * f ((x.1, √x.2.2), x.2.1 / √x.2.2)

variable {m : ℕ} {f : (E × ℝ) × ℝ → ℝ}

private def base (x : X) := (x.1, √x.2.2)
private def rad (x : X) := x.2.1 / √x.2.2

omit [NormedSpace ℝ E] in
private lemma cbase : Continuous (base (E := E)) :=
  continuous_fst.prodMk continuous_snd.snd.sqrt

private lemma cdBase {x : X} (hx : 0 < x.2.2) : ContDiffAt ℝ n base x :=
  contDiffAt_fst.prodMk (contDiffAt_snd.snd.sqrt hx.ne')

private lemma cdRad {x : X} (hx : 0 < x.2.2) : ContDiffAt ℝ n rad x :=
  contDiffAt_snd.fst.div (cdBase hx).snd (Real.sqrt_pos.mpr hx).ne'

private def G (m : ℕ) (f : (E × ℝ) × ℝ → ℝ) (P : ((E × ℝ) × ℝ) × X) :=
  let t := √(1 + P.2.2.2)
  let s := P.1.1.2
  t ^ m * f ((P.1.1.1 + s^2 • P.2.1, s*t), (P.1.2 + s * P.2.2.1)/t)

private lemma cdG {P : (E × ℝ) × ℝ} (hf : ContDiffAt ℝ n f P) :
    ContDiffAt ℝ n (G m f) (P,0) := by
  let H (r : ((E × ℝ) × ℝ) × X) :=
    ((r.1.1.1 + r.1.1.2^2 • r.2.1, r.1.1.2 * √(1+r.2.2.2)),
      (r.1.2 + r.1.1.2 * r.2.2.1) / √(1+r.2.2.2))
  have ct : ContDiffAt ℝ n (fun r => √(1+r.2.2.2)) (P,(0:X)) :=
    (contDiffAt_const.add contDiffAt_snd.snd.snd).sqrt (by simp)
  have ch : ContDiffAt ℝ n H (P,0) :=
    ((contDiffAt_fst.fst.fst.add ((contDiffAt_fst.fst.snd.pow 2).smul contDiffAt_snd.fst)).prodMk
      (contDiffAt_fst.fst.snd.mul ct)).prodMk
        ((contDiffAt_fst.snd.add (contDiffAt_fst.fst.snd.mul contDiffAt_snd.snd.fst)).div ct (by simp))
  rw [show P = H (P,0) by simp [H]] at hf
  exact (ct.pow m).mul (hf.comp _ ch)

private lemma cone_eq (y z : X) (hy : 0 < y.2.2) (hm : 2*(n+1) ≤ m) :
    cone m f (y + y.2.2 • z) = y.2.2 ^ (n+1) •
      (√y.2.2 ^ (m - 2*(n+1)) * G m f ((base y,rad y),z)) := by
  have e : (y + y.2.2 • z).2.2 = y.2.2 * (1+z.2.2) := by
    rw [mul_add,mul_one]; rfl
  have ed : (y + y.2.2 • z).2.1 / (√y.2.2 * √(1+z.2.2)) =
      (rad y + √y.2.2 * z.2.1) / √(1+z.2.2) := by
    have hs := Real.sqrt_pos.mpr hy
    rw [← div_div]
    congr 1
    change (y.2.1 + y.2.2 * z.2.1) / √y.2.2 = y.2.1 / √y.2.2 + _
    field_simp
    rarith [Real.sq_sqrt hy.le * z.2.1]
  rw [cone,e,Real.sqrt_mul hy.le,ed,mul_pow]
  have hp : √y.2.2 ^ m = y.2.2 ^ (n+1) * √y.2.2 ^ (m - 2*(n+1)) := by
    conv_lhs => rw [← Nat.add_sub_of_le hm, pow_add, pow_mul, Real.sq_sqrt hy.le]
  dsimp only [G,base]
  rw [hp, Real.sq_sqrt hy.le, smul_eq_mul]
  simp only [mul_assoc]
  rfl

private lemma zoom {x : X} (hx : x.2.2 ≤ 0)
    (hf : ∀ v, ContDiffAt ℝ n f (base x,v)) {B : ℝ}
    (hb : ∀ᶠ p in 𝓝 (base x), ∀ v, B < |v| → f (p,v) = 0)
    (hm : 2*(n+1) < m) (u : Ultrafilter X) (hu : ↑u ≤ 𝓝 x)
    (hp : ∀ᶠ y : X in u.toFilter, 0 < y.2.2) :
    Zoom n (cone m f) x u := by
  have tu : Tendsto (fun y => y) u (𝓝 x) := tendsto_id.mono_left hu
  have tb : Tendsto base u (𝓝 (base x)) := (cbase.tendsto x).comp tu
  have hscale (y : X) : y.2.2 ≤ ‖y - x‖ := by
    calc
      _ ≤ (y-x).2.2 := by change _ ≤ y.2.2 - x.2.2; rarith [hx]
      _ ≤ _ := (le_abs_self _).trans ((norm_snd_le _).trans (norm_snd_le (y-x)))
  by_cases hk : {y | |rad y| ≤ B} ∈ u
  · obtain ⟨v,_,tv⟩ := compact_lim (u := u) (x := rad) (K := Icc (-B) B) isCompact_Icc
      ((eventually_mem_set.mpr hk).mono fun _ h => abs_le.mp h)
    have tG := ((tendsCAt_const (tb.prodMk_nhds tv)).prodMk tendsCAt_id).andThen
      (cdG (m := m) (hf v)).tendsCAt
    have tp := ((continuous_snd.snd.tendsto x).comp tu).sqrt.pow (m - 2*(n+1))
    rw [Real.sqrt_eq_zero_of_nonpos hx, zero_pow (Nat.sub_pos_of_lt hm).ne'] at tp
    have ht := (tendsCAt_const tp).mul tG
    simp only [zero_mul] at ht
    exact ⟨_, _, hp.mono fun y hy => ⟨hy,hscale y,.of_forall fun z =>
      cone_eq y z hy hm.le⟩, ht⟩
  · refine ⟨fun y => y.2.2, _, ?_, tendsCAt_fixed⟩
    filter_upwards [hp,tb.eventually (eventually_eventually_nhds.mpr hb),
      u.compl_mem_iff_notMem.mpr hk] with y hy hb hk
    refine ⟨hy,hscale y,?_⟩
    have t : Tendsto (fun z => y + y.2.2 • z) (𝓝 0) (𝓝 y) := by
      simpa only [smul_zero,add_zero] using!
        (tendsto_const_nhds (x := y)).add ((tendsto_id (x := 𝓝 (0:X))).const_smul y.2.2)
    filter_upwards [((cbase.tendsto y).comp t).eventually hb,
      ((cdRad (n := n) hy).continuousAt.tendsto.comp t).abs.eventually
        (lt_mem_nhds (not_le.mp hk))] with z hb hk
    change _ * f (base _,rad _) = _ • (0:ℝ)
    dsimp only [Function.comp] at hb hk
    rw [hb _ hk,mul_zero,smul_zero]

lemma cdCone {x : E × ℝ × ℝ} {B : ℝ}
    (hb : ∀ᶠ p in 𝓝 (x.1, √x.2.2), ∀ v, B < |v| → f (p,v) = 0)
    (hf : ∀ᶠ p in 𝓝 (x.1, √x.2.2), ∀ v, ContDiffAt ℝ n f (p,v))
    (hm : 2*(n+1) < m) :
    ContDiffAt ℝ n (cone m f) x := by
  obtain ⟨U,hU,oU,hx⟩ := mem_nhds_iff.mp (hb.and hf)
  refine ZoomRegion.cd (U := base ⁻¹' U) (S := {x | 0 < x.2.2})
    ⟨oU.preimage cbase,?_,?_,?_⟩ hx
  · intro y hy hp
    have c := cdBase (n := n) hp
    exact (c.snd.pow _).mul (((hU hy).2 (rad y)).comp y
      (f := fun y => (base y,rad y)) (c.prodMk (cdRad hp)))
  · intro y _ hy
    rw [cone,Real.sqrt_eq_zero_of_nonpos (not_lt.mp hy),zero_pow (by omega),zero_mul]
  · intro y hy hp
    exact zoom (not_lt.mp hp) (hU hy).2
      ((eventually_mem_set.mpr (oU.mem_nhds hy)).mono (fun _ h => (hU h).1)) hm

end Perspective

/-- A power sufficient for order `n` radial regularity. -/
def depth (n : ℕ) := 3*n + 4

variable {x : E} {g : E × ℝ → ℝ}

/-- Regularity as a function of `z`, from the first two radial conditions. -/
lemma angular_of_rad (hg : ∀ᶠ y in 𝓝 x, ∀ z, z ≤ 0 → g (y,z) = 0)
    (h : ∀ i : ℕ, i ≤ 1 → ∀ u, ContDiffAt ℝ n
      (fun r => g (r.1,√r.2) / √r.2 ^ i) (x,u)) (z : ℝ) :
    ContDiffAt ℝ n g (x,z) := by
  have cp : ContDiffAt ℝ n (fun r => (r.1,r.2^2)) (x,z) :=
    contDiffAt_fst.prodMk (contDiffAt_snd.pow 2)
  have hc (i : ℕ) (hi : i ≤ 1) : ContDiffAt ℝ n
      (fun r => g (r.1,√(r.2^2)) / √(r.2^2) ^ i) (x,z) :=
    (h i hi _).comp (x,z) (f := fun r => (r.1,r.2^2)) cp
  simp only [Real.sqrt_sq_eq_abs] at hc
  refine (((hc 0 (by decide)).add (contDiffAt_snd.mul (hc 1 le_rfl))).div_const
    2).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_fst.eventually hg] with ⟨y,z⟩ hy
  change ∀ z, z ≤ 0 → g (y,z) = 0 at hy
  simp only [pow_zero,pow_one,div_one]
  rcases lt_trichotomy z 0 with hz|rfl|hz
  · rw [hy _ hz.le,abs_of_neg hz]
    field_simp [hz.ne]
    rarith
  · simp [hy]
  · rw [abs_of_pos hz]
    field_simp
    rarith

/-- Apply the smooth perspective to a high power tail in energy. The formula
for the tail need only hold near `z=0`. This yields exactly the angular
regularity of the high-order radial shot interface, even with an extra
divided power available. -/
lemma angular {q : E → ℝ} {f : E × ℝ → ℝ} {B : ℝ}
    (hg : ∀ᶠ y in 𝓝 x, ∀ z, z ≤ 0 → g (y,z) = 0)
    (cp : ∀ z, 0 < z → ContDiffAt ℝ n g (x,z))
    (cq : ContDiffAt ℝ n q x)
    (hb : ∀ᶠ y in 𝓝 x, ∀ v, B < |v| → f (y,v) = 0)
    (hf : ∀ᶠ y in 𝓝 x, ∀ v, ContDiffAt ℝ n f (y,v))
    (he : ∀ᶠ r in 𝓝 (x,(0:ℝ)), 0 < r.2 →
      g r = q r.1 ^ depth n * f (r.1,(r.2^2/2 - q r.1) / r.2)) :
    (∀ z, ContDiffAt ℝ n g (x,z)) ∧
    (∀ i ≤ n+1, ∀ u, ContDiffAt ℝ n (fun r => g (r.1,√r.2) / √r.2 ^ i) (x,u)) := by
  suffices h : ∀ i ≤ n+1, ∀ u,
      ContDiffAt ℝ n (fun r => g (r.1,√r.2) / √r.2 ^ i) (x,u) from
    ⟨angular_of_rad hg (fun i hi => h i (by omega)), h⟩
  intro i hi u
  by_cases hu : 0 < u
  · have cs : ContDiffAt ℝ n (fun r => √r.2) (x,u) := contDiffAt_snd.sqrt hu.ne'
    have hs := Real.sqrt_pos.mpr hu
    exact ((cp _ hs).comp (x,u) (f := fun r => (r.1,√r.2)) (contDiffAt_fst.prodMk cs)).div
      (cs.pow i) (pow_ne_zero _ hs.ne')
  have h0 := Real.sqrt_eq_zero_of_nonpos (not_lt.mp hu)
  let ψ (r : (E × ℝ) × ℝ) := (r.1.2/2 - r.2)^depth n * f (r.1.1,r.2)
  let Q (r : E × ℝ) := (r.1,r.2/2 - q r.1,r.2)
  have cQ : ContDiffAt ℝ n Q (x,u) :=
    contDiffAt_fst.prodMk (((contDiffAt_snd.div_const _).sub
      (cq.comp (x,u) contDiffAt_fst)).prodMk contDiffAt_snd)
  have hm : 2*(n+1) < depth n - i := by unfold depth; omega
  have ccone : ContDiffAt ℝ n (Perspective.cone (depth n - i) ψ) (Q (x,u)) := by
    refine Perspective.cdCone (B := B) ?_ ?_ hm
    · filter_upwards [continuousAt_fst.eventually hb] with y hy
      intro v hv
      change _ * f (y.1,v) = 0
      rw [hy v hv, mul_zero]
    · filter_upwards [continuousAt_fst.eventually hf] with y hy
      intro v
      exact (((contDiffAt_fst.snd.div_const _).sub contDiffAt_snd).pow _).mul
        ((hy v).comp (y,v) (f := fun r => (r.1.1,r.2)) (contDiffAt_fst.fst.prodMk contDiffAt_snd))
  have t : Tendsto (fun r => (r.1,√r.2)) (𝓝 (x,u)) (𝓝 (x,0)) :=
    h0 ▸ continuousAt_fst.prodMk_nhds continuousAt_snd.sqrt
  refine (ccone.comp _ cQ).congr_of_eventuallyEq ?_
  filter_upwards [t.eventually he,continuousAt_fst.eventually hg] with ⟨y,z⟩ he hy
  dsimp only [Function.comp,Perspective.cone,Q,ψ] at he hy ⊢
  rcases le_or_gt z 0 with hz|hz
  · rw [Real.sqrt_eq_zero_of_nonpos hz,hy 0 le_rfl,zero_div,zero_pow (by omega),zero_mul]
  · have hs := Real.sqrt_pos.mpr hz
    have e : √z/2 - (z/2 - q y)/√z = q y / √z := by
      field_simp
      rarith [Real.sq_sqrt hz.le]
    rw [he hs,Real.sq_sqrt hz.le,e,div_pow,pow_sub₀ _ hs.ne' (by unfold depth; omega)]
    field_simp

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Shooting
