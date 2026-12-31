module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.ConnectionOps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNorm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeLp
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormBounds
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.AnalysisCompactIntegral
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Primitives for a connection

A left parametrix for covariant differentiation, with an anchored value.
Our application is to the spatial restriction of the Killing connection.

* API for the estimate with derivative gain: `Tiny`, `Source`, `Gain`, `Piece`.
* `Fundamental`: smooth family of fundamental matrices.
* Local formula: radial integration and an identity for the error.
* Three-dimensional L² estimate: segment average, hence gain for the
  radial primitive on convex regions.
* Patching: the main result `exists_piece`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge.Primitive

set_option autoImplicit false
noncomputable section
open SmoothBranching

open Set
open scoped ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-!
## The estimate for primitivization

Our one-form is small in sup and H^(m-1), and its covariant curl
small in sup and H^m. We want both the primitive and its error
small in sup and H^m. Use a general target one-form in the
conclusion, so we can easily localize or apply other smooth coefficients
to the estimate.
-/

@[expose] public section
open SmoothBranching.Extensions

/-!
### Bookkeeping for the high-derivative estimate

`Tiny S w m f`: sup and H^m on a compact region are little-o(w).
The field is also globally C^m. All regions and orders are standard.
-/

section
open MeasureTheory SmoothBranching.Ultra SmoothBranching.Gauge _root_.Filter Topology

lemma nat_le_inf (m : ℕ) : (m : ℕ∞ω) ≤ ∞ := by
  rw [← WithTop.coe_natCast]; exact WithTop.coe_le_coe.mpr le_top

lemma L2_of_uniform {E : Type} [NormedAddCommGroup E]
    {S : Set (V 3)} {w : Hy ℝ} {f : Hy (V 3 → E)} (hS : IsCompact S)
    (hf : ∀ y : Hy (V 3), Ev (y ∈ S) → ‖f y‖ ≺₀ w) :
    f ≺₀g[L2 (volume.restrict S)] w := by
  have hμ : Ev (IsFiniteMeasure (volume.restrict S)) :=
    .of_forall ⟨by rw [Measure.restrict_apply_univ]; exact hS.measure_lt_top⟩
  refine (GBound.lboundOn hμ (fun y => y ∈ S)
    (.of_forall (ae_restrict_mem hS.measurableSet))
    (fun y hy => Budget.little_base.mpr (hf y hy))).trans_base ?_
  have hc (c : ℝ) : w*c ≲ w := by
    simp only [mul_comm _ c]; exact Bound.rfl.const_mul c
  exact hc _

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Tiny (S : Set (V 3)) (w : Hy ℝ) (m : ℕ) (f : Hy (V 3 → E)) : Prop where
  compact : IsCompact S
  cd : Ev (ContDiff ℝ m f)
  low (y : Hy (V 3)) : Ev (y ∈ S) → ‖f y‖ ≺₀ w
  high : jnorm m f ≺₀g[L2 (volume.restrict S)] w

variable {S T : Set (V 3)} {w : Hy ℝ} {m k : ℕ} {f g : Hy (V 3 → E)}

lemma high_of_le {b : Hy (V 3 → ℝ)} (hb : b ≺₀g[L2 (volume.restrict S)] w)
    (h : Ev (∀ y, jnorm m f y ≤ b y)) :
    jnorm m f ≺₀g[L2 (volume.restrict S)] w :=
  hb.lle (h.mono fun h y => by
    rw [Real.norm_of_nonneg (jnorm_nonneg ..)]
    exact (h y).trans (le_abs_self _))

lemma high_local (hS : IsCompact S)
    (hf : jnorm m f ≺₀g[L2 (volume.restrict S)] w)
    (he : Ev (∀ y ∈ S, f =ᶠ[𝓝 y] g)) :
    jnorm m g ≺₀g[L2 (volume.restrict S)] w :=
  hf.lcongr (he.mono fun he =>
    (ae_restrict_mem hS.measurableSet).mono fun y hy => jnorm_congr (he y hy))

namespace Tiny

lemma congr (hf : Tiny S w m f) (he : Ev (f = g)) : Tiny S w m g := by
  refine ⟨hf.compact, ?_, ?_, hf.high.congr (he.mono fun e => congrArg (jnorm m) e)⟩
  · filter_upwards [hf.cd, he] with i h e
    rwa [← e]
  · intro y hy
    refine (Bound.of_ev_eq ?_).trans_little (hf.low y hy)
    filter_upwards [he] with i e
    rw [e]

lemma mono (hf : Tiny S w m f) (hk : k ≤ m) : Tiny S w k f :=
  ⟨hf.compact, hf.cd.mono fun h => h.of_le (by exact_mod_cast hk),
   hf.low, high_of_le hf.high (.of_forall fun _ => jnorm_mono hk)⟩

lemma restrict (hf : Tiny S w m f) (hT : IsCompact T) (h : T ⊆ S) : Tiny T w m f :=
  ⟨hT, hf.cd, fun y hy => hf.low y (hy.mono fun hy => h hy),
    hf.high.lsubset (.of_forall fun hy => h hy)⟩

lemma base (hS : IsCompact S) (hc : Ev (Continuous f))
    (hl : ∀ y : Hy (V 3), Ev (y ∈ S) → ‖f y‖ ≺₀ w) :
    Tiny S w 0 f := by
  refine ⟨hS, hc.mono fun h => by simpa only [Nat.cast_zero, contDiff_zero],
    hl, high_of_le (L2_of_uniform hS hl).lnorm ?_⟩
  exact .of_forall fun _ => jnorm_zero.le

lemma const {v : Hy E} (hS : IsCompact S) (hv : ‖v‖ ≺₀ w) :
    Tiny S w m (fun _ => v) := by
  refine ⟨hS, .of_forall contDiff_const, fun _ _ => hv, L2_of_uniform hS (fun _ _ => ?_)⟩
  simpa only [jnorm_const, norm_norm] using hv

lemma zero (hS : IsCompact S) : Tiny S w m (fun _ => (0:E)) :=
  const hS (by simp only [norm_zero]; exact .zero)

lemma add (hf : Tiny S w m f) (hg : Tiny S w m g) : Tiny S w m (fun x => f x + g x) := by
  refine ⟨hf.compact, ?_, ?_, high_of_le (hf.high.ladd hg.high) ?_⟩
  · filter_upwards [hf.cd, hg.cd] with i h h' using h.add h'
  · intro y hy
    exact (Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_add_le ..))).trans_little
      ((hf.low y hy).add (hg.low y hy))
  · filter_upwards [hf.cd, hg.cd] with i h h' y using jnorm_add h.contDiffAt h'.contDiffAt

lemma neg (hf : Tiny S w m f) : Tiny S w m (fun y => -f y) :=
  ⟨hf.compact, hf.cd.mono fun h => h.neg,
   fun y hy => by simpa only [norm_neg] using hf.low y hy,
   high_of_le hf.high (.of_forall fun _ => jnorm_neg.le)⟩

lemma sub (hf : Tiny S w m f) (hg : Tiny S w m g) : Tiny S w m (fun y => f y - g y) := by
  simp only [sub_eq_add_neg]; exact hf.add hg.neg

lemma sum {ι : Type*} {s : Finset ι} {g : Hy (ι → V 3 → E)} (hS : IsCompact S)
    (h : ∀ i ∈ s, Tiny S w m (g i)) :
    Tiny S w m (fun y => ∑ i ∈ s, g i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero hS
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma clm {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (hf : Tiny S w m f)
    {A : V 3 → E →L[ℝ] F} (hA : ContDiff ℝ ∞ A) :
    Tiny S w m (fun y => A y (f y)) := by
  have ha := hA.of_le (nat_le_inf m)
  obtain ⟨b, hb⟩ := hf.compact.bddAbove_image ha.continuous_jnorm.continuousOn
  have hb' (y) (hy : y ∈ S) : jnorm m A y ≤ b := hb (mem_image_of_mem _ hy)
  refine ⟨hf.compact, hf.cd.mono fun h => ha.clm_apply h, ?_, ?_⟩
  · intro y hy
    refine (Bound.of_at b ?_).trans_little (hf.low y hy)
    filter_upwards [hy] with i hy
    rw [abs_norm, abs_norm]
    exact (A y).le_of_opNorm_le ((norm_le_jnorm ..).trans (hb' _ hy)) _
  · refine hf.high.ldomOn (fun y => y ∈ S)
      (.of_forall (ae_restrict_mem hf.compact.measurableSet)) ?_
    intro y hy
    apply Budget.bound_base.mpr
    apply Bound.of_at (2^m * b)
    filter_upwards [hf.cd, hy] with i h hy
    simp only [Real.norm_eq_abs, abs_of_nonneg (jnorm_nonneg ..)]
    exact (jnorm_clm_apply ha.contDiffAt h.contDiffAt).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb' _ hy) (by positivity))
        (jnorm_nonneg ..))

lemma smul (hf : Tiny S w m f) {a : V 3 → ℝ} (ha : ContDiff ℝ ∞ a) :
    Tiny S w m (fun y => a y • f y) :=
  hf.clm (ha.smul (contDiff_const (c := ContinuousLinearMap.id ℝ E)))

/-- Transfer to another region, if already zero off the original one. -/
lemma transfer (hf : Tiny S w m f) (hT : IsCompact T)
    (he : Ev (∀ y ∉ S, f y = 0)) : Tiny T w m f := by
  refine ⟨hT, hf.cd, ?_, ?_⟩
  · intro y _
    by_cases hy : Ev (y ∈ S)
    · exact hf.low y hy
    refine (Bound.of_ev_eq ?_).trans_little Little.zero
    filter_upwards [he, ev_not.mpr hy] with i he hy
    rw [he y hy, norm_zero]
  · apply GBound.lrestrict
    apply (hf.high.lindicator (.of_forall hf.compact.measurableSet)).congr
    filter_upwards [he] with i he
    funext y
    by_cases hy : y ∈ S
    · exact indicator_of_mem hy _
    have hz : f =ᶠ[𝓝 y] (0 : V 3 → E) := by
      filter_upwards [hf.compact.isClosed.isOpen_compl.mem_nhds hy] with z hz using he z hz
    rw [indicator_of_notMem hy, jnorm_congr hz, jnorm_zero_fun]

lemma of_pd (hf : Tiny S w (m-1) f) (hc : Ev (Differentiable ℝ f))
    (hp : ∀ i, Tiny S w (m-1) (pd i f)) : Tiny S w m f := by
  cases m with
  | zero => exact hf
  | succ m =>
    change Tiny S w m f at hf
    change ∀ i, Tiny S w m (pd i f) at hp
    have h : Ev (∀ i, ContDiff ℝ m (pd i f)) :=
      eventually_all.mpr fun i => (hp i).cd
    have hd : Ev (ContDiff ℝ (m+1 : ℕ) f) := by
      filter_upwards [hc, h] with n hc h
      rw [Nat.cast_add, Nat.cast_one]
      exact contDiff_succ_of_pd (ne_of_lt ((nat_le_inf _).trans_lt (by decide))) hc h
    refine ⟨hf.compact, hd, hf.low, ?_⟩
    refine high_of_le (hf.high.ladd
      (GBound.lsum (T := Finset.univ) (fun i _ => (hp i).high))) ?_
    filter_upwards [h] with n h y
    refine (jnorm_succ_le_of_pd (fun i => (h i).contDiffAt)).trans (max_le ?_ ?_)
    · exact (norm_le_jnorm ..).trans
        (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => jnorm_nonneg ..))
    · exact le_add_of_nonneg_left (jnorm_nonneg ..)

lemma iter (hf : Tiny S w m f) (hk : k ≤ m) :
    iteratedFDeriv ℝ k f ≺₀g[L2 (volume.restrict S)] w :=
  hf.high.lle (.of_forall fun _ => (iteratedFDeriv_le_jnorm hk).trans (le_abs_self _))

lemma of_iter (hS : IsCompact S) (hc : Ev (ContDiff ℝ m f))
    (hl : ∀ y : Hy (V 3), Ev (y ∈ S) → ‖f y‖ ≺₀ w)
    (hi : ∀ j, 0 < j → j ≤ m → iteratedFDeriv ℝ j f ≺₀g[L2 (volume.restrict S)] w) :
    Tiny S w m f := by
  have hj (j : ℕ) (hj : j ∈ Finset.Iic m) :
      (fun y => ‖iteratedFDeriv ℝ j f y‖) ≺₀g[L2 (volume.restrict S)] w := by
    cases j with
    | zero => simp only [norm_iteratedFDeriv_zero]; exact (L2_of_uniform hS hl).lnorm
    | succ j => exact (hi _ (Nat.succ_pos _) (Finset.mem_Iic.mp hj)).lnorm
  refine ⟨hS, hc, hl, high_of_le (GBound.lsum hj) ?_⟩
  exact .of_forall fun y => jnorm_le_iff.mpr fun j hj =>
    Finset.single_le_sum (f := fun i => ‖iteratedFDeriv ℝ i f y‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_Iic.mpr hj)

end Tiny

end

/-! ### Gain -/

open SmoothBranching.Ultra

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Hypotheses for gain on a compact region `S`. -/
structure Source (K : V 3 → Fin 3 → (E →L[ℝ] E)) (S : Set (V 3)) (w : Hy ℝ) (m : ℕ)
    (α : Hy (V 3 → Fin 3 → E)) : Prop where
  cd : Ev (ContDiff ℝ 2 α)
  tiny (i : Fin 3) : Tiny S w (m-1) (fun y => α y i)
  curl (i j : Fin 3) : Tiny S w m (connCurl K i j α)

/-- The desired gain, with target `β`. -/
structure Gain (K : V 3 → Fin 3 → (E →L[ℝ] E)) (S : Set (V 3)) (w : Hy ℝ) (m : ℕ)
    (β : Hy (V 3 → Fin 3 → E)) (z : Hy (V 3 → E)) : Prop where
  diff : Ev (Differentiable ℝ z)
  tiny : Tiny S w m z
  err (i : Fin 3) : Tiny S w m (fun y => connPd K i z y - β y i)

variable {K : V 3 → Fin 3 → (E →L[ℝ] E)} {S T : Set (V 3)} {w : Hy ℝ} {m : ℕ}
  {α β : Hy (V 3 → Fin 3 → E)} {f g : Hy (V 3 → E)}

lemma Source.compact (h : Source K S w m α) : IsCompact S := (h.tiny 0).compact

lemma Source.restrict (h : Source K S w m α) (hT : IsCompact T) (hsub : T ⊆ S) :
    Source K T w m α :=
  ⟨h.cd, fun i => (h.tiny i).restrict hT hsub,
    fun i j => (h.curl i j).restrict hT hsub⟩

lemma Gain.add (hf : Gain K S w m α f) (hg : Gain K S w m β g) :
    Gain K S w m (fun y i => α y i + β y i) (fun y => f y + g y) := by
  have h := hf.diff.and hg.diff
  refine ⟨h.mono fun h => h.1.add h.2, hf.tiny.add hg.tiny, fun i => ?_⟩
  apply ((hf.err i).add (hg.err i)).congr
  filter_upwards [h] with n h
  funext y
  rw [connPd_add (h.1 y) (h.2 y), sub_add_sub_comm]

lemma Gain.clm (hf : Gain K S w m α f) (hK : ContDiff ℝ ∞ K)
    {A : V 3 → E →L[ℝ] E} (hA : ContDiff ℝ ∞ A) :
    Gain K S w m (fun y i => A y (α y i)) (fun y => A y (f y)) := by
  have d := hA.differentiable (by decide)
  refine ⟨hf.diff.mono fun h => d.clm_apply h, hf.tiny.clm hA, fun i => ?_⟩
  have k := contDiff_pi.mp hK i
  -- Apply A to (D_i f - α_i - K_i f); add K_i A f and (∂_i A)f.
  have e := ((hf.err i).sub (hf.tiny.clm k)).clm hA
  have t := (e.add ((hf.tiny.clm hA).clm k)).add (hf.tiny.clm (hA.pd i (by simp)))
  apply t.congr
  filter_upwards [hf.diff] with n h
  funext y
  rw [connPd, connPd, pd_clm_apply (d y) (h y), map_sub, map_sub, map_add]
  abel

lemma Gain.smul (hf : Gain K S w m α f) (hK : ContDiff ℝ ∞ K)
    {a : V 3 → ℝ} (ha : ContDiff ℝ ∞ a) :
    Gain K S w m (fun y i => a y • α y i) (fun y => a y • f y) :=
  hf.clm hK (ha.smul (contDiff_const (c := ContinuousLinearMap.id ℝ E)))

lemma Gain.transfer (hf : Gain K S w m α f) (hT : IsCompact T)
    (he : Ev (∀ y ∉ S, f y = 0 ∧ ∀ i, α y i = 0)) :
    Gain K T w m α f := by
  refine ⟨hf.diff, hf.tiny.transfer hT (he.mono fun h y hy => (h y hy).1), fun i => ?_⟩
  apply (hf.err i).transfer hT
  filter_upwards [he] with n h y hy
  have e : Filter.EventuallyEq (nhds y) f (fun _ => 0) := by
    filter_upwards [hf.tiny.compact.isClosed.isOpen_compl.mem_nhds hy] with x hx using (h x hx).1
  rw [connPd_congr e, connPd_zero, (h y hy).2, sub_zero]

/-- A localized parametrix. The weight allows us to work on one fixed
compact region `D` for both the input and output estimates. Eventually
it will be identically one around the target patch. -/
structure Piece (K : V 3 → Fin 3 → (E →L[ℝ] E)) (D : Set (V 3)) (a : V 3) where
  op : ((V 3 → Fin 3 → E) × E) →ₗ[ℝ] (V 3 → E)
  wt : V 3 → ℝ
  smooth_wt : ContDiff ℝ ∞ wt
  smooth {α : V 3 → Fin 3 → E} {v} : ContDiff ℝ ∞ α → ContDiff ℝ ∞ (op (α,v))
  recovers {α : V 3 → Fin 3 → E} {u : V 3 → E} :
    Continuous α →
    (∀ y ∈ D, DifferentiableAt ℝ u y) →
    (∀ y ∈ D, ∀ i, connPd K i u y = α y i) →
    ∀ y ∈ D, op (α,u a) y = wt y • u y
  gain {w : Hy ℝ} {m : ℕ} {α : Hy (V 3 → Fin 3 → E)} {v : Hy E} :
    Source K D w m α → ‖v‖ ≺₀ w →
    Gain K D w m (fun y i => wt y • α y i) (op (α,v))

end

/-!
## Smooth parameter-dependent fundamental solutions
-/

namespace Fundamental

open ContinuousLinearMap (compL)

variable {P E : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  (A : ℝ × P → E →L[ℝ] E)

/- Similar to Distr.Tr.exists_matrix; keeping here to avoid a
dependency on the Stab proofs. -/

def rhs (q : ℝ × P × E) : P × E :=
  (0, A (q.1,q.2.1) q.2.2)

def solve (x : E) (q : ℝ × P) : E :=
  ((odeC (rhs A)).flow 0 (q.2,x) q.1).2

lemma solve_zero (p : P) (x : E) : solve A x (0,p) = x := by
  rw [solve, Evolution.flow_self]

lemma solve_spec [CompleteSpace E] [CompleteSpace P] (h : ContDiff ℝ ∞ A)
    (x : E) (p : P) (t : ℝ) :
    ContDiffAt ℝ ∞ (solve A x) (t,p) ∧
    HasDerivAt (fun s => solve A x (s,p)) (A (t,p) (solve A x (t,p))) t := by
  have d : ContDiff ℝ ∞ (rhs A) :=
    contDiff_const.prodMk
      ((h.comp (contDiff_fst.prodMk contDiff_snd.fst)).clm_apply contDiff_snd.snd)
  have c : Continuous (fun s => A (s,p)) :=
    h.continuous.comp (continuous_id.prodMk continuous_const)
  obtain ⟨γ,rfl,hγ⟩ := exists_homogeneous_ode isPreconnected_univ c.continuousOn (mem_univ 0) x
  have sol : (odeC (rhs A)).Sol (fun s => (p,γ s)) univ := fun s hs =>
    ⟨(d.of_le (by decide : (1 : ℕ∞ω) ≤ ∞)).contDiffAt,
      (hasDerivAt_const s p).hasDerivWithinAt.prodMk (hγ s hs)⟩
  have g := odeC_good (rhs A)
  have e (s) : solve A (γ 0) (s,p) = γ s :=
    congrArg Prod.snd (g.eq_of_sol isPreconnected_univ sol (mem_univ 0) (mem_univ s))
  have l := g.lives_of_sol isPreconnected_univ sol (mem_univ 0) (mem_univ t)
  constructor
  · have hd := g.contDiffAt_flowMap (k := ∞) l (by decide) (by decide)
      (fun _ _ => d.contDiffAt)
    exact (hd.comp (t,p) (f := fun q => (0,(q.2, γ 0),q.1))
      (contDiffAt_const.prodMk ((contDiffAt_snd.prodMk contDiffAt_const).prodMk contDiffAt_fst))).snd
  · simp only [e]
    exact (hγ t (mem_univ t)).hasDerivAt Filter.univ_mem

public section

/-- Fundamental matrix for a family of linear equations. -/
def fund : ℝ × P → E →L[ℝ] E :=
  solve (fun q => compL ℝ E E E (A q)) (.id ℝ E)

lemma fund_zero (p : P) : fund A (0,p) = .id ℝ E := solve_zero ..

variable {A} [CompleteSpace P] [CompleteSpace E] (h : ContDiff ℝ ∞ A)
include h

lemma smooth_fund : ContDiff ℝ ∞ (fund A) :=
  contDiff_iff_contDiffAt.mpr fun _ =>
    (solve_spec _ ((compL ℝ E E E).contDiff.comp h) _ _ _).1

lemma hasDerivAt_fund (p : P) (t : ℝ) :
    HasDerivAt (fun s => fund A (s,p)) ((A (t,p)).comp (fund A (t,p))) t :=
  (solve_spec _ ((compL ℝ E E E).contDiff.comp h) _ _ _).2

lemma hasDerivAt_fund_apply (p : P) (t : ℝ) (v : E) :
    HasDerivAt (fun s => fund A (s,p) v) (A (t,p) (fund A (t,p) v)) t := by
  have d := (hasDerivAt_fund h p t).clm_apply (hasDerivAt_const t v)
  rwa [map_zero, add_zero] at d

lemma fund_injective (p : P) (t : ℝ) : Function.Injective (fund A (t,p)) := by
  have c : Continuous (fun s => A (s,p)) :=
    h.continuous.comp (continuous_id.prodMk continuous_const)
  intro v w e
  have d (v : E) (s) (_ : s ∈ @univ ℝ) :=
    (hasDerivAt_fund_apply h p s v).hasDerivWithinAt (s := univ)
  have e₀ : fund A (0,p) v = fund A (0,p) w :=
    unique_homogeneous_ode isPreconnected_univ c.continuousOn (d v) (d w)
      (mem_univ t) e (mem_univ 0)
  rw [fund_zero] at e₀
  exact e₀

end

end Fundamental

/-!
## The radial primitive and its error

Given a connection `D` with matrices `K`, integrate an equation `D z = α`
outwards on segments from the center point `a`, with prescribed value
there. The `radial` solution recovers `z` on any convex patch where the
input is exact.

For estimates, both the solution and its error are expressed in terms
of a covariant segment average (`cavg`). In particular, if `e = D z - α`,
then

    i_Y e = 0
    (D_Y + 1)e = i_Y curl_D e = i_Y (curvature z - curl_D α)

for `Y = y - a`, and `e` is the covariant average of that right hand side
(see `radial_error`). This identity does not cost an extra derivative,
even after taking the many derivatives needed in the control problem.
-/

section

/-!
### Segment average

We use the average `avg a` on radial segments with center `a`, extended
purely algebraically for convenience (to get linearity with no
regularity side conditions). This file includes differentiation,
and rescaling along rays.

Separately, in dimension three, this operator will enjoy simple
high-order bounds in Sobolev spaces.
-/

section
open MeasureTheory

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {n : ℕ} (a : V n)

/-- Radial segment parameterization. -/
def ray (y : V n) (t : ℝ) : V n := a + t • (y - a)

section
variable (y : V n) (t : ℝ)

lemma ray_zero : ray a y 0 = a := by simp only [ray, zero_smul, add_zero]
lemma ray_one : ray a y 1 = y := by rw [ray, one_smul, add_sub_cancel]

lemma ray_sub : ray a y t - a = t • (y - a) := add_sub_cancel_left _ _

lemma ray_ray (s : ℝ) : ray a (ray a y t) s = ray a y (t*s) := by
  rw [ray, ray_sub, smul_smul, mul_comm, ray]

lemma deriv_ray : HasDerivAt (ray a y) (y-a) t := by
  have d := ((hasDerivAt_id' t).smul_const (y-a)).const_add a
  rwa [one_smul] at d

lemma deriv_ray_comp {f : V n → E} (hf : DifferentiableAt ℝ f (ray a y t)) :
    HasDerivAt (fun s => f (ray a y s)) (fderiv ℝ f (ray a y t) (y-a)) t :=
  hf.hasFDerivAt.comp_hasDerivAt t (deriv_ray a y t)

lemma continuous_ray : Continuous (ray a y) :=
  continuous_iff_continuousAt.mpr fun s => (deriv_ray a y s).continuousAt

lemma smooth_ray : ContDiff ℝ ∞ (fun p : V n × ℝ => ray a p.1 p.2) :=
  contDiff_const.add (contDiff_snd.smul (contDiff_fst.sub contDiff_const))

end

private lemma exists_avg : ∃ A : (V n → E) →ₗ[ℝ] (V n → E),
    ∀ f, Continuous f → A f = fun y => ∫ t in Icc (0:ℝ) 1, f (ray a y t) := by
  let S : Submodule ℝ (V n → E) :=
    { carrier := {f | Continuous f}
      zero_mem' := continuous_const
      add_mem' := fun hf hg => Continuous.add hf hg
      smul_mem' := fun c _ hf => Continuous.const_smul hf c }
  have hi (f : S) (y) : IntegrableOn (fun t => f.val (ray a y t)) (Icc 0 1) :=
    ((show Continuous f.val from f.property).comp (continuous_ray a y))
      |>.continuousOn |>.integrableOn_compact isCompact_Icc
  let B : S →ₗ[ℝ] (V n → E) :=
    { toFun := fun f y => ∫ t in Icc (0:ℝ) 1, f.val (ray a y t)
      map_add' := fun f g => funext fun y => integral_add (hi f y) (hi g y)
      map_smul' := fun c f => funext fun y =>
        integral_smul c (fun t => f.val (ray a y t)) }
  obtain ⟨A,hA⟩ := B.exists_extend
  exact ⟨A, fun f hf => LinearMap.congr_fun hA (⟨f,hf⟩ : S)⟩

def avg : (V n → E) →ₗ[ℝ] (V n → E) := (exists_avg a).choose

variable {f : V n → E}

lemma avg_eq (hf : Continuous f) :
    avg a f = fun y => ∫ t in Icc (0:ℝ) 1, f (ray a y t) :=
  (exists_avg a).choose_spec _ hf

lemma contDiff_avg {m : ℕ∞ω} (hm : m ≤ ∞) (hf : ContDiff ℝ m f) :
    ContDiff ℝ m (avg a f) := by
  rw [avg_eq a hf.continuous, contDiff_iff_contDiffAt]
  have hc := hf.comp ((smooth_ray a).of_le hm)
  exact fun _ => contDiffAt_setIntegral_compact isCompact_Icc
    (fun _ _ => hc.contDiffAt) (ne_of_lt (lt_of_le_of_lt hm (by decide)))

lemma iteratedFDeriv_avg {j : ℕ} (hf : ContDiff ℝ j f) (y : V n) :
    iteratedFDeriv ℝ j (avg a f) y = ∫ t in Icc (0:ℝ) 1,
      iteratedFDeriv ℝ j (fun z => f (ray a z t)) y := by
  rw [avg_eq a hf.continuous]
  have hc := hf.comp ((smooth_ray a).of_le (by
    rw [← WithTop.coe_natCast]; exact WithTop.coe_le_coe.mpr le_top))
  exact iteratedFDeriv_setIntegral_compact isCompact_Icc
    (fun _ _ => hc.contDiffAt)

lemma deriv_avg [CompleteSpace E] (hf : Continuous f) (y : V n) (t : ℝ) :
    HasDerivAt (fun s => s • avg a f (ray a y s)) (f (ray a y t)) t := by
  let g := f ∘ ray a y
  have hg : Continuous g := hf.comp (continuous_ray a y)
  have e (s : ℝ) : s • avg a f (ray a y s) = ∫ r in 0..s, g r := by
    simp only [avg_eq a hf]
    rw [integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one]
    simp only [ray_ray]
    simpa only [mul_zero, mul_one] using!
      intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) g s
  simp_rw [e]
  exact intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
    (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt

end

open Fundamental

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {n : ℕ} (K : V n → Fin n → (E →L[ℝ] E)) (a : V n)

lemma smooth_rel (i : Fin n) :
    ContDiff ℝ ∞ (fun y => (y-a) i) :=
  contDiff_pi.mp (contDiff_id.sub contDiff_const) i

/-! ### Radially parallel frame -/

def mat (p : ℝ × V n) : E →L[ℝ] E :=
  -(∑ i, (p.2-a) i • K (ray a p.2 p.1) i)

def frame (y : V n) : E →L[ℝ] E := fund (mat K a) (1,y)

section
variable {K a}

lemma smooth_mat (hK : ContDiff ℝ ∞ K) : ContDiff ℝ ∞ (mat K a) := by
  have h := (smooth_ray a).comp (contDiff_snd.prodMk contDiff_fst)
  exact (ContDiff.sum fun i _ =>
    ((smooth_rel a i).comp contDiff_snd).smul ((contDiff_pi.mp hK i).comp h)).neg

lemma cont_mat (hK : ContDiff ℝ ∞ K) (y : V n) :
    Continuous (fun t => mat K a (t,y)) :=
  (smooth_mat hK).continuous.comp (continuous_id.prodMk continuous_const)

lemma mat_ray (y : V n) (t s : ℝ) :
    mat K a (s, ray a y t) = t • mat K a (t*s,y) := by
  simp only [mat, ray_ray, ray_sub, Pi.smul_apply, smul_eq_mul, mul_smul,
    smul_neg, Finset.smul_sum]

variable [FiniteDimensional ℝ E] (hK : ContDiff ℝ ∞ K)
include hK

lemma smooth_frame : ContDiff ℝ ∞ (frame K a) :=
  (smooth_fund (smooth_mat hK)).comp (contDiff_const.prodMk contDiff_id)

lemma inv_frame (y : V n) : (frame K a y).IsInvertible :=
  let e := (frame K a y).toLinearMap.linearEquivOfInjective
    (fund_injective (smooth_mat hK) _ _) rfl
  ⟨e.toContinuousLinearEquiv,rfl⟩

lemma smooth_inverse : ContDiff ℝ ∞ (fun y => (frame K a y).inverse) :=
  contDiff_iff_contDiffAt.mpr fun y =>
    (inv_frame hK y).contDiffAt_map_inverse.comp y (smooth_frame hK).contDiffAt

lemma frame_ray (y : V n) (t : ℝ) :
    frame K a (ray a y t) = fund (mat K a) (t,y) := by
  apply ContinuousLinearMap.ext
  intro v
  let z := ray a y t
  let f x s := fund (mat K a) (s,x) v
  have d (x s) : HasDerivAt (f x) (mat K a (s,x) (f x s)) s :=
    hasDerivAt_fund_apply (smooth_mat hK) _ _ v
  have d' (s) : HasDerivAt (fun r => f y (t*r)) (mat K a (s,z) (f y (t*s))) s := by
    have h : HasDerivAt (fun r => t*r) t s := by
      simpa only [mul_one] using (hasDerivAt_id' s).const_mul t
    dsimp only [z]
    rw [mat_ray]
    exact (d y _).scomp s h
  have h0 : f z 0 = f y (t*0) := by rw [mul_zero]; simp only [f, fund_zero]
  have h1 : f z 1 = f y (t*1) :=
    unique_homogeneous_ode isPreconnected_univ (cont_mat hK z).continuousOn
      (fun s _ => (d z s).hasDerivWithinAt)
      (fun s _ => (d' s).hasDerivWithinAt) (mem_univ 0) h0 (mem_univ 1)
  rw [mul_one] at h1
  exact h1

lemma frame_center : frame K a a = .id ℝ E := by
  simpa only [ray_zero, fund_zero] using frame_ray (a := a) hK a 0

lemma deriv_frame (y : V n) (t : ℝ) :
    HasDerivAt (fun s => frame K a (ray a y s))
      ((mat K a (t,y)).comp (frame K a (ray a y t))) t := by
  simp only [frame_ray hK]
  exact hasDerivAt_fund (smooth_mat hK) _ _

end

/-! ### Covariant segment average -/

@[expose] public def liftMap (M : V n → E →L[ℝ] E) : (V n → E) →ₗ[ℝ] (V n → E) where
  toFun f y := M y (f y)
  map_add' f g := funext fun y => (M y).map_add (f y) (g y)
  map_smul' t f := funext fun y => (M y).map_smul t (f y)

def cavg : (V n → E) →ₗ[ℝ] (V n → E) :=
  (liftMap (frame K a)).comp
    ((avg a).comp (liftMap (fun y => (frame K a y).inverse)))

lemma cavg_eq (f : V n → E) :
    cavg K a f = fun y => frame K a y
      (avg a (fun x => (frame K a x).inverse (f x)) y) := by rfl

section
variable {K a} [FiniteDimensional ℝ E] (hK : ContDiff ℝ ∞ K) {f : V n → E}
include hK

lemma contDiff_cavg {m : ℕ∞ω} (hm : m ≤ ∞) (hf : ContDiff ℝ m f) :
    ContDiff ℝ m (cavg K a f) := by
  rw [cavg_eq]
  exact ((smooth_frame hK).of_le hm).clm_apply
    (contDiff_avg a hm (((smooth_inverse hK).of_le hm).clm_apply hf))

lemma deriv_cavg (hf : Continuous f) (y : V n) (t : ℝ) :
    HasDerivAt (fun s => s • cavg K a f (ray a y s))
      (mat K a (t,y) (t • cavg K a f (ray a y t)) + f (ray a y t)) t := by
  let g x := (frame K a x).inverse (f x)
  have hg : Continuous g := (smooth_inverse hK).continuous.clm_apply hf
  have e (s : ℝ) : s • cavg K a f (ray a y s) =
      frame K a (ray a y s) (s • avg a g (ray a y s)) :=
    (map_smul (frame K a (ray a y s)) s _).symm
  simp only [e]
  have d := (deriv_frame (a := a) hK y t).clm_apply (deriv_avg a hg y t)
  have inv : frame K a (ray a y t) (g (ray a y t)) = f (ray a y t) :=
    (inv_frame hK _).self_apply_inverse _
  rw [inv] at d
  exact d

end

lemma deriv_ray_conn (f : V n → E) (y : V n) (t : ℝ)
    (hf : DifferentiableAt ℝ f (ray a y t)) :
    HasDerivAt (fun s => f (ray a y s))
      (mat K a (t,y) (f (ray a y t)) + ∑ i, (y-a) i • connPd K i f (ray a y t)) t := by
  simp only [sum_smul_connPd, mat, neg_apply, neg_add_eq_sub,
    add_sub_cancel_right]
  exact deriv_ray_comp a y t hf

variable {K a} in
lemma eq_cavg [FiniteDimensional ℝ E] (hK : ContDiff ℝ ∞ K) {f g : V n → E}
    (hf : Continuous f) (hg : Differentiable ℝ g)
    (he : ∀ x, (∑ i, (x-a) i • connPd K i g x) + g x = f x) :
    g = cavg K a f := by
  funext y
  have d (t : ℝ) : HasDerivAt (fun s => s • g (ray a y s))
      (mat K a (t,y) (t • g (ray a y t)) + f (ray a y t)) t := by
    have h := (hasDerivAt_id' t).smul (deriv_ray_conn K a g y t (hg _))
    simp only [← he, ray_sub, Pi.smul_apply, smul_eq_mul, mul_smul,
      ← Finset.smul_sum, map_smul, ← add_assoc, ← smul_add]
    rw [one_smul] at h
    exact h
  have h : (1:ℝ) • g (ray a y 1) = (1:ℝ) • cavg K a f (ray a y 1) :=
    unique_linear_ode (b := fun t => f (ray a y t))
      isPreconnected_univ (cont_mat hK y).continuousOn
      (fun t _ => (d t).hasDerivWithinAt)
      (fun t _ => (deriv_cavg hK hf y t).hasDerivWithinAt)
      (mem_univ 0) (by rw [zero_smul, zero_smul]) (mem_univ 1)
  rwa [ray_one, one_smul, one_smul] at h

/-! ### Radial integration -/

def col (i : Fin n) : (V n → Fin n → E) →ₗ[ℝ] (V n → E) where
  toFun α y := α y i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def radial : ((V n → Fin n → E) × E) →ₗ[ℝ] (V n → E) where
  toFun p y := frame K a y p.2 + ∑ i, (y-a) i • cavg K a (col i p.1) y
  map_add' p q := by
    ext y
    simp only [Prod.fst_add, Prod.snd_add, map_add, Pi.add_apply, smul_add, Finset.sum_add_distrib]
    rw [add_add_add_comm]
  map_smul' c p := by
    ext y
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, Pi.smul_apply, RingHom.id_apply,
      smul_add, Finset.smul_sum, smul_comm c]

lemma radial_eq (α : V n → Fin n → E) (v : E) :
    radial K a (α,v) = fun y =>
      frame K a y v + ∑ i, (y-a) i • cavg K a (fun x => α x i) y := by rfl

section
variable {K a} [FiniteDimensional ℝ E] (hK : ContDiff ℝ ∞ K)
  {α : V n → Fin n → E} {v : E}
include hK

lemma contDiff_radial {m : ℕ∞ω} (hm : m ≤ ∞) (ha : ContDiff ℝ m α) :
    ContDiff ℝ m (radial K a (α,v)) := by
  rw [radial_eq]
  exact (((smooth_frame hK).of_le hm).clm_apply contDiff_const).add
    (ContDiff.sum fun i _ =>
      ((smooth_rel a i).of_le hm).smul (contDiff_cavg hK hm (contDiff_pi.mp ha i)))

lemma radial_center : radial K a (α,v) a = v := by
  simp only [radial_eq, frame_center hK, sub_self, Pi.zero_apply, zero_smul, Finset.sum_const_zero,
    add_zero, ContinuousLinearMap.id_apply]

lemma deriv_radial (ha : Continuous α) (y : V n) (t : ℝ) :
    HasDerivAt (fun s => radial K a (α,v) (ray a y s))
      (mat K a (t,y) (radial K a (α,v) (ray a y t)) + ∑ i, (y-a) i • α (ray a y t) i) t := by
  let b := mat K a (t,y)
  let term (i : Fin n) (s : ℝ) := s • cavg K a (fun x => α x i) (ray a y s)
  have e (s : ℝ) : radial K a (α,v) (ray a y s) =
      frame K a (ray a y s) v + ∑ i, (y-a) i • term i s := by
    simp only [radial_eq, ray_sub, Pi.smul_apply, smul_eq_mul, mul_smul, term,
      smul_comm s]
  have dv := (deriv_frame (a := a) hK y t).clm_apply (hasDerivAt_const t v)
  rw [map_zero, add_zero] at dv
  have di (i) : HasDerivAt (term i) (b (term i t) + α (ray a y t) i) t :=
    deriv_cavg hK (continuous_pi_iff.mp ha i) y t
  simp only [e, map_add, map_sum, map_smul, add_assoc, ← Finset.sum_add_distrib, ← smul_add]
  exact dv.add (HasDerivAt.fun_sum fun i _ => (di i).const_smul ((y-a) i))

/-- Exact left inverse on a convex set, with anchored value. -/
lemma radial_exact {S : Set (V n)} {u : V n → E} (hS : Convex ℝ S)
    (ha : a ∈ S) (hα : Continuous α) (hu : ∀ x ∈ S, DifferentiableAt ℝ u x)
    (he : ∀ x ∈ S, ∀ i, connPd K i u x = α x i) :
    EqOn (radial K a (α,u a)) u S := by
  intro y hy
  let f (t : ℝ) := ∑ i, (y-a) i • α (ray a y t) i
  have d (t : ℝ) (ht : t ∈ Icc 0 1) : HasDerivAt (fun s => u (ray a y s))
      (mat K a (t,y) (u (ray a y t)) + f t) t := by
    have hr : ray a y t ∈ S := hS.add_smul_sub_mem ha hy ht
    simpa only [f, he _ hr] using deriv_ray_conn K a u y t (hu _ hr)
  rw [← ray_one a y]
  exact unique_linear_ode (b := f) isPreconnected_Icc (cont_mat hK y).continuousOn
    (fun t _ => (deriv_radial hK hα y t).hasDerivWithinAt)
    (fun t h => (d t h).hasDerivWithinAt)
    (left_mem_Icc.mpr zero_le_one) (by rw [ray_zero, radial_center hK])
    (right_mem_Icc.mpr zero_le_one)

lemma trace_zero (ha : ContDiff ℝ 2 α) (y : V n) :
    (∑ i, (y-a) i • (connPd K i (radial K a (α,v)) y - α y i)) = 0 := by
  let z := radial K a (α,v)
  have dz := (contDiff_radial (a := a) (v := v) hK (by decide) ha).differentiable (by decide)
  have h := (deriv_ray_conn K a z y 1 (dz _)).unique (deriv_radial hK ha.continuous y 1)
  rw [ray_one] at h
  simp only [smul_sub, Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr (add_left_cancel h)

lemma radial_gauge {e : V n → Fin n → E} (he : ContDiff ℝ 1 e)
    (h : ∀ y, (∑ i, (y-a) i • e y i) = 0) (j : Fin n) :
    (fun y => e y j) = cavg K a (fun y => ∑ i, (y-a) i • connCurl K i j e y) := by
  have hc (i) : ContDiff ℝ 0 (connCurl K i j e) :=
    contDiff_connCurl (hK.of_le (by decide)) he i j (by decide)
  have de := he.differentiable one_ne_zero
  refine eq_cavg hK ?_ (differentiable_pi.mp de j) ?_
  · exact continuous_finsetSum _ fun i _ =>
      (smooth_rel a i).continuous.smul (hc i).continuous
  intro y
  have dy : DifferentiableAt ℝ (fun y => y-a) y :=
    differentiableAt_id.sub (differentiableAt_const a)
  have py : pd j (fun x => x-a) y = Pi.single j 1 := by
    change pd j (fun x => id x-a) y = _
    rw [pd_fun_sub differentiableAt_id (differentiableAt_const a),
      pd_const, pd_id, sub_zero]
  have hh := conn_cartan K (de y) dy j
  rw [py, funext h, connPd_zero, add_zero] at hh
  simpa [Pi.single_apply] using hh

/-- Error formula by the covariant Cartan identity. -/
lemma radial_error (ha : ContDiff ℝ 2 α) (j : Fin n) :
    (fun y => connPd K j (radial K a (α,v)) y - α y j) =
      cavg K a (fun y => ∑ i, (y-a) i •
        (connCurv K i j y (radial K a (α,v) y) - connCurl K i j α y)) := by
  let z := radial K a (α,v)
  have hz : ContDiff ℝ 2 z := contDiff_radial hK (by decide) ha
  have hd : ContDiff ℝ 1 (connD K z) :=
    contDiff_connD (hK.of_le (by decide)) hz (by decide)
  let e y := connD K z y - α y
  have he : ContDiff ℝ 1 e := hd.sub (ha.of_le (by decide))
  have ce (i y) : connCurl K i j e y =
      connCurv K i j y (z y) - connCurl K i j α y := by
    dsimp only [e]
    rw [connCurl_sub (hd.differentiable one_ne_zero y) (ha.differentiable (by decide) y),
      connCurl_connD (hK.differentiable (by decide) y) hz.contDiffAt]
  have h := radial_gauge hK he (trace_zero hK ha) j
  simp only [ce] at h
  exact h

end

end

/-!
## Patched primitive with gain

Proof of `exists_piece`. We show gain on a convex region by
estimating the radial average, then assemble a localized primitive.
-/

section

/-!
### Three-dimensional derivative estimate for radial segment average

In a derivative of positive order `j` there is a factor `t^j` from
differentiating the contracted argument. This offsets the
`t^(-3/2)` cost in L²: e.g. writing `t=s²`, even for `j=1` we can
use Minkowski with a uniform bound.
-/

section
open MeasureTheory SmoothBranching.Gauge

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {S : Set (V 3)} {a : V 3} {f : V 3 → E} {j : ℕ} {r : ℝ}

lemma L2_homothety (hS : IsCompact S) (h : Convex ℝ S) (ha : a ∈ S)
    (hf : Continuous f) (hb : L2 (volume.restrict S) f r)
    {s : ℝ} (hs : s ∈ Ioc 0 1) :
    L2 (volume.restrict S) (fun y => s^3 • f (ray a y (s^2))) r := by
  have ht : s^2 ∈ Icc (0:ℝ) 1 := ⟨sq_nonneg _, pow_le_one₀ hs.1.le hs.2⟩
  let R y := ray a y (s^2)
  have hsub : R '' S ⊆ S :=
    image_subset_iff.mpr fun _ hy => h.add_smul_sub_mem ha hy ht
  let D := s^2 • ContinuousLinearMap.id ℝ (V 3)
  have hd (y) : HasFDerivAt R D y :=
    (((hasFDerivAt_id y).sub_const a).const_smul (s^2)).const_add a
  have hi : InjOn R S := by
    intro x _ y _ he
    have ht0 := pow_ne_zero 2 hs.1.ne'
    exact sub_left_inj.mp (smul_right_injective _ ht0 (add_left_cancel he))
  have det : D.det = (s^3)^2 := by
    change LinearMap.det (s^2 • (LinearMap.id : V 3 →ₗ[ℝ] V 3)) = _
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one,
      show Module.finrank ℝ (V 3) = 3 by simp [V]]
    ring
  have hc : Continuous R := continuous_iff_continuousAt.mpr fun y => (hd y).continuousAt
  refine ⟨hb.1, fun y => ‖s^3 • f (R y)‖^2, ?_, Filter.Eventually.of_forall (fun _ => le_rfl), ?_⟩
  · have hcont := ((hf.comp hc).const_smul (s^3)).norm.pow 2
    exact hcont.continuousOn.integrableOn_compact hS
  have hr := (hb.lsubset hsub).lintegral_sq
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hS.measurableSet
    (fun y _ => (hd y).hasFDerivWithinAt) hi] at hr
  simpa only [OneTwo.pow_two, det, abs_sq, smul_eq_mul, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs] using hr

lemma subst_square {g : ℝ → E} (hg : Continuous g) :
    ∫ t in Icc (0:ℝ) 1, g t =
      ∫ s in Ioc (0:ℝ) 1, (2*s) • g (s^2) := by
  have hd (x : ℝ) : HasDerivAt (fun s => s^2) (2*x) x := by
    simpa only [sq, two_mul, mul_one, one_mul] using! (hasDerivAt_id' x).mul (hasDerivAt_id' x)
  rw [integral_Icc_eq_integral_Ioc]
  have h := intervalIntegral.integral_deriv_smul_comp
    (a := 0) (b := 1) (f' := fun x => 2*x) (fun x _ => hd x)
    (continuous_const.mul continuous_id).continuousOn hg
  simpa only [zero_pow (by decide : 2 ≠ 0), one_pow, Function.comp_apply,
    intervalIntegral.integral_of_le zero_le_one] using h.symm

lemma L2_weighted (hS : IsCompact S) (h : Convex ℝ S) (ha : a ∈ S)
    (hf : Continuous f) (hb : L2 (volume.restrict S) f r) (hj : 0 < j) :
    L2 (volume.restrict S)
      (fun y => ∫ t in Icc (0:ℝ) 1, t^j • f (ray a y t)) (2*r) := by
  let v (s : ℝ) y := (2*s) • ((s^2)^j • f (ray a y (s^2)))
  have e (y) : ∫ t in Icc (0:ℝ) 1, t^j • f (ray a y t) =
      ∫ s in Ioc (0:ℝ) 1, v s y :=
    subst_square ((continuous_id.pow _).smul (hf.comp (continuous_ray a y)))
  simp only [e]
  have hc : Continuous (Function.uncurry v) := by
    have hr := (smooth_ray a).continuous.comp (continuous_snd.prodMk (continuous_fst.pow 2))
    exact (continuous_const.mul continuous_fst).smul
      (((continuous_fst.pow 2).pow j).smul (hf.comp hr))
  let : IsProbabilityMeasure (volume.restrict (Ioc (0:ℝ) 1)) := ⟨by simp⟩
  apply ball.lminkowski hc.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  apply (L2_homothety hS h ha hf hb hs).lscale (by norm_num)
  intro y
  dsimp only [v]
  have hs0 := hs.1.le
  rw [smul_smul, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity), ← mul_assoc 2 (s^3)]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [mul_assoc, ← pow_mul, ← pow_succ']
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hs0 hs.2 (by omega)) (by norm_num)

lemma iter_ray (hf : ContDiff ℝ j f) (t : ℝ) (y : V 3) :
    iteratedFDeriv ℝ j (fun z => f (ray a z t)) y =
      t^j • iteratedFDeriv ℝ j f (ray a y t) := by
  let g := fun x => f (a+x)
  have hg : ContDiff ℝ j g := hf.comp (contDiff_const.add contDiff_id)
  simp only [ray, sub_eq_add_neg]
  change iteratedFDeriv ℝ j (fun z => g (t • (z + -a))) y = _
  rw [iteratedFDeriv_comp_add_right (f := fun x => g (t • x)),
    iteratedFDeriv_comp_const_smul t hg]
  simp only [g, iteratedFDeriv_comp_add_left]

theorem L2_iter_avg (hS : IsCompact S) (h : Convex ℝ S) (ha : a ∈ S)
    (hf : ContDiff ℝ j f) (hb : L2 (volume.restrict S) (iteratedFDeriv ℝ j f) r)
    (hj : 0 < j) :
    L2 (volume.restrict S) (iteratedFDeriv ℝ j (avg a f)) (2*r) := by
  rw [funext (iteratedFDeriv_avg a hf)]
  simp only [iter_ray hf]
  exact L2_weighted hS h ha (hf.continuous_iteratedFDeriv le_rfl) hb hj

end

/-!
### Gain for the radial primitive on a convex region

The average preserves the sup and Sobolev smallness. The error
identity promotes smallness of the primitive itself to the same
for its error; this lets us gain one derivative on the primitive,
then conclude at full order also for the error.
-/

section
open MeasureTheory SmoothBranching.Ultra SmoothBranching.Gauge

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {K : V 3 → Fin 3 → (E →L[ℝ] E)} {S : Set (V 3)} {a : V 3}
  {w : Hy ℝ} {m : ℕ} {f : Hy (V 3 → E)}

lemma avg_tiny (hf : Tiny S w m f) (h : Convex ℝ S) (ha : a ∈ S) :
    Tiny S w m (avg a f) := by
  refine Tiny.of_iter hf.compact (hf.cd.mono fun hc => contDiff_avg a (nat_le_inf m) hc) ?_ ?_
  · intro y hy c hc
    have hb : Ev (∀ x ∈ S, ‖f x‖ ≤ c * |w|) := by
      refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
      simpa only [abs_norm] using hf.low x hx hc
    filter_upwards [hf.cd, hy, hb] with i hd hy hb
    simp only [abs_norm, avg_eq a hd.continuous]
    simpa only [Real.volume_real_Icc, sub_zero, max_eq_left zero_le_one, mul_one] using
      norm_setIntegral_le_of_norm_le_const (μ := volume) (f := fun t => f (ray a y t))
        isCompact_Icc.measure_lt_top (fun _ ht => hb _ (h.add_smul_sub_mem ha hy ht))
  · intro j hj hjm
    obtain ⟨r, hr, e⟩ := hf.iter hjm
    refine ⟨2*r, ?_, Budget.little_base.mpr
      ((Bound.rfl.const_mul 2).trans_little (Budget.little_base.mp e))⟩
    filter_upwards [(hf.mono hjm).cd, hr] with i hd hr
    exact L2_iter_avg hf.compact h ha hd hr hj

variable [FiniteDimensional ℝ E]

lemma cavg_tiny (hK : ContDiff ℝ ∞ K) (h : Convex ℝ S) (ha : a ∈ S)
    (hf : Tiny S w m f) :
    Tiny S w m (cavg K a f) := by
  simp only [cavg_eq]
  exact (avg_tiny (hf.clm (smooth_inverse hK)) h ha).clm (smooth_frame hK)

lemma radial_gain (hK : ContDiff ℝ ∞ K) (h : Convex ℝ S) (ha : a ∈ S)
    {α : Hy (V 3 → Fin 3 → E)} {v : Hy E}
    (hα : Source K S w m α) (hv : ‖v‖ ≺₀ w) :
    Gain K S w m α (radial K a (α,v)) := by
  let z : Hy (V 3 → E) := radial K a (α,v)
  have dz : Ev (Differentiable ℝ z) :=
    hα.cd.mono fun hc => (contDiff_radial hK (by decide) hc).differentiable (by decide)
  have err {k : ℕ} (hk : k ≤ m) (hz : Tiny S w k z) (j) :
      Tiny S w k (fun y => connPd K j z y - α y j) := by
    let term : Hy (Fin 3 → V 3 → E) := fun i y => (y-a) i •
      (connCurv K i j y (z y) - connCurl K i j α y)
    have ht (i : Fin 3) : Tiny S w k (term i) := by
      have hR := contDiff_iff_contDiffAt.mpr fun _ => smooth_connCurv hK.contDiffAt i j
      exact ((hz.clm hR).sub ((hα.curl i j).mono hk)).smul (smooth_rel a i)
    have hs := Tiny.sum (s := Finset.univ) hz.compact (fun i _ => ht i)
    exact (cavg_tiny hK h ha hs).congr (hα.cd.mono fun hc => (radial_error hK hc j).symm)
  have hz' : Tiny S w (m-1) z := by
    simp only [z, radial_eq]
    refine ((Tiny.const hα.compact hv).clm (smooth_frame hK)).add ?_
    exact Tiny.sum hα.compact fun i _ =>
      (cavg_tiny hK h ha (hα.tiny i)).smul (smooth_rel a i)
  have hz : Tiny S w m z := by
    refine Tiny.of_pd hz' dz (fun i => ?_)
    have h1 := (err (Nat.sub_le ..) hz' i).add (hα.tiny i)
    refine (h1.sub (hz'.clm (contDiff_pi.mp hK i))).congr ?_
    exact .of_forall (funext fun y => by rw [connPd, sub_add_cancel, add_sub_cancel_right])
  exact ⟨dz, hz, err le_rfl hz⟩

end

/-!
### Assembling a patched primitive

Knowing how to read the value at one point, we can construct a localized
primitive on any ball there by radial integration. This also lets us
read the value at nearby points. Thus in a connected region, an anchor
at one point suffices. We finally assemble on compact sets by a simple
cutoff induction.
-/

open SmoothBranching.Ultra Metric Filter Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {K : V 3 → Fin 3 → (E →L[ℝ] E)} {D : Set (V 3)} {a : V 3}

/-- Can recover the value at `x`, with low control. -/
def Seed (K : V 3 → Fin 3 → (E →L[ℝ] E)) (D : Set (V 3)) (a x : V 3) : Prop :=
  ∃ L : ((V 3 → Fin 3 → E) × E) →ₗ[ℝ] E,
    (∀ (α : V 3 → Fin 3 → E) (u : V 3 → E), Continuous α →
      (∀ y ∈ D, DifferentiableAt ℝ u y) →
      (∀ y ∈ D, ∀ i, connPd K i u y = α y i) →
      L (α,u a) = u x) ∧
    (∀ (w : Hy ℝ) (m : ℕ) (α : Hy (V 3 → Fin 3 → E)) (v : Hy E),
      Source K D w m α → ‖v‖ ≺₀ w → ‖L (α,v)‖ ≺₀ w)

lemma seed_start : Seed K D a a :=
  ⟨.snd .., fun _ _ _ _ _ => rfl, fun _ _ _ _ _ h => h⟩

lemma seed_of_piece (p : Piece K D a) {x : V 3} (hx : x ∈ D)
    (hw : p.wt x = 1) : Seed K D a x := by
  refine ⟨(LinearMap.proj x).comp p.op, ?_, ?_⟩
  · intro α u hc hu he
    change p.op _ x = _
    rw [p.recovers hc hu he x hx, hw, one_smul]
  · intro w m α v h hv
    exact (p.gain h hv).tiny.low x (.of_forall hx)

@[expose] public def cut (χ : V 3 → ℝ) : (V 3 → E) →ₗ[ℝ] (V 3 → E) where
  toFun f y := χ y • f y
  map_add' _ _ := funext fun _ => smul_add ..
  map_smul' _ _ := funext fun _ => smul_comm _ _ _

section
variable [FiniteDimensional ℝ E]

lemma make_piece (hK : ContDiff ℝ ∞ K) {x b : V 3}
    (χ : ContDiffBump b) (hsub : closedBall b χ.rOut ⊆ D)
    (hx : x ∈ closedBall b χ.rOut) (hs : Seed K D a x) :
    ∃ p : Piece K D a, p.wt = χ := by
  let S := closedBall b χ.rOut
  have hcv : Convex ℝ S := convex_closedBall ..
  have hχ (y) (hy : y ∉ S) : χ y = 0 :=
    χ.zero_of_le_dist (le_of_not_ge hy)
  obtain ⟨L,hL,hg⟩ := hs
  let R := (radial K x).comp ((LinearMap.fst ..).prod L)
  refine ⟨⟨(cut χ).comp R, χ, χ.contDiff, ?_, ?_, ?_⟩, rfl⟩
  · intro α v hc
    change ContDiff ℝ ∞ (fun y => χ y • radial K x (α,L (α,v)) y)
    exact χ.contDiff.smul (contDiff_radial hK le_rfl hc)
  · intro α u hc hu he y _
    change χ y • radial K x (α,L (α,u a)) y = _
    by_cases hy : y ∈ S
    · rw [hL α u hc hu he, radial_exact hK hcv hx hc
        (fun _ h => hu _ (hsub h)) (fun _ h => he _ (hsub h)) hy]
    · rw [hχ y hy, zero_smul, zero_smul]
  · intro w m α v h hv
    have hR := radial_gain hK hcv hx
      (h.restrict (isCompact_closedBall ..) hsub)
      (hg w m α v h hv)
    refine (hR.smul hK χ.contDiff).transfer h.compact (.of_forall fun y hy => ?_)
    simp only [hχ y hy, zero_smul, implies_true, and_self]

lemma step (hK : ContDiff ℝ ∞ K) {x : V 3} (hx : D ∈ 𝓝 x) :
    ∀ᶠ y in 𝓝 x, Seed K D a x ↔ Seed K D a y := by
  obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.mp hx
  let χ : ContDiffBump x := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  have hx' := mem_closedBall_self (x := x) hr.le
  filter_upwards [closedBall_mem_nhds x hr, χ.eventuallyEq_one] with y hy he
  constructor
  · intro hs
    obtain ⟨p,hp⟩ := make_piece hK χ hsub hx' hs
    exact seed_of_piece p (hsub hy) (by rw [hp]; exact he)
  · intro hs
    obtain ⟨p,hp⟩ := make_piece hK χ hsub hy hs
    exact seed_of_piece p (hsub hx') (by rw [hp]; exact χ.eventuallyEq_one.eq_of_nhds)

lemma piece_local (hK : ContDiff ℝ ∞ K) {O : Set (V 3)} (ho : IsPreconnected O)
    (hD : ∀ x ∈ O, D ∈ 𝓝 x) (ha : a ∈ O) {x} (hx : x ∈ O) :
    ∃ p : Piece K D a, p.wt =ᶠ[𝓝 x] 1 := by
  have hs := ho.induction₂ (fun x y => Seed K D a x ↔ Seed K D a y)
    (fun y hy => (step hK (hD y hy)).filter_mono nhdsWithin_le_nhds)
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) ha hx
  obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.mp (hD x hx)
  let χ : ContDiffBump x := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  obtain ⟨p,hp⟩ := make_piece hK χ hsub (mem_closedBall_self hr.le) (hs.mp seed_start)
  exact ⟨p, by rw [hp]; exact χ.eventuallyEq_one⟩

end

lemma join_piece (hK : ContDiff ℝ ∞ K) (p q : Piece K D a) :
    ∃ r : Piece K D a, r.wt = fun y => p.wt y + (1 - p.wt y)*q.wt y := by
  let c y := 1 - p.wt y
  have hc : ContDiff ℝ ∞ c := contDiff_const.sub p.smooth_wt
  refine ⟨⟨p.op + (cut c).comp q.op, _,
    p.smooth_wt.add (hc.mul q.smooth_wt), ?_, ?_, ?_⟩, rfl⟩
  · intro α v h
    exact (p.smooth h (v := v)).add (hc.smul (q.smooth h (v := v)))
  · intro α u h hu he y hy
    change p.op _ y + c y • q.op _ y = _
    rw [p.recovers h hu he y hy, q.recovers h hu he y hy, add_smul, mul_smul]
  · intro w m α v h hv
    simp only [add_smul, mul_smul]
    exact (p.gain h hv).add ((q.gain h hv).smul hK hc)

/-- A parametrix with weight one around the target compact set. -/
public theorem exists_piece [FiniteDimensional ℝ E] (hK : ContDiff ℝ ∞ K)
    {O : Set (V 3)} (ho : IsPreconnected O) (hD : ∀ x ∈ O, D ∈ 𝓝 x) (ha : a ∈ O)
    {T : Set (V 3)} (hT : IsCompact T) (hsub : T ⊆ O) :
    ∃ p : Piece K D a, ∀ x ∈ T, p.wt =ᶠ[𝓝 x] 1 := by
  refine hT.induction_on ?_ ?_ ?_ ?_
  · obtain ⟨p, _⟩ := piece_local hK ho hD ha ha
    exact ⟨p, fun _ hx => hx.elim⟩
  · rintro _ _ h ⟨p,hp⟩
    exact ⟨p, fun x hx => hp x (h hx)⟩
  · rintro _ _ ⟨p,hp⟩ ⟨q,hq⟩
    obtain ⟨r,hr⟩ := join_piece hK p q
    refine ⟨r, fun x hx => ?_⟩
    rw [hr]
    rcases hx with hx | hx
    · exact (hp x hx).mono fun y hy => by
        simp only [hy, Pi.one_apply, sub_self, zero_mul, add_zero]
    · exact (hq x hx).mono fun y hy => by
        simp only [hy, Pi.one_apply, mul_one, add_sub_cancel]
  · intro x hx
    obtain ⟨p,hp⟩ := piece_local hK ho hD ha (hsub hx)
    exact ⟨_, mem_nhdsWithin_of_mem_nhds hp.eventuallyEq_nhds, p, fun _ h => h⟩

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge.Primitive
