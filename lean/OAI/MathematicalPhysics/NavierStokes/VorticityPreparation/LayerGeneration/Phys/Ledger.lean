module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Phys.Transcript
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Phys.CoarseNormsAndExternalFields
import OAI.Analysis.NormEstimates.Triangle

/-!
# Differentiating the physical fields

We need parameter variations of physical fields for the graph readout.
Represent them as real parameter derivatives in bounded spatial jets, with
estimates uniform in time (`Echo`). We can differentiate all our PDE in
this class. Below we turn the shots on a chord into a ledger of physical
estimates including variation equations.

In this file:
* `Pulse`: bounded right-continuous families, differentiable in the
  parameter with enough control to differentiate a time integral.
* `Echo`: the same with values in BUC of some order (stable under
  spatial differentiation, products, Biot-Savart).
* `Pool.Ledger`: simultaneous base, tangent, and parameter estimates,
  yielding linearized flow equations (`Pool.Ledger.pair`).
* Gauging the tangent impulse.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.RightDerivative
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.NormEstimates OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Filter Set Metric _root_.MeasureTheory
open scoped Topology ContDiff FastVector FastVorticity

namespace VorticityPreparation.LayerGeneration.Phys

section echo
/-! ## Parameter derivatives -/

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {I : Set ℝ} {u : ℝ}

/-- Differentiable with slope bound sufficient to pass under the time integral. -/
structure Pulse (I : Set ℝ) (u : ℝ) (f : ℝ → ℝ → E) (f' : ℝ → E) : Prop where
  base : ∀ᶠ z in 𝓝 u, BRCOn (f z) I
  tangent : BRCOn f' I
  deriv : ∀ t ∈ I, HasDerivAt (f · t) (f' t) u
  lip : ∃ M, ∀ᶠ z in 𝓝 u, ∀ t ∈ I, ‖f z t - f u t‖ ≤ M * |z - u|

namespace Pulse

variable {f : ℝ → ℝ → E} {f' : ℝ → E}

lemma congr (h : Pulse I u f f') {g g'} (e : ∀ᶠ z in 𝓝 u, EqOn (g z) (f z) I)
    (d : EqOn g' f' I) : Pulse I u g g' where
  base := (h.base.and e).mono fun _ p => p.1.congr p.2
  tangent := h.tangent.congr d
  deriv t ht := d ht ▸ (h.deriv t ht).congr_of_eventuallyEq (e.mono fun _ r => r ht)
  lip := h.lip.imp fun _ b => (b.and e).mono fun _ p _ ht => by
    rw [p.2 ht, e.self_of_nhds ht]; exact p.1 _ ht

lemma map (h : Pulse I u f f') (P : E →L[ℝ] F) :
    Pulse I u (fun z t => P (f z t)) (fun t => P (f' t)) where
  base := h.base.mono fun _ b => b.map P
  tangent := h.tangent.map P
  deriv t ht := P.hasFDerivAt.comp_hasDerivAt u (h.deriv t ht)
  lip := by
    obtain ⟨M, b⟩ := h.lip
    refine ⟨‖P‖ * M, b.mono fun z hz t ht => ?_⟩
    rw [← map_sub, mul_assoc]; exact P.le_of_opNorm_le_of_le le_rfl (hz t ht)

lemma add (h : Pulse I u f f') {g g'} (j : Pulse I u g g') :
    Pulse I u (f + g) (f' + g') where
  base := (h.base.and j.base).mono fun _ p => p.1.add p.2
  tangent := h.tangent.add j.tangent
  deriv t ht := (h.deriv t ht).add (j.deriv t ht)
  lip := by
    obtain ⟨M, b⟩ := h.lip
    obtain ⟨N, c⟩ := j.lip
    refine ⟨M + N, (b.and c).mono fun z hz t ht => ?_⟩
    simp only [Pi.add_apply]
    rw [add_sub_add_comm, add_mul]
    exact (norm_add_le ..).trans (add_le_add (hz.1 t ht) (hz.2 t ht))

lemma bounded (h : Pulse I u f f') :
    ∃ P, ∀ᶠ z in 𝓝 u, ∀ t ∈ I, ‖f z t‖ ≤ P := by
  obtain ⟨M, b⟩ := h.lip
  obtain ⟨P, hP⟩ := h.base.self_of_nhds.bdd
  refine ⟨|M| + P, ?_⟩
  filter_upwards [b, closedBall_mem_nhds _ zero_lt_one] with z hz near t ht
  exact norm_link ((hz t ht).trans (by pay [show |z - u| ≤ 1 from near])) (hP t ht)

lemma bil (h : Pulse I u f f') {g g'} (j : Pulse I u g g') (B : E →L[ℝ] F →L[ℝ] G) :
    Pulse I u (fun z t => B (f z t) (g z t))
      (fun t => B (f' t) (g u t) + B (f u t) (g' t)) where
  base := (h.base.and j.base).mono fun _ p => p.1.bilin p.2 B
  tangent := (h.tangent.bilin j.base.self_of_nhds B).add
    (h.base.self_of_nhds.bilin j.tangent B)
  deriv t ht := ((h.map B).deriv t ht).clm_apply (j.deriv t ht)
  lip := by
    obtain ⟨M, b⟩ := (h.map B).lip
    obtain ⟨N, c⟩ := j.lip
    obtain ⟨P, hP⟩ := (h.map B).base.self_of_nhds.bdd
    obtain ⟨Q, hQ⟩ := j.bounded
    refine ⟨M * Q + P * N, ?_⟩
    filter_upwards [b, c, hQ] with z hf hg hz t ht
    rw [add_mul, mul_right_comm M, mul_assoc P]
    apply err_link (y := B (f u t) (g z t))
    · rw [← sub_apply]; exact ContinuousLinearMap.le_of_opNorm_le_of_le _ (hf t ht) (hz t ht)
    · rw [← map_sub]; exact ContinuousLinearMap.le_of_opNorm_le_of_le _ (hP t ht) (hg t ht)

/-- Differentiate a time integral, yielding the variation of a time derivative. -/
lemma dt [CompleteSpace E] {a b : ℝ} (h : Pulse (Icc a b) u f f') {g : ℝ → ℝ → E} {g' : ℝ → E}
    (dg : ∀ t ∈ Icc a b, HasDerivAt (g · t) (g' t) u)
    (de : ∀ᶠ z in 𝓝 u, HasDerivR (g z) (f z) (Icc a b)) :
    HasDerivR g' f' (Icc a b) := by
  rcases le_or_gt a b with hab | he
  swap; · exact .of_empty (Icc_eq_empty_of_lt he)
  have hd := h.tangent.cont.hasDerivR_integral (h.tangent.intervalIntegrable hab)
  refine ((hd.add (.const (g' a) _))).congr ?_ (by simp [EqOn])
  intro t ht
  change _ = (∫ s in a..t, f' s) + _
  rw [← sub_eq_iff_eq_add, intervalIntegral.integral_of_le ht.1]
  apply HasDerivAt.unique ((dg t ht).sub (dg a ⟨le_rfl, hab⟩))
  have si : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have hi := h.base.mono fun z hz => (hz.mono si).intervalIntegrable ht.1
  refine HasDerivAt.congr_of_eventuallyEq (f := fun z => ∫ s in Ioc a t, f z s) ?_ ?_
  · rw [hasDerivAt_iff_tendsto_slope]
    obtain ⟨M, bM⟩ := h.lip
    refine Tendsto.congr' (f₁ := fun z => ∫ s in Ioc a t, (z - u)⁻¹ • (f z s - f u s)) ?_ ?_
    · refine (hi.filter_mono nhdsWithin_le_nhds).mono fun z hz => ?_
      beta_reduce
      rw [integral_smul, integral_sub hz.1 hi.self_of_nhds.1, slope_def_module]
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ (integrable_const M) ?_
    · exact (hi.filter_mono nhdsWithin_le_nhds).mono fun z hz =>
        (((hz.1.sub hi.self_of_nhds.1).smul _)).aestronglyMeasurable
    · filter_upwards [bM.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz ne
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hp := abs_pos.mpr (sub_ne_zero.mpr (show z ≠ u from ne))
      rw [norm_smul, norm_inv, Real.norm_eq_abs, inv_mul_le_iff₀ hp, mul_comm _ M]
      exact hz _ (si (Ioc_subset_Icc_self hs))
    · exact (ae_restrict_mem measurableSet_Ioc).mono fun s hs =>
        hasDerivAt_iff_tendsto_slope.mp (h.deriv _ (si (Ioc_subset_Icc_self hs)))
  · filter_upwards [de, hi] with z hz hi
    rw [← intervalIntegral.integral_of_le ht.1]
    exact ((hz.mono si).integral_eq_sub ht.1 hi).symm

/-- A quadratic remainder estimate suffices: the slope limit is uniform in time. -/
lemma of_rem {M : ℝ}
    (hf : ∀ᶠ z in 𝓝 u, BRCOn (f z) I)
    (bd : ∀ t ∈ I, ‖f' t‖ ≤ M)
    (herr : ∀ᶠ z in 𝓝 u, ∀ t ∈ I, ‖f z t - f u t - (z - u) • f' t‖ ≤ M * (z - u) ^ 2) :
    Pulse I u f f' ∧
      ((∀ᶠ z in 𝓝 u, ContinuousOn (f z) I) → ContinuousOn f' I) := by
  let s z t := (z - u)⁻¹ • (f z t - f u t)
  have lim : TendstoUniformlyOn s f' (𝓝[≠] u) I := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε he
    have nh : ∀ᶠ z in 𝓝 u, M * |z - u| < ε :=
      (show Continuous (fun z => M * |z - u|) by fun_prop).continuousAt.eventually
        (gt_mem_nhds (by simpa))
    filter_upwards [(nh.and herr).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with z hz ne t ht
    have hp := sub_ne_zero.mpr (show z ≠ u from ne)
    rw [dist_comm, dist_eq_norm]
    apply lt_of_le_of_lt _ hz.1
    rw [← mul_le_mul_iff_right₀ (abs_pos.mpr hp), ← Real.norm_eq_abs,
      ← norm_smul, smul_sub, smul_inv_smul₀ hp]
    exact (hz.2 t ht).trans (by rw [Real.norm_eq_abs, mul_left_comm, ← sq, sq_abs])
  have cont (T : Type) [TopologicalSpace T] (a : T → ℝ)
      (hc : ∀ᶠ z in 𝓝 u, ContinuousOn (f z ∘ a) (a ⁻¹' I)) :
      ContinuousOn (f' ∘ a) (a ⁻¹' I) :=
    (lim.comp a).continuousOn ((hc.filter_mono nhdsWithin_le_nhds).frequently.mono fun z hz =>
      continuousOn_const.smul (hz.sub hc.self_of_nhds))
  have ht := TimeR.continuousOn_time_iff.mp (cont _ _ (hf.mono fun _ h => h.cont.comp_time))
  refine ⟨⟨hf, ⟨ht, M, bd⟩, fun t ht => hasDerivAt_iff_tendsto_slope.mpr (lim.tendsto_at ht),
    M + 1, ?_⟩, cont ℝ id⟩
  have ev := Metric.tendstoUniformlyOn_iff.mp lim 1 zero_lt_one
  filter_upwards [eventually_nhdsWithin_iff.mp ev] with z hz t ht
  rcases eq_or_ne z u with rfl | ne
  · simp
  rw [← smul_inv_smul₀ (sub_ne_zero.mpr ne) (f z t - f u t), norm_smul,
    Real.norm_eq_abs, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [add_comm M]
  refine (norm_le_norm_sub_add (s z t) (f' t)).trans (add_le_add ?_ (bd t ht))
  rw [← dist_eq_norm, dist_comm]; exact (hz ne t ht).le

end Pulse

/-- A field lifted to a pulse with values in bounded spatial jets. -/
def Echo (I : Set ℝ) (u : ℝ) (k : ℕ) (f : Fam E) (f' : ℝ → R3 → E) : Prop :=
  ∃ (g : ℝ → ℝ → BUC k R3 E) (g' : ℝ → BUC k R3 E), Pulse I u g g' ∧
    (∀ᶠ z in 𝓝 u, ∀ t ∈ I, ⇑(g z t) = f z t) ∧ (∀ t ∈ I, ⇑(g' t) = f' t)

variable {k j : ℕ} {f : Fam E} {f' : ℝ → R3 → E}

namespace Echo

lemma eval (h : Echo I u k f f') (x : R3) :
    Pulse I u (fun z t => f z t x) (fun t => f' t x) := by
  obtain ⟨_, _, p, e, d⟩ := h
  exact (p.map (BUC.evalCLM ℝ x)).congr (e.mono fun _ r _ ht => congrFun (r _ ht).symm _)
    (fun _ ht => congrFun (d _ ht).symm _)

lemma unique (h : Echo I u k f f') : EqOn (dParam f u) f' I :=
  fun _ ht => funext fun x => ((h.eval x).deriv _ ht).deriv

lemma dt [CompleteSpace E] {g : Fam E} {g' : ℝ → R3 → E} {a b : ℝ}
    (h : Echo (Icc a b) u k f f') (hg : Echo (Icc a b) u j g g')
    (de : ∀ᶠ z in 𝓝 u, HasDtR (g z) (f z) (Icc a b)) :
    HasDtR g' f' (Icc a b) :=
  fun x => (h.eval x).dt (hg.eval x).deriv (de.mono fun _ e => e x)

lemma order (h : Echo I u k f f') (hj : j ≤ k) : Echo I u j f f' := by
  obtain ⟨_, _, p, e, d⟩ := h
  exact ⟨_, _, p.map (BUC.orderCLM ℝ hj), e, d⟩

lemma add (h : Echo I u k f f') {g g'} (hg : Echo I u k g g') : Echo I u k (f + g) (f' + g') := by
  obtain ⟨_, _, p, e, d⟩ := h
  obtain ⟨_, _, q, l, r⟩ := hg
  exact ⟨_, _, p.add q, (e.and l).mono fun _ b _ ht => congrArg₂ (· + ·) (b.1 _ ht) (b.2 _ ht),
    fun _ ht => congrArg₂ (· + ·) (d _ ht) (r _ ht)⟩

lemma neg (h : Echo I u k f f') : Echo I u k (-f) (-f') := by
  obtain ⟨_, _, p, e, d⟩ := h
  exact ⟨_, _, p.map (-ContinuousLinearMap.id ℝ _), e.mono fun _ b _ ht => congrArg (-·) (b _ ht),
    fun _ ht => congrArg (-·) (d _ ht)⟩

lemma sub (h : Echo I u k f f') {g g'} (hg : Echo I u k g g') : Echo I u k (f - g) (f' - g') := by
  simpa only [sub_eq_add_neg] using h.add hg.neg

lemma lin {D : (R3 → E) → R3 → F} {m} (h : Echo I u k f f') (hD : BUCLin ℝ m D) (hj : j + m ≤ k) :
    Echo I u j (fun z t => D (f z t)) (fun t => D (f' t)) := by
  obtain ⟨_, _, p, e, d⟩ := h.order hj
  exact ⟨_, _, p.map (hD.lift j), e.mono fun _ b _ ht => by rw [hD.coe_lift, b _ ht],
    fun _ ht => by rw [hD.coe_lift, d _ ht]⟩

lemma bil {B : (R3 → E) → (R3 → F) → R3 → G} {m n l g g'}
    (h : Echo I u k f f') (hg : Echo I u l g g') (hB : BUCBil ℝ m n B)
    (hl : j + m ≤ k) (hr : j + n ≤ l) :
    Echo I u j (fun z t => B (f z t) (g z t))
      (fun t => B (f' t) (g u t) + B (f u t) (g' t)) := by
  obtain ⟨_, _, p, e, d⟩ := h.order hl
  obtain ⟨_, _, q, a, b⟩ := hg.order hr
  refine ⟨_, _, p.bil q (hB.lift j), (e.and a).mono fun _ r _ ht => ?_, fun _ ht => ?_⟩
  · rw [hB.coe_lift, r.1 _ ht, r.2 _ ht]
  · rw [show ∀ x y : BUC j R3 G, ⇑(x + y) = ⇑x + ⇑y from fun _ _ => rfl,
      hB.coe_lift, hB.coe_lift, d _ ht, b _ ht, e.self_of_nhds _ ht, a.self_of_nhds _ ht]

lemma smul (h : Echo I u k f f') {c : ℝ → ℝ} {c'} (hc : HasDerivAt c c' u) :
    Echo I u k (fun z => c z • f z) (c' • f u + c u • f') := by
  obtain ⟨_, _, p, e, d⟩ := h
  have scalar : Pulse I u (fun z _ => c z) (fun _ => c') := by
    refine ⟨.of_forall fun _ => .const _, .const _, fun _ _ => hc, ?_⟩
    exact hc.differentiableAt.isBigO_sub.bound.imp fun _ b => b.mono fun _ hz _ _ => hz
  refine ⟨_, _, scalar.bil p (ContinuousLinearMap.lsmul ℝ ℝ), e.mono fun z r _ ht =>
    congrArg (c z • ·) (r _ ht), fun _ ht => ?_⟩
  exact congrArg₂ (fun a b => c' • a + c u • b) (e.self_of_nhds _ ht) (d _ ht)

lemma zero : Echo I u k (0 : Fam E) 0 := by
  let g (_ : ℝ) : BUC k R3 E := 0
  exact ⟨fun _ => g, g,
    ⟨.of_forall fun _ => .const _, .const _, fun _ _ => hasDerivAt_const _ _,
      0, .of_forall fun _ _ _ => by simp⟩, .of_forall fun _ _ _ => rfl, fun _ _ => rfl⟩

/-- Differentiate a transport-diffusion equation. -/
lemma response [CompleteSpace E]
    {a b : ℝ}
    {ν : ℝ → ℝ} {v F ν' v' F' f'}
    {B : (R3 → R3) → (R3 → E) → R3 → E} (hb : IsTransport B)
    (hv : Echo (Icc a b) u 2 v v')
    (h : Echo (Icc a b) u 2 f f')
    (hn : HasDerivAt ν ν' u) (hF : Echo (Icc a b) u 0 F F')
    (e : ∀ᶠ z in 𝓝 u, TransportEquation B (fun _ => ν z) (v z) (F z) (f z) (Icc a b)) :
    TransportEquation B (fun _ => ν u) (v u)
      (fun t => ν' • coordLaplacian (f u t) - B (v' t) (f u t) + F' t) f' (Icc a b) := by
  have p := (h.lin (.coordLaplacian ℝ) (j := 0) le_rfl).smul hn
  have rhs := (p.sub (hv.bil h hb.bucBil (by decide) (by decide))).add hF
  refine ((rhs.dt h e).congr (fun _ _ => rfl) fun _ _ => funext fun _ => ?_)
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
  abel

end Echo

end echo

/-!
## Physical ledger along a chord

Once we have real parameter shots of the physical-space fields this
organizes them into base and tangent, differentiating all equations.
On shorter segments we will also adjoin a gauge scalar.
-/

open Chamber

/-- Viscosity and velocity with variation (possibly zero). -/
structure Push where
  ν : ℝ
  ν' : ℝ
  v : VF ℝ
  v' : VF ℝ

/-- Solenoidal with high estimates. -/
structure Push.Reg (r : Push) (L : ℝ) (I : Set ℝ) (n : ℕ) (A : ℝ) : Prop where
  v : Band false L I n r.v A
  v' : Band false L I n r.v' A
  div : ∀ t ∈ I, coordDivergence (r.v t) = 0
  div' : ∀ t ∈ I, coordDivergence (r.v' t) = 0

/-- A passenger with variations of impulse and vorticity. -/
structure Pair extends Cargo ℝ where
  m' : VF ℝ
  w' : VF ℝ

namespace Pair

/-- High estimates control the base and variation. -/
structure High (s : Pair) (L : ℝ) (I : Set ℝ) (n : ℕ) (A : ℝ) : Prop where
  m : Band true L I n s.m A
  m' : Band true L I n s.m' A
  w : Band true L I n s.w A
  w' : Band true L I n s.w' A

/-- Base and variation flow equations, compatibility with curl. -/
structure Lie (s : Pair) (r : Push) (I : Set ℝ) : Prop extends s.toCargo.Lie r.ν r.v I where
  curl : ∀ t ∈ I, curl (s.m t) = s.w t
  curl' : ∀ t ∈ I, Analysis.VectorCalculus.curl (s.m' t) = s.w' t
  m' : Impulses (fun _ => r.ν) r.v
    (fun t => r.ν' • coordLaplacian (s.m t) - lieOne (r.v' t) (s.m t)) s.m' I
  w' : VorticityEquation (fun _ => r.ν) r.v
    (fun t => r.ν' • coordLaplacian (s.w t) - lieTwo (r.v' t) (s.w t)) s.w' I

end Pair

/-- Zero variation. -/
def Push.base (ν : ℝ) (v : VF ℝ) : Push := ⟨ν, 0, v, 0⟩

/-- Zero variation. -/
def Pair.base (c : Cargo ℝ) : Pair := ⟨c, 0, 0⟩

section ledger
variable {L A : ℝ} {I J : Set ℝ} {n j : ℕ} {r : Push} {s : Pair}

lemma Push.Reg.mono (h : r.Reg L I n A) (hs : J ⊆ I) : r.Reg L J n A :=
  ⟨h.v.mono hs, h.v'.mono hs, fun _ ht => h.div _ (hs ht), fun _ ht => h.div' _ (hs ht)⟩

lemma Pair.High.mono (h : s.High L I n A) (hs : J ⊆ I) : s.High L J n A :=
  ⟨h.m.mono hs, h.m'.mono hs, h.w.mono hs, h.w'.mono hs⟩

lemma Pair.Lie.mono (h : s.Lie r I) (hs : J ⊆ I) : s.Lie r J :=
  ⟨⟨h.m.mono hs, h.w.mono hs⟩, fun _ ht => h.curl _ (hs ht), fun _ ht => h.curl' _ (hs ht),
    h.m'.mono hs, h.w'.mono hs⟩

lemma Push.Reg.base {ν v} (h : Band false L I n v A)
    (hd : ∀ t ∈ I, coordDivergence (v t) = 0) (hA : 0 ≤ A) :
    (Push.base ν v).Reg L I n A :=
  ⟨h, (Band.zero h.clip).weaken hA, hd, fun _ _ => coordDivergence_op.zero⟩

lemma Pair.High.base {c : Cargo ℝ} (hm : Band true L I n c.m A)
    (hw : Band true L I n c.w A) (hA : 0 ≤ A) :
    (Pair.base c).High L I n A :=
  ⟨hm, (Band.zero hm.clip).weaken hA, hw, (Band.zero hw.clip).weaken hA⟩

lemma Pair.Lie.base {c : Cargo ℝ} {ν v} (h : c.Lie ν v I)
    (e : ∀ t ∈ I, Analysis.VectorCalculus.curl (c.m t) = c.w t) :
    (Pair.base c).Lie (.base ν v) I := by
  refine ⟨h, e, fun _ _ => curl_op.zero, ?_, ?_⟩
  · refine (TransportEquation.zero .lieOne).congr_F fun t _ => ?_
    simp [Push.base, lieOne_op.zero_left]
  · refine (TransportEquation.zero .lieTwo).congr_F fun t _ => ?_
    simp [Push.base, lieTwo_op.zero_left]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : Fam E} {q c : Course} {a b u : ℝ}

/-! ## The ledger -/

/-- A field along a chord, with high shots and regularity. -/
structure Line (L : ℝ) (c : Course) (I : Set ℝ) (continuous : Bool)
    (f : Fam E) : Prop where
  band (u : ℝ) : c.hits u → Band continuous L I c.k (f u) c.A
  shot : ∀ t ∈ I, Shot c f t univ

/-- Pass to weaker estimates; variation only in a smaller interior. -/
structure Course.Zoom (q c : Course) : Prop where
  vis : q.vis = c.vis
  k : c.k ≤ q.k
  pay : q.A ≤ c.A
  hits : ∀ u, c.hits u → q.hits u
  turns : ∀ u, c.turns u → |u| < q.r

/-- Working tangents in interior. -/
structure Course.bend (q : Course) (u : ℝ) : Prop where
  interior : |u| < q.r
  turns : q.turns u

lemma Course.bend.hits (hu : q.bend u) : q.hits u := hu.turns.1

lemma Course.bend.nh (hu : q.bend u) : ∀ᶠ z in 𝓝 u, q.hits z :=
  continuous_abs.continuousAt.eventually (ge_mem_nhds hu.interior)

lemma Course.Zoom.bend (Z : q.Zoom c) (hu : c.turns u) : q.bend u :=
  ⟨Z.turns _ hu, Z.hits _ hu.1, fun e => hu.2 (Z.vis ▸ e)⟩

lemma Shot.zoom {t S} (h : Shot q f t S) (Z : q.Zoom c) : Shot c f t S where
  base u hu := ((h.base u (Z.hits u hu)).order Z.k).weaken Z.pay
  tan u hu := ((h.tan u (Z.bend hu).turns).order Z.k).weaken Z.pay
  error u z hu hz := ((h.error u z (Z.bend hu).turns (Z.hits z hz)).order Z.k).weaken
    (mul_le_mul_of_nonneg_right Z.pay (sq_nonneg _))
  joint u e hu x hx := ((h.joint u (Z.vis.trans e) (Z.hits u hu) x hx).order Z.k).weaken Z.pay

namespace Line

variable {l : Bool}

/-- Extract a high derivative in the interior (in BUC) without losing any regularity. -/
lemma variation (h : Line L q I l f) (hu : q.bend u) :
    Echo I u q.k f (dParam f u) ∧ Band l L I q.k (dParam f u) q.A := by
  have band := h.band u hu.hits
  have hl := band.pos
  have px t (hi : t ∈ I) : IsPer L (dParam f u t) :=
    fun i x => EventuallyEq.deriv_eq (hu.nh.mono fun z hz => (h.band z hz).reg.per _ hi i x)
  have tan t hi := (h.shot t hi).tan u hu.turns
  have d t (hi : t ∈ I) := SpatiallyPeriodic.coe_toBUC ⟨(tan t hi).contDiff, px t hi⟩ hl
  refine (?_ : _ → _) (Pulse.of_rem (f' := fun t => toBUC q.k (dParam f u t)) (M := q.A)
    (hu.nh.mono fun z hz => (h.band z hz).reg.brcOn_toBUC hl) ?_ ?_)
  · rintro ⟨p, c⟩
    refine ⟨⟨_, _, p, hu.nh.mono (fun z hz => (h.band z hz).reg.coe_toBUC hl), d⟩,
      band.clip, .of_lift px p.tangent d, fun e => ?_, fun ht => tan _ ht⟩
    exact .of_lift px (c (hu.nh.mono fun z hz => ((h.band z hz).cx e).continuousOn_toBUC hl)) d
  · intro t ht
    change bcNorm q.k ⇑(toBUC q.k (dParam f u t)) ≤ _
    rw [d t ht]; exact (tan t ht).sup_le univ_nonempty
  · filter_upwards [hu.nh] with z hz t hi
    change bcNorm q.k (⇑(toBUC q.k (f z t)) - ⇑(toBUC q.k (f u t)) -
      (z - u) • ⇑(toBUC q.k (dParam f u t))) ≤ _
    rw [(h.band z hz).reg.coe_toBUC hl _ hi, band.reg.coe_toBUC hl _ hi, d t hi]
    exact ((h.shot t hi).error _ _ hu.turns hz).sup_le univ_nonempty

lemma echo (h : Line L q I l f) (hu : q.bend u) : Echo I u q.k f (dParam f u) :=
  (h.variation hu).1

lemma tangent (h : Line L q I l f) (hu : q.bend u) :
    Band l L I q.k (dParam f u) q.A :=
  (h.variation hu).2

/-- Differentiate a linear relation valid on the chord. -/
lemma vary {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : Fam F}
    {D : (R3 → E) → R3 → F} {m} (h : Line L q I l f) (hu : q.bend u)
    (hD : BUCLin ℝ m D) (hk : m ≤ q.k)
    (e : ∀ z, q.hits z → ∀ t ∈ I, D (f z t) = g z t) {t} (ht : t ∈ I) :
    D (dParam f u t) = dParam g u t := by
  funext x
  exact ((((h.echo hu).lin hD (j := 0) (by simpa)).eval x).deriv _ ht
    |>.congr_of_eventuallyEq (hu.nh.mono fun z hz => congrFun (e z hz t ht).symm x)).deriv.symm

lemma rounds (h : Line L q I true f) (Z : q.Zoom c) : Rounds c L I f where
  reg _ hu := ((h.band _ (Z.hits _ hu)).down _ Z.k).cont
  tan _ hu := ((h.tangent (Z.bend hu)).down _ Z.k).cont
  shot t ht := (h.shot t ht).zoom Z

end Line

namespace Pool

variable (p : Pool)

/-- Passenger, no variation. -/
def cargo (u : ℝ) : Cargo ℝ := ⟨p.m u, p.w u⟩

/-- Passenger with variation if `tan`, zero variation otherwise. Keeps
the base projections definitional. -/
def pair (u : ℝ) (tan : Bool) : Pair where
  toCargo := p.cargo u
  m' := if tan then dParam p.m u else 0
  w' := if tan then dParam p.w u else 0

/-- Velocity and viscosity, optionally with variation. -/
def push (u : ℝ) (tan : Bool) : Push where
  ν := p.ν u
  ν' := if tan then deriv p.ν u else 0
  v := p.v u
  v' := if tan then dParam p.v u else 0

/-- High regularity and base flow equations along a chord. -/
structure Ledger (L : ℝ) (q : Course) (I : Set ℝ) : Prop where
  order : 2 ≤ q.k
  ν (u : ℝ) : q.bend u → HasDerivAt p.ν (deriv p.ν u) u
  v : Line L q I false p.v
  m : Line L q I true p.m
  w : Line L q I true p.w
  div (u : ℝ) : q.hits u → ∀ t ∈ I, coordDivergence (p.v u t) = 0
  curl (u : ℝ) : q.hits u → ∀ t ∈ I, curl (p.m u t) = p.w u t
  lie (u : ℝ) : q.hits u → (p.cargo u).Lie (p.ν u) (p.v u) I

namespace Ledger

variable {p} (h : p.Ledger L q I)
include h

lemma push (hu : q.bend u) : (p.push u true).Reg L I q.k q.A := by
  refine ⟨h.v.band _ hu.hits, h.v.tangent hu, h.div _ hu.hits, fun t ht => ?_⟩
  exact (h.v.vary (g := 0) hu .coordDivergence (le_trans (by decide) h.order) h.div ht).trans
    (funext fun x => deriv_const _ _)

lemma high (hu : q.bend u) : (p.pair u true).High L I q.k q.A :=
  ⟨h.m.band _ hu.hits, h.m.tangent hu, h.w.band _ hu.hits, h.w.tangent hu⟩

lemma curl' (hu : q.bend u) (t) (ht : t ∈ I) :
    Analysis.VectorCalculus.curl (dParam p.m u t) = dParam p.w u t :=
  h.m.vary hu .curl (le_trans (by decide) h.order) h.curl ht

lemma flows (Z : q.Zoom c) : p.Flows c L I where
  impulse := h.m.rounds Z
  vort := h.w.rounds Z
  drift _ hu := ((h.v.band _ (Z.hits _ hu)).down _ Z.k).reg
  div _ hu := h.div _ (Z.hits _ hu)
  curl_m _ hu := h.curl _ (Z.hits _ hu)
  curl_var _ hu := h.curl' (Z.bend hu)
  eqn_m _ hu := (h.lie _ (Z.hits _ hu)).m
  eqn_w _ hu := (h.lie _ (Z.hits _ hu)).w

omit h in
/-- Linearized equations, for interior points, from equations along the chord. -/
lemma pair (h : p.Ledger L q (Icc a b)) (hu : q.bend u) :
    (p.pair u true).Lie (p.push u true) (Icc a b) := by
  refine ⟨h.lie _ hu.hits, h.curl _ hu.hits, h.curl' hu, ?_, ?_⟩
  · exact (Echo.response .lieOne ((h.v.echo hu).order h.order) ((h.m.echo hu).order h.order)
      (h.ν _ hu) .zero (hu.nh.mono fun _ hz => (h.lie _ hz).m)).congr_F
      (fun _ _ => (add_zero _).symm)
  · exact (Echo.response .lieTwo ((h.v.echo hu).order h.order) ((h.w.echo hu).order h.order)
      (h.ν _ hu) .zero (hu.nh.mono fun _ hz => (h.lie _ hz).w)).congr_F
      (fun _ _ => (add_zero _).symm)

end Ledger
end Pool
end ledger

/-!
## The scalar gauge

The exact tangent impulse is useful on the graph. In physical estimates
it is the gauged field (tangent impulse plus exact gradient) that stays small, since
its forcing contains *no* derivative on velocities or vorticities. Both this
impulse and the scalar gauge will be estimated sharply.
-/

namespace Pair

local notation "SF" => ℝ → R3 → ℝ

variable (s : Pair) (r : Push)

/-- Source for the gauge. -/
def source : SF := fun t x => dot (r.v' t x) (s.m t x)

/-- Passive scalar gauge. -/
def gauge (L a : ℝ) (f : R3 → ℝ) : SF :=
  passive L (fun _ => r.ν) r.v (s.source r) a f

/-- Gauged impulse. -/
def g (B : SF) : VF ℝ := fun t => pot (s.m' t) (B t)

/-- Augmented system. -/
structure Gauged (B : SF) (I : Set ℝ) : Prop extends lie : s.Lie r I where
  scalar : Passive (fun _ => r.ν) r.v (s.source r) B I
  curl_g : ∀ t ∈ I, Analysis.VectorCalculus.curl (s.g B t) = s.w' t
  impulse : Impulses (fun _ => r.ν) r.v
    (fun t x => cross (r.v' t x) (s.w t x) + r.ν' • coordLaplacian (s.m t) x) (s.g B) I

variable {s r} {L a b : ℝ} {I J : Set ℝ} {B : SF}

lemma Gauged.mono (h : s.Gauged r B I) (hs : J ⊆ I) : s.Gauged r B J :=
  ⟨h.lie.mono hs, h.scalar.mono hs, fun _ ht => h.curl_g _ (hs ht), h.impulse.mono hs⟩

lemma gauge_init {f} : s.gauge r L a f a = f := passive_initial

variable {k j : ℕ} {A C : ℝ}

lemma High.source (h : s.High L I k A) (hr : r.Reg L I k A) :
    Band false L I k (s.source r) (A * A) :=
  (hr.v'.dot h.m.rough).down k

lemma High.g (h : s.High L I k A) (hb : Band true L I j B C) (hj : 1 ≤ j := by omega) :
    Band true L I (min k (j - 1)) (s.g B) (A + L ^ 2 * C) :=
  h.m'.add hb.grad

lemma curl_pot {m : R3 → R3} {B : R3 → ℝ} (hm : ContDiff ℝ 1 m) (hb : ContDiff ℝ 2 B) :
    curl (pot m B) = curl m := by
  funext x
  have d : ContDiff ℝ 1 (grad B) := contDiff_grad hb (by decide)
  refine (curl_op.add (hm.differentiable one_ne_zero x)
    (d.differentiable one_ne_zero x)).trans ?_
  rw [curl_grad hb.contDiffAt, add_zero]

/-- The gauge equation automatically gives a better equation for tangential momentum. -/
lemma Lie.gauged (h : s.Lie r (Icc a b)) (hs : s.High L (Icc a b) k A)
    (hr : r.Reg L (Icc a b) k A) (hb : Band true L (Icc a b) j B C)
    (he : Passive (fun _ => r.ν) r.v (s.source r) B (Icc a b))
    (hk : 2 ≤ k := by omega) (hj : 3 ≤ j := by omega) :
    s.Gauged r B (Icc a b) := by
  refine ⟨h, he, ?_, ?_⟩
  · exact fun _ ht => (curl_pot ((hs.m'.down 1).slice ht).smooth
      ((hb.down 2).slice ht).smooth).trans (h.curl' _ ht)
  have dg := he.grad hb.pos (.const _) (hr.v.down 2).reg
    ((hs.source hr).down 1).reg (hb.down 3).cont
  refine (h.m'.add dg .lieOne (fun _ ht => ((hs.m'.down 2).slice ht).smooth)
    (fun _ ht => ((hb.down 3).grad.slice ht).smooth)).congr_F fun t ht => ?_
  funext x
  simp only [Pi.sub_apply, Pi.smul_apply]
  rw [lieOne_eq (((hr.v'.down 1).slice ht).smooth.differentiable one_ne_zero x)
    (((hs.m.down 1).slice ht).smooth.differentiable one_ne_zero x), h.curl _ ht, cross_skew]
  unfold source
  abel

lemma base_scalar (c : Cargo ℝ) (ν : ℝ) (v : VF ℝ) :
    Passive (fun _ => ν) v ((base c).source (.base ν v)) 0 I := by
  exact (TransportEquation.zero .advect).congr_F fun
    t _ => funext fun x => by simp [source, Push.base]

end Pair

/-! ## Closing velocity through Biot-Savart -/

namespace Pool

/-- Echoing through a kernel: in particular for velocity. -/
lemma Ledger.kernel [KernelTheory] {f : Pool} {L q I R} (h : f.Ledger L q I)
    (hR : 0 < R) {u} (hu : q.bend u) (t) (ht : t ∈ I) (x) :
    HasDerivAt (fun z => biotSavart R (f.w z t) x) (biotSavart R (dParam f.w u t) x) u :=
  (((h.w.echo hu).lin (.biotSavart hR) (j := 0) (by simp)).eval x).deriv _ ht

lemma Ledger.current [KernelTheory] {f : Pool} {L q I} (h : f.Ledger L q I)
    {u} (hu : q.bend u) {a : Fam R3} {a' : VF ℝ}
    (v : ∀ z, f.v z = induced L (a z) (f.w z))
    (der : ∀ t ∈ I, ∀ x, HasDerivAt (fun z => a z t x) (a' t x) u) :
    EqOn (dParam f.v u) (induced L a' (dParam f.w u)) I := by
  intro t ht
  funext x
  refine (((h.v.echo hu).eval x).deriv t ht).unique ?_
  simp_rw [v]
  exact (der t ht x).add (h.kernel (h.push hu).v.pos hu t ht x)

end Pool

variable {d : Rigging}
variable {L A : ℝ} {I : Set ℝ} {n : ℕ}

/-- Velocity minus Biot-Savart: close to the moving background. -/
structure Supply (d : Rigging) (r : Push) (p : Pair) (I : Set ℝ) : Prop where
  err : ∀ t ∈ I,
    JetBoundOn 1 1 1 (r.v t - d.H t - biotSavart d.L (p.w t)) univ
      (d.p.tierBudget 171000 * d.plan.incUnit d.p t)
  tangent : ∀ t ∈ I,
    JetBoundOn 1 1 1 (r.v' t - biotSavart d.L (p.w' t)) univ
      (d.p.tierBudget 171000 * d.plan.incUnit d.p t)

lemma Supply.from_incident {r : Push} {p : Pair} {j} {a a'}
    (v : r.v = induced d.L (d.H + a) p.w) (v' : EqOn r.v' (induced d.L a' p.w') I)
    (b : Draft d I n a (d.p.tierBudget 171000)) (b' : Draft d I j a' (d.p.tierBudget 171000)) :
    Supply d r p I where
  err t ht := by
    rw [v]
    change JetBoundOn _ _ _ (d.H t + a t + _ - _ - _) _ _
    rw [sub_right_comm, add_sub_cancel_right, add_sub_cancel_left]
    exact (b.jet t ht).order b.order
  tangent t ht := by
    rw [v' ht]
    change JetBoundOn _ _ _ (a' t + _ - _) _ _
    rw [add_sub_cancel_right]
    exact (b'.jet t ht).order b'.order

lemma Draft.zeroGap {f : VF ℝ} (h : Draft d I n f A) :
    Draft d I n (0 : VF ℝ) (d.p.tierBudget 171000) := by
  simpa using (h.scale 0).weaken (by simp; pay [])

end VorticityPreparation.LayerGeneration.Phys

end

end OAI.MathematicalPhysics.NavierStokes
