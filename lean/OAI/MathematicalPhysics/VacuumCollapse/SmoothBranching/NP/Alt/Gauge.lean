module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.ModelGaugeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix
import Mathlib.Tactic.NoncommRing

/-!
# Exterior Korn estimate and gauge adjustment

Construction of a good gauge near a spatial end from comparison
of curvature. The Korn (potential modulo fast error) step uses
Euler inversion and vanishing of first cohomology, proved first in this file.
Two steps with control of nonlinear errors suffice here.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.Gauge

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions

section
open scoped RealArith

open _root_.Filter _root_.Set Ultra
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

/-! ## The exterior region

We work as germs on a sector about spatial infinity; the opening
and the cutoff radius are free to change.
-/

abbrev X := V 4
abbrev Idx := Fin 4

def equator : Set X := {x | x 0 = 0 ∧ sp x ≠ 0}
abbrev dirs := 𝓝ˢ equator

def big (d : ℝ) (z : X) := d⁻¹ • z

lemma cd_big {d} : ContDiff ℝ ∞ (big d) :=
  (contDiff_const (c := d⁻¹)).smul contDiff_id

abbrev towards (a : X) := 𝓝[>] (0 : ℝ) ×ˢ 𝓝 a

def outer : Filter X :=
  dirs.bind fun a => (towards a).map fun p => big p.1 p.2

structure Probe (a : X) where
  d : Hy ℝ
  z : Hy X
  tends : Near (𝓝[>] 0) d
  near : Near (𝓝 a) z

variable {a : X} {P : X → Prop}

lemma dirs_here (h : ∀ᶠ x in dirs, P x) (ha : a ∈ equator) : P a :=
  mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp h a ha)

lemma dirs_local (h : ∀ᶠ x in dirs, P x) : ∀ᶠ x in dirs, ∀ᶠ y in 𝓝 x, P y :=
  mem_nhdsSet_iff_forall.mpr fun a ha =>
    eventually_eventually_nhds.mpr (mem_nhdsSet_iff_forall.mp h a ha)

namespace Probe

variable (r : Probe a)

lemma both : Near (towards a) (r.d, r.z) :=
  r.tends.prod_filter r.near

lemma pos : Ev (0 < r.d) := r.tends.mem self_mem_nhdsWithin

lemma slow : Near (𝓝 0) r.d := r.tends.mono nhdsWithin_le_nhds

lemma small : r.d ≺ 1 := near_zero_iff.mp r.slow

end Probe

lemma outer_def : (∀ᶠ x in outer, P x) ↔ ∀ᶠ a in dirs, ∀ᶠ p in towards a, P (big p.1 p.2) :=
  Iff.rfl

lemma test : (∀ᶠ x in outer, P x) ↔
    ∀ᶠ a in dirs, ∀ r : Probe a, Ev (P (big r.d r.z)) := by
  rw [outer_def]
  refine ⟨fun h => h.mono fun a h r => r.both.ev h, fun h => h.mono fun a h => ?_⟩
  exact eventually_iff_near.mpr fun p hp => h ⟨p.1, p.2, hp.map tendsto_fst, hp.map tendsto_snd⟩

lemma patch {R : ℝ × X → Prop} (h : ∀ᶠ p in towards a, R p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ z in 𝓝 a, ∀ d ∈ Ioc 0 δ, R (d, z) := by
  obtain ⟨_, hu, _, hv, hr⟩ := mem_prod_iff.mp h
  obtain ⟨δ, hd, ht⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hu
  exact ⟨δ, hd, mem_of_superset hv (fun z hz d h => hr ⟨ht h, hz⟩)⟩

lemma throughout (h : ∀ᶠ x in outer, P x) :
    ∀ᶠ x in outer, ∀ᶠ y in 𝓝 x, P y := by
  rw [outer_def] at *
  filter_upwards [h] with a ha
  obtain ⟨δ, hδ, u⟩ := patch ha
  filter_upwards [tendsto_snd.eventually u.eventually_nhds,
    tendsto_fst.eventually (eventually_mem_set.mpr (Ioc_mem_nhdsGT hδ))] with ⟨d, z⟩ h hd
  have t : Tendsto (fun x => d • x) (𝓝 (big d z)) (𝓝 z) := by
    have e : d • big d z = z := smul_inv_smul₀ hd.1.ne' z
    exact (congrArg 𝓝 e) ▸ tendsto_const_nhds.smul tendsto_id
  filter_upwards [t.eventually h] with x hx
  simpa [big, inv_smul_smul₀ hd.1.ne'] using hx d hd

/-! ## Rates -/

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {p q : ℝ} {f g : X → E}

/-- Smooth decay of order p (physical size like radius to the power `-p`,
gaining one order per derivative). -/
structure Decay (p : ℝ) (f : X → E) : Prop where
  cd : ∀ᶠ x in outer, ContDiffAt ℝ ∞ f x
  jets : ∀ᶠ a in dirs, ∀ r : Probe a, AllJetAt .base (r.d ^ p) (f ∘ big r.d) r.z

lemma Probe.mul_rate (r : Probe a) : r.d ^ p * r.d ^ q ≲[.base] r.d ^ (p+q) :=
  Budget.bound_base.mpr (.of_ev_eq (r.pos.mono fun h => (Real.rpow_add h p q).symm))

namespace Decay

lemma mono (h : Decay p f) (l : q ≤ p) : Decay q f where
  cd := h.cd
  jets := by
    filter_upwards [h.jets] with a ha r
    exact (ha r).mono (Budget.bound_base.mpr
      (.of_le (r.pos.mono fun h => Real.rpow_nonneg h.le _)
        ((r.pos.and (r.slow.mem (ge_mem_nhds zero_lt_one))).mono fun h =>
          Real.rpow_le_rpow_of_exponent_ge h.1 h.2 l)))

lemma congr (h : Decay p f) (e : g =ᶠ[outer] f) : Decay p g where
  cd := by filter_upwards [h.cd, throughout e] with _ h e using h.congr_of_eventuallyEq e
  jets := by
    filter_upwards [h.jets, test.mp (throughout e)] with a ha he r
    exact (ha r).congr ((he r).mono fun h => cd_big.continuous.continuousAt.eventually h)

lemma zero : Decay p (fun _ => (0:E)) :=
  ⟨.of_forall fun _ => contDiffAt_const, .of_forall fun _ _ => .zero⟩

lemma const (b : E) : Decay 0 (fun _ => b) :=
  ⟨.of_forall fun _ => contDiffAt_const,
    .of_forall fun _ _ => by
      simpa [Function.comp_def] using AllJetAt.of_near (contDiffAt_const (c := b)) (Probe.near _)⟩

lemma add (h : Decay p f) (i : Decay p g) : Decay p (fun x => f x + g x) where
  cd := by filter_upwards [h.cd, i.cd] with _ h i using h.add i
  jets := by filter_upwards [h.jets, i.jets] with _ h i r using (h r).add (i r)

lemma neg (h : Decay p f) : Decay p (fun x => -f x) :=
  ⟨h.cd.mono fun _ h => h.neg, h.jets.mono fun _ h r => (h r).neg⟩

lemma sub (h : Decay p f) (i : Decay p g) : Decay p (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using h.add i.neg

lemma smul {m : X → ℝ} (h : Decay p m) (i : Decay q f) :
    Decay (p+q) (fun x => m x • f x) where
  cd := by filter_upwards [h.cd, i.cd] with _ h i using h.smul i
  jets := by filter_upwards [h.jets, i.jets] with _ h i r using ((h r).smul (i r)).mono r.mul_rate

lemma mul {m n : X → ℝ} (h : Decay p m) (i : Decay q n) :
    Decay (p+q) (fun x => m x * n x) := h.smul i

lemma map (h : Decay p f) (L : E →L[ℝ] F) : Decay p (fun x => L (f x)) :=
  ⟨h.cd.mono fun _ h => L.contDiff.comp_contDiffAt _ h,
    h.jets.mono fun _ h r => (h r).map L⟩

lemma sum {ι : Type*} {m : X → ι → E} [Fintype ι]
    (h : ∀ i, Decay p (fun x => m x i)) :
    Decay p (fun x => ∑ i, m x i) := by
  classical
  induction Finset.univ (α := ι) using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using (zero (E := E) (p := p))
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

variable {ι : Type} [Fintype ι] {m : X → ι → E}

lemma pi (h : ∀ i, Decay p (fun x => m x i)) : Decay p m where
  cd := (eventually_all.mpr fun i => (h i).cd).mono fun _ h => contDiffAt_pi.mpr h
  jets := (eventually_all.mpr fun i => (h i).jets).mono fun _ h r => .pi (fun i => h i r)

lemma ap (h : Decay p m) (i) : Decay p (fun x => m x i) :=
  h.map (.proj i)

end Decay

lemma scaleJet (r : Probe a) (q : ℝ) {u : Hy (X → E)}
    (h : AllJetAt .base (r.d ^ p) u r.z) :
    AllJetAt .base (r.d ^ (p+q)) (fun x => r.d ^ q • u x) r.z :=
  (h.const_smul (c := r.d ^ q) (.refl _)).mono (add_comm q p ▸ r.mul_rate)

lemma Decay.grad (h : Decay p f) : Decay (p+1) (fderiv ℝ f) where
  cd := h.cd.mono fun _ h => h.fderiv_right (by simp)
  jets := by
    filter_upwards [h.jets] with a h r
    refine (scaleJet r 1 (h r).fderiv).congr ?_
    filter_upwards [r.pos] with _ h
    refine .of_forall fun x => ?_
    simp only [big, Function.comp_def, Real.rpow_one, fderiv_comp_smul, smul_inv_smul₀ h.ne']

lemma Decay.diff (h : Decay p f) (i) : Decay (p+1) (pd i f) :=
  h.grad.map (.apply ℝ E (Pi.single i 1))

lemma decay_id : Decay (-1) (fun x => x) where
  cd := .of_forall fun _ => contDiffAt_id
  jets := by
    refine .of_forall fun a r => ?_
    have h : AllJetAt .base (r.d ^ (0:ℝ)) (fun x => x) r.z := by
      simpa only [Real.rpow_zero] using! AllJetAt.of_near contDiffAt_id r.near
    simpa [Function.comp_def, big, Real.rpow_neg_one] using scaleJet r (-1) h

/-! ## Standard characterization (for integration along rays) -/

structure Ray (a : X) where
  δ : ℝ
  pos : 0 < δ
  U : Set X
  isOpen : IsOpen U
  mem : a ∈ U

namespace Ray

variable (w : Ray a)

abbrev I : Set ℝ := Ioc 0 w.δ

lemma ev : ∀ᶠ p in towards a, p.1 ∈ w.I ∧ p.2 ∈ w.U :=
  prod_mem_prod (Ioc_mem_nhdsGT w.pos) (w.isOpen.mem_nhds w.mem)

structure Rate (p : ℝ) (f : X → E) : Prop where
  cd : ∀ d ∈ w.I, ∀ z ∈ w.U, ContDiffAt ℝ ∞ f (big d z)
  bound (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ d ∈ w.I, ∀ z ∈ w.U,
    jnorm k (f ∘ big d) z ≤ C * d ^ p

private lemma gap {δ : ℝ} {U : Set X} (compact : IsCompact U)
    (cd : ∀ d ∈ Ioc 0 δ, ∀ z ∈ U, ContDiffAt ℝ ∞ f (big d z))
    (shadow : ∀ a ∈ U, ∀ r : Probe a, AllJetAt .base (r.d ^ p) (f ∘ big r.d) r.z)
    (d : Hy ℝ) (z : Hy X) (hd : Ev (d ∈ Ioc 0 δ)) (hz : Ev (z ∈ U)) :
    AllJetAt .base (d ^ p) (f ∘ big d) z := by
  obtain ⟨a, ha, t⟩ := near_of_isCompact compact hz
  obtain ⟨s, hs, b⟩ := near_of_isCompact (x := d) isCompact_Icc (hd.mono fun h => Ioc_subset_Icc_self h)
  rcases hs.1.eq_or_lt with e | h
  · subst s
    exact shadow a ha ⟨d, z, tendsto_nhdsWithin_iff.mpr ⟨b, hd.mono fun h => h.1⟩, t⟩
  have h1 : AllJetAt .base 1 (fun _ : X => d⁻¹) z :=
    .const (AllJetAt.of_near contDiffAt_id (b.inv h.ne')).val
  have h2 : AllJetAt .base 1 (big d) z := by
    simpa only [one_mul] using! h1.smul (AllJetAt.of_near contDiffAt_id t)
  refine (h2.comp_left (AllJetAt.of_near (cd s ⟨h, hs.2⟩ a ha) ((b.inv h.ne').smul t))).mono ?_
  rw [Budget.bound_base]
  by_contra n
  exact (Real.rpow_pos_of_pos h p).ne (tendsto_nhds_unique (near_zero_iff.mpr (show d ^ p ≺ 1 from n))
    (b.tendsto.rpow_const (.inl h.ne')))

end Ray

lemma Decay.ray (h : Decay p f) : ∀ᶠ a in dirs, ∃ w : Ray a, w.Rate p f := by
  filter_upwards [outer_def.mp h.cd, dirs_local h.jets] with a cd jets
  obtain ⟨δ, pos, b⟩ := patch cd
  obtain ⟨ε, he, c⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (b.and jets)
  refine ⟨⟨δ, pos, _, Metric.isOpen_ball, Metric.mem_ball_self he⟩,
    fun d hd z hz => (c (Metric.ball_subset_closedBall hz)).1 d hd, fun k => ?_⟩
  obtain ⟨C, hC, u⟩ := uniformizeBound
    (fun v : ℝ × X => v.1 ∈ Ioc 0 δ ∧ v.2 ∈ Metric.closedBall a ε)
    (fun v => jnorm k (f ∘ big v.1) v.2) (fun v => v.1 ^ p)
    (fun v hv => Budget.bound_base.mp (Ray.gap (isCompact_closedBall a ε)
      (fun d hd _ hz => (c hz).1 d hd) (fun _ hz => (c hz).2) v.1 v.2 hv.left hv.right k).bound)
  refine ⟨C, hC, fun d hd z hz => ?_⟩
  simpa [abs_of_nonneg (jnorm_nonneg ..), abs_of_pos (Real.rpow_pos_of_pos hd.1 p)] using
    ev_const.mp u (d, z) ⟨hd, Metric.ball_subset_closedBall hz⟩

lemma decay_ray (h : ∀ᶠ a in dirs, ∃ w : Ray a, w.Rate p f) : Decay p f where
  cd := by
    rw [outer_def]
    filter_upwards [h] with a ha
    obtain ⟨w, i⟩ := ha
    exact w.ev.mono fun _ h => i.cd _ h.1 _ h.2
  jets := by
    filter_upwards [h] with a ha r k
    obtain ⟨w, i⟩ := ha
    obtain ⟨C, -, b⟩ := i.bound k
    refine .of_bound (Budget.bound_base.mpr ((Bound.refl _).const_mul C)) ?_
    filter_upwards [r.both.ev w.ev] with _ hv
    exact ⟨((i.cd _ hv.1 _ hv.2).comp _ cd_big.contDiffAt).of_le
      (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤)), b _ hv.1 _ hv.2⟩

/-! ## Integration with a uniform bound

Domination on an open-ended
parameter interval instead of compactness.
-/

open MeasureTheory

namespace Sweep

abbrev span : Set ℝ := Ioc 0 1

structure Major (U : Set X) (g : ℝ → X → E) : Prop where
  joint : ∀ x ∈ U, ∀ t ∈ span, ContDiffAt ℝ ∞ (fun v : X × ℝ => g v.2 v.1) (x, t)
  bound (k : ℕ) : ∃ C : ℝ, ∀ x ∈ U, ∀ t ∈ span, jnorm k (g t) x ≤ C

def mean (g : ℝ → X → E) (x : X) := ∫ t in span, g t x

namespace Major

variable {U : Set X} {m : ℝ → X → E} {x : X}

lemma diff (h : Major U m) : Major U (fun t => fderiv ℝ (m t)) where
  joint x hx t ht :=
    .fderiv (f := fun v : X × ℝ => m v.2)
      ((h.joint x hx t ht).comp ((x, t), x) (contDiffAt_snd.prodMk contDiffAt_fst.snd))
      contDiffAt_fst (by simp)
  bound k := by
    obtain ⟨C, b⟩ := h.bound (k+1)
    exact ⟨C, fun x hx t ht => jnorm_fderiv_le.trans (b x hx t ht)⟩

lemma bounded (h : Major U m) : ∃ C : ℝ, ∀ x ∈ U, ∀ t ∈ span, ‖m t x‖ ≤ C := by
  simpa [jnorm_zero] using h.bound 0

lemma int (h : Major U m) (hx : x ∈ U) : IntegrableOn (fun t => m t x) span := by
  have hc : ContinuousOn (fun t => m t x) span := fun _ ht =>
    ((h.joint x hx _ ht).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  obtain ⟨C, b⟩ := h.bounded
  exact (integrable_const C).mono' (hc.aestronglyMeasurable measurableSet_Ioc)
    ((ae_restrict_mem measurableSet_Ioc).mono (b x hx))

lemma has (h : Major U m) (u : IsOpen U) (hx : x ∈ U) :
    HasFDerivAt (mean m) (mean (fun t => fderiv ℝ (m t)) x) x := by
  obtain ⟨C, b⟩ := h.diff.bounded
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun y t => fderiv ℝ (m t) y) (u.mem_nhds hx)
    (eventually_mem_set.mpr (u.mem_nhds hx) |>.mono fun _ hy => (h.int hy).aestronglyMeasurable)
    (h.int hx) (h.diff.int hx).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht y hy => b y hy t ht)
    (integrable_const C)
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht y hy => ?_)
  exact ((h.joint y hy t ht).comp y (contDiffAt_id.prodMk contDiffAt_const)
    |>.differentiableAt (by simp)).hasFDerivAt

lemma cd (h : Major U m) (u : IsOpen U) (hx : x ∈ U) : ContDiffAt ℝ ∞ (mean m) x := by
  refine contDiffAt_infty.mpr fun k => ?_
  induction k generalizing E with
  | zero =>
    rw [Nat.cast_zero]
    exact contDiffAt_zero.mpr ⟨U, u.mem_nhds hx,
      fun _ hy => (h.has u hy).continuousAt.continuousWithinAt⟩
  | succ k ih =>
    rw [Nat.cast_succ]
    exact contDiffAt_succ_iff_hasFDerivAt.mpr
      ⟨_, ⟨U, u.mem_nhds hx, fun _ hy => h.has u hy⟩, ih h.diff⟩

lemma le (h : Major U m) (u : IsOpen U) (hx : x ∈ U) {k : ℕ} {C : ℝ}
    (b : ∀ t ∈ span, jnorm k (m t) x ≤ C) : jnorm k (mean m) x ≤ C := by
  induction k generalizing E
  all_goals
    have v : ‖mean m x‖ ≤ C := by
      simpa [mean, span] using norm_integral_le_of_norm_le_const
        (μ := volume.restrict span) (f := (m · x))
        ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => (norm_le_jnorm ..).trans (b t ht))
  case zero => simpa only [jnorm_zero] using v
  case succ k ih _ _ =>
    rw [jnorm_succ', jnorm_congr ((eventually_mem_set.mpr (u.mem_nhds hx)).mono
      fun _ hy => (h.has u hy).fderiv)]
    exact max_le v (ih h.diff fun _ ht => jnorm_fderiv_le.trans (b _ ht))

end Major
end Sweep

/-! ## Inverting shifted Euler differentiation

If f decays at rate p, p ≥ α + .1, the integral

  ∫ −10 t^(−1−10α) f(t^(−10)x) dt

from 0 to 1 has the same decay, and inverts x·∂ + α.
The power substitution ensures a bounded integrand.
Here we work on scalar fields.
-/

namespace Euler

open Sweep

def op (α : ℝ) (f : X → ℝ) (x : X) := fderiv ℝ f x x + α * f x

def s (t : ℝ) : ℝ := t ^ (10 : ℝ)

def wt (α t : ℝ) := -10 * t ^ (-1 - 10*α)

def kernel (α : ℝ) (f : X → ℝ) (t : ℝ) (x : X) :=
  wt α t • f (big (s t) x)

def inverse (α : ℝ) (f : X → ℝ) := mean (kernel α f)

variable {α d t : ℝ} {w : Ray a} {f : X → ℝ}

lemma big_mul (c d : ℝ) (x) : big c (big d x) = big (c*d) x := by
  simp only [big, mul_inv, mul_smul]
lemma s_pos (ht : 0 < t) : 0 < s t := Real.rpow_pos_of_pos ht _

lemma scale_mem (hd : d ∈ w.I) (ht : t ∈ span) : s t * d ∈ w.I :=
  ⟨mul_pos (s_pos ht.1) hd.1, le_trans
    (mul_le_of_le_one_left hd.1.le (Real.rpow_le_one ht.1.le ht.2 (by norm_num))) hd.2⟩

lemma weight (hp : α + 0.1 ≤ p) (ht : t ∈ span) :
    t ^ (-1 - 10*α) * (s t)^p ≤ 1 := by
  rw [s, ← Real.rpow_mul ht.1.le, ← Real.rpow_add ht.1]
  exact Real.rpow_le_one ht.1.le ht.2 (by linarith only [hp])

lemma wt_abs (ht : 0 < t) : |wt α t| = 10 * t ^ (-1 - 10*α) := by
  simp [wt, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht _)]

def zoom (α : ℝ) (f : X → ℝ) (d t : ℝ) := kernel α f t ∘ big d

lemma norm_bound (hp : α + 0.1 ≤ p) (h : w.Rate p f) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ d ∈ w.I, ∀ z ∈ w.U, ∀ t ∈ span,
      jnorm k (zoom α f d t) z ≤ C * d ^ p := by
  obtain ⟨C, hC, b⟩ := h.bound k
  refine ⟨10*C, by positivity, fun d hd z hz t ht => ?_⟩
  have scale := scale_mem hd ht
  have sm := contDiffAt_infty.mp ((h.cd _ scale _ hz).comp z cd_big.contDiffAt) k
  rw [show zoom α f d t = wt α t • (f ∘ big (s t * d)) from funext fun z => by
    simp [zoom, kernel, big_mul], jnorm_const_smul _ sm]
  refine (mul_le_mul_of_nonneg_left (b _ scale _ hz) (norm_nonneg _)).trans ?_
  rw [Real.norm_eq_abs, wt_abs ht.1, Real.mul_rpow (s_pos ht.1).le hd.1.le]
  rarith [weight hp ht * (show 0 ≤ C*d^p from
    mul_nonneg hC.le (Real.rpow_nonneg hd.1.le p))]

lemma major (hp : α + 0.1 ≤ p) (h : w.Rate p f) (hd : d ∈ w.I) :
    Major w.U (zoom α f d) where
  bound k := by obtain ⟨_, -, b⟩ := norm_bound hp h k; exact ⟨_, b d hd⟩
  joint z hz t ht := by
    have hcc := h.cd _ (scale_mem hd ht) _ hz
    rw [← big_mul] at hcc
    have pwr (r : ℝ) : ContDiffAt ℝ ∞ (fun v : X × ℝ => v.2 ^ r) (z, t) :=
      contDiffAt_snd.rpow contDiffAt_const ht.1.ne'
    have left : ContDiffAt ℝ ∞ (fun v : X × ℝ => wt α v.2) (z, t) :=
      (contDiffAt_const (c := (-10:ℝ))).mul (pwr _)
    have right : ContDiffAt ℝ ∞ (fun v : X × ℝ => big (s v.2) (big d v.1)) (z, t) :=
      ((pwr 10).inv (s_pos ht.1).ne').smul (cd_big.contDiffAt.comp (z, t) contDiffAt_fst)
    exact left.smul (hcc.comp (z, t) right)

lemma cd_unzoom {f : X → E} {z} (hd : d ≠ 0)
    (h : ContDiffAt ℝ ∞ (f ∘ big d) z) : ContDiffAt ℝ ∞ f (big d z) := by
  rw [← smul_inv_smul₀ hd z] at h
  simpa [Function.comp_def, big, inv_smul_smul₀ hd] using
    h.comp (big d z) ((contDiffAt_const (c := d)).smul contDiffAt_id)

lemma decay (h : Decay p f) (hp : α + 0.1 ≤ p) : Decay p (inverse α f) := by
  apply decay_ray
  filter_upwards [h.ray] with a h
  obtain ⟨w, h⟩ := h
  refine ⟨w, fun d hd z hz => cd_unzoom hd.1.ne' ((major hp h hd).cd w.isOpen hz), fun k => ?_⟩
  obtain ⟨C, pos, b⟩ := norm_bound hp h k
  exact ⟨C, pos, fun d hd z hz => (major hp h hd).le w.isOpen hz (b d hd z hz)⟩

lemma op_big (f : X → ℝ) (α d : ℝ) (z) :
    op α (f ∘ big d) z = op α f (big d z) := by
  simp only [op, big, Function.comp_def, fderiv_comp_smul,
    smul_apply, map_smul]

lemma op_smul (α b : ℝ) (f : X → ℝ) (z) : op α (b • f) z = b • op α f z := by
  simp only [op, fderiv_const_smul_field, smul_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

lemma op_zoom (f : X → ℝ) (α d t : ℝ) (z) :
    op α (zoom α f d t) z = zoom α (op α f) d t z := by
  rw [zoom, op_big, show kernel α f t = wt α t • (f ∘ big (s t)) from rfl, op_smul, op_big]
  rfl

lemma op_mean {U : Set X} {m : ℝ → X → ℝ} {x : X}
    (h : Major U m) (u : IsOpen U) (hx : x ∈ U) (α : ℝ) :
    IntegrableOn (fun t => op α (m t) x) span ∧
    op α (mean m) x = ∫ t in span, op α (m t) x := by
  have i1 : Integrable (fun t => fderiv ℝ (m t) x x) (volume.restrict span) :=
    (ContinuousLinearMap.apply ℝ ℝ x).integrable_comp (h.diff.int hx)
  have i2 := Integrable.const_mul (h.int hx) α
  refine ⟨i1.add i2, ?_⟩
  unfold op
  rw [(h.has u hx).fderiv, mean, ContinuousLinearMap.integral_apply (h.diff.int hx),
    integral_add i1 i2, integral_const_mul]
  rfl

variable {z : X}

lemma through (hp : α + 0.1 ≤ p) (h : w.Rate p f) (hd : d ∈ w.I) (hz : z ∈ w.U) :
    IntegrableOn (fun t => kernel α (op α f) t (big d z)) span ∧
    op α (inverse α f) (big d z) = inverse α (op α f) (big d z) := by
  rw [← op_big]
  simpa only [op_zoom] using! (op_mean (major hp h hd) w.isOpen hz α)

def tip (α : ℝ) (f : X → ℝ) (x : X) (t : ℝ) := t ^ (-10*α) * f (big (s t) x)

lemma tip_end (hp : α + 0.1 ≤ p) (h : w.Rate p f) (hd : d ∈ w.I) (hz : z ∈ w.U) :
    Tendsto (tip α f (big d z)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, b⟩ := (major hp h hd).bounded
  refine squeeze_zero_norm' (a := fun t => (t/10)*C) ?_ ?_
  · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
    have e : tip α f (big d z) t = -(t/10) * zoom α f d t z := by
      simp only [zoom, Function.comp_apply, kernel, tip, wt, smul_eq_mul]
      have m : t ^ (-10*α) = t * t ^ (-1 - 10*α) := by
        rw [show -10*α = 1 + (-1 - 10*α) by ring, Real.rpow_add ht.1, Real.rpow_one]
      rw [m]
      ring
    have non := div_nonneg ht.1.le (by norm_num : (0:ℝ) ≤ 10)
    rw [e, norm_mul, norm_neg, Real.norm_eq_abs, abs_of_nonneg non]
    exact mul_le_mul_of_nonneg_left (b _ hz _ ht) non
  · simpa using ((show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from
      tendsto_id.mono_left nhdsWithin_le_nhds).div_const 10).mul_const C

lemma tip_deriv {x : X} (ht : 0 < t) (sm : DifferentiableAt ℝ f (big (s t) x)) (α : ℝ) :
    HasDerivAt (tip α f x) (kernel α (op α f) t x) t := by
  have ds : HasDerivAt s ((10/t)*s t) t := by
    unfold s
    convert! Real.hasDerivAt_rpow_const (.inl ht.ne') using 1
    rw [Real.rpow_sub ht, Real.rpow_one]
    ring
  have ds' : HasDerivAt (fun t => big (s t) x) ((-10/t) • big (s t) x) t := by
    have sn := (s_pos ht).ne'
    rw [big, smul_smul]
    convert! (ds.inv sn).smul_const x using 2
    field_simp
  have b := sm.hasFDerivAt.comp_hasDerivAt t ds'
  convert! (Real.hasDerivAt_rpow_const (p := -10*α) (.inl ht.ne')).mul b using 1
  simp only [kernel, op, wt, Function.comp_apply, map_smul, smul_eq_mul]
  rw [show -1 - 10*α = -10*α - 1 by ring, Real.rpow_sub ht, Real.rpow_one]
  ring

lemma identities (h : Decay p f) (hp : α + 0.1 ≤ p) :
    inverse α (op α f) =ᶠ[outer] f ∧ op α (inverse α f) =ᶠ[outer] f := by
  apply eventually_and.mp
  rw [outer_def]
  filter_upwards [h.ray] with a ha
  obtain ⟨w, h⟩ := ha
  filter_upwards [w.ev] with ⟨d, z⟩ ⟨hd, hz⟩
  obtain ⟨i, e⟩ := through hp h hd hz
  suffices inv : inverse α (op α f) (big d z) = f (big d z) from ⟨inv, e.trans inv⟩
  have der (t) (ht : t ∈ span) := tip_deriv (f := f) (x := big d z) ht.1 (by
    rw [big_mul]
    exact (h.cd _ (scale_mem hd ht) _ hz).differentiableAt (by simp)) α
  have reach := (der 1 ⟨zero_lt_one, le_rfl⟩).continuousAt.tendsto
  have m := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    zero_lt_one (fun t ht => der t (Ioo_subset_Ioc_self ht))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr i)
    (tip_end hp h hd hz) (reach.mono_left nhdsWithin_le_nhds)
  rw [intervalIntegral.integral_of_le zero_le_one] at m
  simpa [tip, s, big] using! m

lemma unique (h : Decay p f) (hp : α + 0.1 ≤ p)
    (e : op α f =ᶠ[outer] 0) : f =ᶠ[outer] 0 := by
  apply (identities h hp).1.symm.trans
  apply outer_def.mpr
  filter_upwards [outer_def.mp e] with a he
  obtain ⟨δ, pos, b⟩ := patch he
  let w : Ray a := ⟨δ, pos, univ, isOpen_univ, trivial⟩
  filter_upwards [w.ev, tendsto_snd.eventually b] with ⟨d, z⟩ ⟨hd, _⟩ hz
  change (∫ t in span, kernel α (op α f) t (big d z)) = 0
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [kernel, big_mul, show op α f _ = 0 from hz _ (scale_mem hd ht), smul_zero]
  rfl

lemma improve (h : Decay p f) (hp : α + 0.1 ≤ p) (b : Decay q (op α f))
    (hq : α + 0.1 ≤ q) : Decay q f :=
  (decay b hq).congr (identities h hp).1.symm

end Euler

/-! ## Estimating potentials -/

private lemma growth_ray {D d C : ℝ} {z : X}
    (sm : ∀ c ∈ Ioc 0 D, DifferentiableAt ℝ f (big c z))
    (grad : ∀ c ∈ Ioc 0 D, ‖fderiv ℝ f (big c z) z‖ ≤ C * (-p) * c ^ (p+1))
    (seed : ‖f (big D z)‖ ≤ C * D^p)
    (hd : d ∈ Ioc 0 D) : ‖f (big d z)‖ ≤ C * d^p := by
  have hD := hd.1.trans_le hd.2
  have range {t} (ht : D⁻¹ ≤ t) : t⁻¹ ∈ Ioc 0 D :=
    ⟨inv_pos.mpr ((inv_pos.mpr hD).trans_le ht), by
      simpa using one_div_le_one_div_of_le (inv_pos.mpr hD) ht⟩
  have der (t) (ht : D⁻¹ ≤ t) :
      HasDerivAt (fun t => f (t • z)) (fderiv ℝ f (t • z) z) t := by
    have h := sm _ (range ht)
    rw [big, inv_inv] at h
    exact h.hasFDerivAt.comp_hasDerivAt t (by simpa using (hasDerivAt_id' t).smul_const z)
  have power {t q : ℝ} (ht : 0 < t) : t⁻¹ ^ (-q) = t ^ q := by
    rw [Real.inv_rpow ht.le, Real.rpow_neg ht.le, inv_inv]
  have fence (t) (ht : D⁻¹ ≤ t) :=
    (Real.hasDerivAt_rpow_const (p := -p) (.inl ((inv_pos.mpr hD).trans_le ht).ne')).const_mul C
  rw [← power hd.1, big]
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (f := fun t => f (t • z)) (B := fun t => C * t ^ (-p))
    (fun t ht => (der t ht.1).continuousAt.continuousWithinAt)
    (fun t ht => (der t ht.1).hasDerivWithinAt)
    (by rwa [power hD])
    (fun t ht => (fence t ht.1).continuousAt.continuousWithinAt)
    (fun t ht => (fence t ht.1).hasDerivWithinAt)
    (fun t ht => ?_) (right_mem_Icc.mpr (by simpa using one_div_le_one_div_of_le hd.1 hd.2))
  have pt := (inv_pos.mpr hD).trans_le ht.1
  have h := grad _ (range ht.1)
  rw [big, inv_inv, Real.inv_rpow pt.le] at h
  rwa [show -p - 1 = -(p+1) by ring, Real.rpow_neg pt.le, ← mul_assoc]

private lemma growth (hp : p < 0) (cd : ∀ᶠ x in outer, ContDiffAt ℝ ∞ f x)
    (grad : Decay (p+1) (fderiv ℝ f)) :
    ∀ᶠ a in dirs, ∀ r : Probe a, ‖f (big r.d r.z)‖ ≲ r.d^p := by
  filter_upwards [outer_def.mp cd, grad.ray] with a hc ha r
  obtain ⟨w, h⟩ := ha
  obtain ⟨B, hB, b⟩ := h.bound 0
  obtain ⟨D, hD, s⟩ := patch (hc.and w.ev)
  have mem : D ∈ Ioc 0 D := ⟨hD, le_rfl⟩
  have u := ((s.self_of_nhds D mem).1.comp a cd_big.contDiffAt).continuousAt.norm
  let C := max ((‖f (big D a)‖ + 1)/D^p) ((B*(‖a‖+1))/(-p))
  apply Bound.of_at C
  filter_upwards [r.tends.mem (Ioc_mem_nhdsGT hD), r.near.ev s,
    r.near.norm.mem (ge_mem_nhds (lt_add_one _)),
    r.near.mem (u (ge_mem_nhds (lt_add_one _)))] with _ hd m val seed
  rw [abs_of_pos (Real.rpow_pos_of_pos hd.1 p), abs_norm]
  refine growth_ray (fun t ht => (m t ht).1.differentiableAt (by simp))
    (fun t ht => ?_) ((show ‖f (big D r.z)‖ ≤ _ from seed).trans
      ((div_le_iff₀ (by positivity)).mp (le_max_left ..))) hd
  have j := b _ (m t ht).2.1 _ (m t ht).2.2
  rw [jnorm_zero, Function.comp_apply] at j
  refine (ContinuousLinearMap.le_of_opNorm_le _ j _).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left val hB.le).trans
    ((div_le_iff₀ (by simpa)).mp (le_max_right ..))) (Real.rpow_nonneg ht.1.le _)

lemma potential (hp : p < 0) (cd : ∀ᶠ x in outer, ContDiffAt ℝ ∞ f x)
    (grad : Decay (p+1) (fderiv ℝ f)) : Decay p f := by
  refine ⟨cd, ?_⟩
  filter_upwards [test.mp (throughout cd), grad.jets, growth hp cd grad] with a s h b r k
  have m := scaleJet r (-1) (h r)
  rw [show p + 1 + -1 = p by ring] at m
  apply JetAt.of_le _ (show Ev (k ≤ k+1) from .of_forall (Nat.le_succ k))
  refine (m k).of_hasFDerivAt (Budget.bound_base.mpr (b r)) ?_
  filter_upwards [s r] with _ sm
  filter_upwards [cd_big.continuous.continuousAt.eventually sm] with x hx
  have t := ((hx.comp _ cd_big.contDiffAt).differentiableAt (by simp)).hasFDerivAt
  simpa only [Function.comp_def, big, fderiv_comp_smul, Real.rpow_neg_one] using t

/-! ## Topology of the spatial end: patching potentials -/

namespace Tetra

def height (i : Idx) : X →L[ℝ] ℝ :=
  (∑ j : Idx, ContinuousLinearMap.proj j) - (4:ℝ) • ContinuousLinearMap.proj i

lemma height_apply (i) (x : X) : height i x = ∑ j, x j - 4 * x i := by
  simp [height]

variable {x : X} {e : ℝ} {i j : Idx}

lemma high (hx : x ∈ equator) : ∃ i, 0 < height i x := by
  by_contra! h
  have s : ∑ i, height i x = 0 := by
    simp [height_apply, Idx, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have v (i) := (Finset.sum_eq_zero_iff_of_nonpos (fun i _ => h i)).mp s i (Finset.mem_univ _)
  apply hx.2
  have z : x = 0 := by
    funext i
    have h1 := v 0
    have h2 := v i
    rw [height_apply] at h1 h2
    simp only [Pi.zero_apply]
    rarith [h1, h2, hx.1]
  rw [z]
  rfl

def cap (e : ℝ) (i : Idx) := {x | 1 + |x 0| < e * height i x}

lemma isOpen : IsOpen (cap e i) :=
  isOpen_lt (continuous_const.add (continuous_apply 0).abs)
    (continuous_const.mul (height i).continuous)

lemma convex : Convex ℝ (cap e i) := by
  let A := e • height i
  let B : X →L[ℝ] ℝ := .proj 0
  have h : cap e i = {x | 1 < (A-B) x} ∩ {x | 1 < (A+B) x} := by
    ext x
    change 1 + |x 0| < e * height i x ↔
      1 < e * height i x - x 0 ∧ 1 < e * height i x + x 0
    rw [lt_sub_iff_add_lt, ← sub_neg_eq_add (e * height i x), lt_sub_iff_add_lt,
      abs_eq_max_neg, add_max, max_lt_iff]
  rw [h]
  exact (convex_halfSpace_gt (A-B).isLinear _).inter (convex_halfSpace_gt (A+B).isLinear _)

lemma triple (he : 0 < e) (i j : Idx) :
    ∃ x ∈ cap e 0, x ∈ cap e i ∧ x ∈ cap e j := by
  have : ∀ i j : Idx, ∃ k : Idx, k ≠ 0 ∧ k ≠ i ∧ k ≠ j := by decide
  obtain ⟨k, hk⟩ := this i j
  let x : X := Pi.single k (2/e)
  have m (a) (ha : k ≠ a) : x ∈ cap e a := by
    change 1 + |x 0| < _
    rw [height_apply]
    simp [x, Pi.single_apply, hk.1.symm, ha.symm, mul_div_cancel₀ _ he.ne']
  exact ⟨x, m _ hk.1, m _ hk.2.1, m _ hk.2.2⟩

lemma cap_big {d : ℝ} (hd : 0 < d) :
    big d x ∈ cap e i ↔ d + |x 0| < e * height i x := by
  simp only [cap, big, mem_ofPred_eq, Pi.smul_apply, map_smul,
    smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hd)]
  rw [← mul_lt_mul_iff_right₀ hd]
  field_simp

lemma cover (he : 0 < e) : ∀ᶠ x in outer, ∃ i, x ∈ cap e i := by
  have h : ∀ᶠ x in dirs, ∃ i, 0 + |x 0| < e * height i x := by
    refine mem_nhdsSet_iff_forall.mpr fun a ha => ?_
    obtain ⟨i, hi⟩ := high ha
    have ha : 0 + |a 0| < e * height i a := by rw [ha.1]; simpa using mul_pos he hi
    exact mem_of_superset ((isOpen_lt (continuous_const.add (continuous_apply 0).abs)
      (continuous_const.mul (height i).continuous)).mem_nhds ha) (fun x hx => ⟨i, hx⟩)
  rw [test]
  filter_upwards [h] with a ha r
  obtain ⟨i, hi⟩ := ha
  have ev := (r.slow.tendsto.add ((r.near.map (continuous_apply 0).continuousAt).tendsto.abs))
    |>.eventually_lt (tendsto_const_nhds.mul
      (r.near.map (height i).continuous.continuousAt).tendsto) hi
  filter_upwards [ev, r.pos] with _ h p
  exact ⟨i, (cap_big p).mpr h⟩

lemma caps (h : ∀ᶠ x in outer, P x) :
    ∃ e : ℝ, 0 < e ∧ ∀ i x, x ∈ cap e i → P x := by
  suffices e : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ i x, x ∈ cap e i → P x from
    ((eventually_mem_set.mpr self_mem_nhdsWithin).and e).exists
  refine eventually_all.mpr fun i => eventually_iff_near.mpr fun e he =>
    ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  let d : Hy ℝ := (1 + ‖x‖)⁻¹
  let z : Hy X := d • x
  have pos : Ev (0 < d) := .of_forall (by intro; unfold d; positivity)
  have rep : Ev (big d z = x) := pos.mono fun h => inv_smul_smul₀ h.ne' x
  have sum : Ev (d + ‖z‖ = 1) := by
    filter_upwards [pos] with _ hd
    rw [show z = d • x from rfl, norm_smul, Real.norm_of_nonneg hd.le, ← mul_one_add]
    exact inv_mul_cancel₀ (by positivity)
  obtain ⟨a, -, ha⟩ := near_of_isCompact (x := z) (isCompact_closedBall (0:X) 1) (by
    filter_upwards [sum, pos] with _ s p
    rw [Metric.mem_closedBall, dist_zero_right, ← s]
    exact le_add_of_nonneg_left p.le)
  have h1 : Near (𝓝 (1:ℝ)) 1 := tendsto_const_nhds
  have hd : Near (𝓝 (1 - ‖a‖)) d :=
    (h1.sub ha.norm).congr (sum.mono fun h => sub_eq_iff_eq_add.mpr h.symm)
  have ha0 : Near (𝓝 |a 0|) |z 0| :=
    (ha.map (continuous_apply 0).continuousAt).tendsto.abs
  have non : 0 ≤ 1 - ‖a‖ := ge_of_tendsto hd.tendsto (pos.mono fun p => p.le)
  have c := (hd.add ha0).le ((he.mono nhdsWithin_le_nhds).mul
    (ha.map (height i).continuous.continuousAt)) (by
      filter_upwards [hx, pos, rep] with _ hx p r
      exact ((cap_big p).mp (r.symm ▸ hx)).le)
  rw [zero_mul] at c
  obtain ⟨s, t⟩ := (add_eq_zero_iff_of_nonneg non (abs_nonneg _)).mp
    (c.antisymm (add_nonneg non (abs_nonneg _)))
  rw [s] at hd
  have eq : a ∈ equator := by
    refine ⟨abs_eq_zero.mp t, fun n => ?_⟩
    rw [← tx_sp a, n, abs_eq_zero.mp t] at s
    simp at s
  have probe : Ev (P (big d z)) :=
    dirs_here (test.mp h) eq ⟨d, z, tendsto_nhdsWithin_iff.mpr ⟨hd, pos⟩, ha⟩
  filter_upwards [rep, probe] with _ eq p
  rwa [← eq]

lemma primitive [CompleteSpace E] {w : X → X →L[ℝ] E}
    (h : ∀ᶠ x in outer, DifferentiableAt ℝ w x ∧
      ∀ y z, fderiv ℝ w x y z = fderiv ℝ w x z y) :
    ∃ u, ∀ᶠ x in outer, HasFDerivAt u (w x) x := by
  classical
  obtain ⟨e, he, h⟩ := caps h
  have k (i) : ∃ f, ∀ x ∈ cap e i, HasFDerivAt f (w x) x :=
    convex.exists_forall_hasFDerivAt_of_fderiv_symmetric isOpen
      (fun x hx => (h i x hx).1.differentiableWithinAt)
      (fun x hx => (h i x hx).2)
  choose f df using k
  have pair (i j) : ∃ c, EqOn (f i) (fun x => f j x + c) (cap e i ∩ cap e j) :=
    (isOpen.inter isOpen).exists_eq_add_of_fderiv_eq
      (convex.inter convex).isPreconnected
      (fun x hx => (df i x hx.1).differentiableAt.differentiableWithinAt)
      (fun x hx => (df j x hx.2).differentiableAt.differentiableWithinAt)
      (fun x hx => (df i x hx.1).fderiv.trans (df j x hx.2).fderiv.symm)
  choose c p using pair
  let g i x := f i x + c 0 i
  have overlap (i j) : EqOn (g i) (g j) (cap e i ∩ cap e j) := by
    obtain ⟨z, m, a, b⟩ := triple he i j
    intro x hx
    have t := (p 0 i ⟨m, a⟩).symm.trans (p 0 j ⟨m, b⟩)
    change f i z + c 0 i = f j z + c 0 j at t
    rw [p i j ⟨a, b⟩, add_assoc] at t
    unfold g
    rw [p i j hx, add_assoc, add_left_cancel t]
  have lift (x) : ∃ u, ∀ i, x ∈ cap e i → u = g i x := by
    by_cases h : ∃ i, x ∈ cap e i
    · obtain ⟨i, h⟩ := h
      exact ⟨g i x, fun j hj => overlap i j ⟨h, hj⟩⟩
    · exact ⟨0, fun i hx => False.elim <| h ⟨i, hx⟩⟩
  choose u p using lift
  refine ⟨u, ?_⟩
  filter_upwards [cover he] with x ⟨i, h⟩
  exact ((df i x h).add_const (c 0 i)).congr_of_eventuallyEq
    ((eventually_mem_set.mpr (isOpen.mem_nhds h)).mono fun y hy => p y i hy)

end Tetra

/-- In the exterior germ, first cohomology vanishes.
A coordinate version, with estimates. -/
lemma integrate {f : X → X} (hp : p < 0) (h : Decay (p+1) f)
    (closed : ∀ᶠ x in outer, ∀ i j,
      pd i (fun y => f y j) x = pd j (fun y => f y i) x) :
    ∃ u : X → ℝ, Decay p u ∧ ∀ᶠ x in outer, ∀ i, pd i u x = f x i := by
  let L : X →L[ℝ] X →L[ℝ] ℝ :=
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (dotProductBilin ℝ ℝ)).toContinuousLinearMap
  have use : ∀ᶠ x in outer, DifferentiableAt ℝ (L ∘ f) x ∧
      ∀ y z, fderiv ℝ (L ∘ f) x y z = fderiv ℝ (L ∘ f) x z y := by
    filter_upwards [h.cd, closed] with x m b
    have d := m.differentiableAt (by simp)
    refine ⟨L.differentiableAt.comp _ d, fun y z => ?_⟩
    rw [fderiv_comp _ L.differentiableAt d, L.fderiv]
    change fderiv ℝ f x y ⬝ᵥ z = fderiv ℝ f x z ⬝ᵥ y
    simp only [fderiv_apply_eq_sum_pd, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    rw [← pd_apply d, b, pd_apply d]
    ring
  obtain ⟨u, du⟩ := Tetra.primitive use
  have grad := h.map L
  refine ⟨u, potential hp ?_ (grad.congr (du.mono fun _ h => h.fderiv)), ?_⟩
  · filter_upwards [grad.cd, throughout du] with x m d
    refine contDiffAt_infty.mpr fun k => ContDiffAt.of_le
      (contDiffAt_succ_iff_hasFDerivAt.mpr
        ⟨L ∘ f, ⟨_, d, fun _ h => h⟩, contDiffAt_infty.mp m k⟩) le_self_add
  · filter_upwards [du] with x h i
    rw [pd, h.fderiv]
    change f x ⬝ᵥ Pi.single i 1 = _
    rw [dotProduct_single, mul_one]

/-! ## Composition and changes of coordinates -/

variable {b : E}

lemma Probe.contract (r : Probe a) (hp : 0 < p) : r.d ^ p ≺ 1 := by
  rw [← near_zero_iff]
  simpa [Real.zero_rpow hp.ne'] using! r.slow.tendsto.rpow_const (.inr hp.le)

omit [NormedSpace ℝ E] in
lemma Probe.shrink (r : Probe a) (hp : 0 < p) {x y : Hy E}
    (h : ‖x-y‖ ≲[.base] r.d ^ p) (k : Near (𝓝 b) y) : Near (𝓝 b) x := by
  have n : Near (𝓝 0) (x - y) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (near_zero_iff.mpr
      ((Budget.bound_base.mp h).trans_strict (r.contract hp)))
  simpa using n.add k

lemma Decay.limit (h : Decay p (fun x => f x - b)) (hp : 0 < p) :
    Tendsto f outer (𝓝 b) := by
  intro _ m
  apply test.mpr
  filter_upwards [h.jets] with a h r
  exact (r.shrink hp (x := f (big r.d r.z)) (y := b) (h r).val tendsto_const_nhds).mem m

lemma Decay.baseline (h : Decay p (fun x => f x - b)) (hp : 0 ≤ p) :
    Decay 0 f := by simpa using (h.mono hp).add (const b)

lemma Decay.smooth [CompleteSpace F] (h : Decay p (fun x => f x - b)) (hp : 0 < p)
    {k : E → F} (hk : ∀ᶠ x in 𝓝 b, ContDiffAt ℝ ∞ k x) :
    Decay p (fun x => k (f x) - k b) where
  cd := by
    filter_upwards [(h.limit hp).eventually hk, (h.baseline hp.le).cd] with _ hk hf
    exact (hk.comp _ hf).sub contDiffAt_const
  jets := by
    filter_upwards [h.jets, (h.baseline hp.le).jets, (Decay.const b).jets] with a h c d r
    have n : Near (𝓝 b) (f (big r.d r.z)) := r.shrink hp (h r).val tendsto_const_nhds
    exact AllJetAt.comp_sub_of_near (f := f ∘ big r.d) (g := fun _ => b)
      (h r) (by simpa using c r) (by simpa [Function.comp_def] using d r) hk.self_of_nhds n tendsto_const_nhds

def Change (Y : X → X) : Prop := Decay (-0.38) (fun x => Y x - x)

namespace Change

variable {Y Z : X → X}

lemma basic (h : Change Y) : Decay (-1) Y := by
  simpa using (Decay.mono h (show -1 ≤ -0.38 by norm_num)).add decay_id

def lift (Y : X → X) (d : ℝ) (z : X) := d • Y (big d z)

lemma lift_eq (Y : X → X) {d : ℝ} (hd : 0 < d) (z) :
    big d (lift Y d z) = Y (big d z) := inv_smul_smul₀ hd.ne' _

lemma tiny (h : Change Y) : ∀ᶠ a in dirs, ∀ r : Probe a,
    AllJetAt .base (r.d ^ (0.62:ℝ)) (fun v => lift Y r.d v - v) r.z := by
  filter_upwards [Decay.jets h] with a h r
  have m := scaleJet r 1 (h r)
  rw [show (-0.38:ℝ) + 1 = 0.62 by norm_num] at m
  refine m.congr ?_
  filter_upwards [r.pos] with _ hd
  refine .of_forall fun v => ?_
  simp [lift, big, smul_sub, smul_inv_smul₀ hd.ne']

lemma close (h : Change Y) : ∀ᶠ a in dirs, ∀ r : Probe a, Near (𝓝 a) (lift Y r.d r.z) := by
  filter_upwards [h.tiny] with a h r
  exact r.shrink (by norm_num) (h r).val r.near

lemma outer_map (h : Change Y) : Tendsto Y outer outer := by
  intro S m
  apply test.mpr
  filter_upwards [test.mp (eventually_mem_set.mpr m), h.close] with a k h r
  have v : Ev (big r.d (lift Y r.d r.z) ∈ S) := k ⟨_, _, r.tends, h r⟩
  filter_upwards [v, r.pos] with _ v hd
  rw [lift_eq Y hd] at v
  exact v

lemma sub (h : Change Y) [CompleteSpace E] (g : Decay p f) :
    Decay (p+0.62) (fun x => f (Y x) - f x) where
  cd := by
    filter_upwards [g.cd, h.outer_map.eventually g.cd, h.basic.cd] with _ c d m
    exact (d.comp _ m).sub c
  jets := by
    filter_upwards [g.jets, h.tiny, h.close, h.basic.jets] with a g t c h r
    have b : AllJetAt .base 1 (lift Y r.d) r.z := by
      simpa [Function.comp_def] using! scaleJet r 1 (h r)
    have d := AllJetAt.comp_sub (g := fun x => x) (h := f ∘ big r.d)
      (t r) b (.of_near contDiffAt_id r.near)
      (B := r.d ^ p) (fun _ z => g ⟨_, _, r.tends, (c r).of_segment r.near z⟩)
    refine (d.mono r.mul_rate).congr ?_
    filter_upwards [r.pos] with _ hd
    exact .of_forall fun x => by simp only [Function.comp_apply, lift_eq Y hd]

lemma pre (h : Change Y) [CompleteSpace E] (g : Decay p f) : Decay p (f ∘ Y) := by
  simpa [Function.comp_def] using ((h.sub g).mono (show p ≤ p+0.62 by linarith)).add g

lemma comp (h : Change Y) (i : Change Z) : Change (Y ∘ Z) := by
  simpa [Change, Function.comp_def] using ((i.pre h).add i)

end Change

/-! ## Euler homotopy: integrating modulo faster decay -/

abbrev Smooth (x : X) (f : X → E) := ContDiffAt ℝ ∞ f x
abbrev D (x : X) (f : X → E) := DifferentiableAt ℝ f x

lemma d {x} (h : Smooth x f) : D x f := h.differentiableAt (by simp)
lemma pd_s {x} (h : Smooth x f) (i) : Smooth x (pd i f) := h.pd i (by simp)

lemma swap {x} (h : Smooth x f) (i j) : pd i (pd j f) x = pd j (pd i f) x :=
  pd_comm (h.of_le (by decide)) i j

lemma germ_diff (h : f =ᶠ[outer] g) (i) : pd i f =ᶠ[outer] pd i g :=
  (throughout h).mono fun _ h => Filter.EventuallyEq.pd_eq h

namespace Euler

abbrev Field := X → ℝ
abbrev Row := Idx → Field

def dotX (v : Row) (x : X) := ∑ i, x i * v i x

def curl (v : Row) (i j) (x) := pd i (v j) x - pd j (v i) x

variable {u v : Row} {x : X} {f g : Field}

lemma contract (h : ∀ i, Decay (p+1) (v i)) : Decay p (dotX v) := by
  apply Decay.sum
  intro i
  exact ((decay_id.ap i).mul (h i)).mono (by rarith)

lemma dot_diff (h : ∀ i, D x (v i)) : D x (dotX v) :=
  DifferentiableAt.fun_sum fun i _ => (differentiableAt_apply i x).mul (h i)

lemma dot_pd (h : ∀ i, D x (v i)) (i) :
    pd i (dotX v) x = v i x + dotX (fun j => pd i (v j)) x := by
  unfold dotX
  rw [pd_fun_sum (fun j _ => (differentiableAt_apply j x).fun_mul (h j))]
  simp_rw [pd_fun_mul (differentiableAt_apply _ x) (h _), pd_proj]
  simp [Finset.sum_add_distrib]

lemma dot_sub (v u : Row) (x) :
    dotX v x - dotX u x = dotX (fun i z => v i z - u i z) x := by
  simp [dotX, mul_sub, Finset.sum_sub_distrib]

lemma dot_congr (h : ∀ i, v i x = u i x) : dotX v x = dotX u x := by simp [dotX, h]

lemma eq (p : ℝ) (f : Field) :
    op p f = fun y => dotX (pd · f) y + p * f y := by
  funext y
  rw [op, fderiv_apply_eq_sum_pd]
  rfl

lemma add (hf : D x f) (hg : D x g) (p : ℝ) :
    op p (fun y => f y + g y) x = op p f x + op p g x := by
  simp [op, fderiv_fun_add hf hg]; ring

lemma sub (hf : D x f) (hg : D x g) (p : ℝ) :
    op p (fun y => f y - g y) x = op p f x - op p g x := by
  simp [op, fderiv_fun_sub hf hg]; ring

lemma diff (hf : Smooth x f) (p : ℝ) (i) : pd i (op p f) x = op (p+1) (pd i f) x := by
  have v := fun j => d (pd_s hf j)
  rw [eq, pd_fun_add (dot_diff v) ((d hf).const_mul p), dot_pd v, pd_const_mul, eq,
    dot_congr (swap hf i)]
  ring

lemma curl_diff (p : ℝ) (h : ∀ i, Decay q (v i)) (e : ∀ i, op p (v i) =ᶠ[outer] u i)
    (i j) : op (p+1) (curl v i j) =ᶠ[outer] curl u i j := by
  filter_upwards [(h i).cd, (h j).cd, germ_diff (e j) i, germ_diff (e i) j] with x hi hj ei ej
  rw [diff hj] at ei
  rw [diff hi] at ej
  unfold curl
  rw [sub (d (pd_s hj i)) (d (pd_s hi j)), ei, ej]

lemma split (h : ∀ i, D x (v i)) (j) :
    op 1 (v j) x - dotX (fun i => curl v i j) x = pd j (dotX v) x := by
  unfold curl
  rw [eq, dot_pd h, ← dot_sub]
  ring

/-- An almost-closed 1-form has an approximate primitive; the
derivative error is one order worse than the curl. -/
lemma lift (hp : p < 0) (hq : 1 + 0.1 ≤ q) (v : Row)
    (h : ∀ i, Decay (p+1) (v i)) (c : ∀ i j, Decay (q+1) (curl v i j)) :
    ∃ f, Decay p f ∧ ∀ j, Decay q (fun x => v j x - pd j f x) := by
  let b j := dotX (fun i => curl v i j)
  let e j := inverse 1 (b j)
  let k j x := v j x - e j x
  have raw j : Decay q (b j) := contract (fun i => c i j)
  have error j : Decay q (e j) := decay (raw j) hq
  have base j : Decay (p+1) (k j) := (h j).sub ((error j).mono (by linarith only [hp, hq]))
  have s := eventually_all.mpr fun j => (h j).cd
  have rel j : op 1 (k j) =ᶠ[outer] pd j (dotX v) := by
    filter_upwards [s, (error j).cd, (identities (raw j) hq).2] with x m n t
    rw [sub (d (m j)) (d n), show op 1 (e j) x = b j x from t]
    exact split (fun i => d (m i)) j
  have closed (i j) : curl k i j =ᶠ[outer] 0 := by
    have fast : Decay (q+1) (curl k i j) := by
      refine ((c i j).sub (((error j).diff i).sub ((error i).diff j))).congr ?_
      filter_upwards [s, (error j).cd, (error i).cd] with x m a b
      simp only [curl, k]
      rw [pd_fun_sub (d (m j)) (d a), pd_fun_sub (d (m i)) (d b)]
      ring
    refine unique fast (α := 1+1) (by linarith only [hq]) ((curl_diff 1 base rel i j).trans ?_)
    filter_upwards [(contract h).cd] with x m
    exact sub_eq_zero.mpr (swap m i j)
  have array : Decay (p+1) (fun x j => k j x) := .pi base
  obtain ⟨f, a, t⟩ := integrate hp array (eventually_all.mpr fun i =>
    eventually_all.mpr fun j => (closed i j).mono fun _ h => sub_eq_zero.mp h)
  refine ⟨f, a, fun j => (error j).congr ?_⟩
  filter_upwards [t] with x h
  simp [h, k]

end Euler

end

section
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Filter _root_.Set Ultra
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise
open Coord

sb_fix_matrix

abbrev M := Mat 4 4
abbrev Tensor := X → M
local notation "η" => eta 4

variable {G H : Tensor} {x : X} {p q : ℝ}

namespace Decay

lemma scale {f : X → ℝ} (h : Decay p f) (b : ℝ) : Decay p (fun x => b * f x) := by
  simpa only [zero_add] using (const b).mul h

lemma ent (h : Decay p G) (i j) : Decay p (fun x => G x i j) :=
  have h' : Decay p (fun x i j => G x i j) := h
  (h'.ap i).ap j

lemma mat (h : ∀ i j, Decay p (fun x => G x i j)) : Decay p G :=
  show Decay p (fun x i j => G x i j) from pi fun i => pi (h i)

lemma tr (h : Decay p G) : Decay p (fun x => (G x)ᵀ) :=
  mat fun i j => h.ent j i

lemma mm (h : Decay p G) (k : Decay q H) : Decay (p+q) (fun x => G x * H x) :=
  mat fun i j => sum fun a => (h.ent i a).mul (k.ent a j)

lemma left (A : M) (h : Decay p G) : Decay p (fun x => A * G x) := by
  simpa only [zero_add] using (const A).mm h

lemma lin (h : Decay p G) : Decay (p+1+1) (linR G) := by
  refine pi fun i => pi fun j => pi fun k => pi fun l => ?_
  have d a b := ((h.diff b).diff a).ent
  simpa only [linR, div_eq_inv_mul] using!
    ((((d k j i l).add (d l i j k)).sub (d k i j l)).sub (d l j i k)).scale 2⁻¹

end Decay

/-! ## First-kind symbols -/

lemma pd_symmetric (h : D x G) (s : ∀ᶠ y in 𝓝 x, (G y).IsSymm) (i) :
    (pd i G x).IsSymm := by
  rw [Matrix.IsSymm, ← pd_matrix_transpose h]
  exact Filter.EventuallyEq.pd_eq s

def gam (G : Tensor) (i j k : Idx) (x : X) :=
  2⁻¹ * (pd j G x i k + pd k G x i j - pd i G x j k)

namespace gam

lemma decay (h : Decay p G) (i j k) : Decay (p+1) (gam G i j k) :=
  ((((h.diff j).ent i k).add ((h.diff k).ent i j)).sub ((h.diff i).ent j k)).scale _

lemma diff (h : Smooth x G) (i j k) : D x (gam G i j k) :=
  let r n := (d (pd_s h n)).matrix_elem
  differentiableAt_const _ |>.mul (((r j i k).add (r k i j)).sub (r i j k))

lemma derivative (h : Smooth x G) (i j k l) :
    pd l (gam G i j k) x =
      2⁻¹ * (pd l (pd j G) x i k + pd l (pd k G) x i j - pd l (pd i G) x j k) := by
  have c n := d (pd_s h n)
  have r n := (c n).matrix_elem
  unfold gam
  rw [pd_const_mul, pd_fun_sub ((r j i k).fun_add (r k i j)) (r i j k),
    pd_fun_add (r j i k) (r k i j)]
  simp only [pd_matrix_elem (c _)]

lemma curl (h : Smooth x G) (i j k l) :
    pd k (gam G i j l) x - pd l (gam G i j k) x = linR G x i j k l := by
  rw [derivative h, derivative h, swap h k l, linR]
  ring

lemma comm (s : ∀ k, (pd k G x).IsSymm) (i j k) : gam G i j k x = gam G i k j x := by
  rw [gam, gam, (s i).apply k j]
  ring

lemma compat (s : ∀ k, (pd k G x).IsSymm) (i j k) :
    gam G i k j x + gam G j k i x = pd k G x i j := by
  rw [gam, gam, (s j).apply i k, (s i).apply j k, (s k).apply i j]
  ring

end gam

/-! ## Korn

Given h = O(r⁻ᵖ), solve x·∂ Pᵢⱼ = xᵏ Γᵢₖⱼ[h] with the same decay.
Then h = P + Pᵀ. The curl of P is controlled by the linearized
curvature, giving an approximate primitive for each row of P.
-/

namespace Korn

open Euler

def force (G : Tensor) (i j) := dotX (fun k => gam G i k j)

def row (G : Tensor) (i : Idx) : Row := fun j => inverse 0 (force G i j)

lemma add_force (h : D x G) (s : ∀ k, (pd k G x).IsSymm) (i j) :
    force G i j x + force G j i x = op 0 (fun z => G z i j) x := by
  simp only [Euler.eq, zero_mul, add_zero]
  simp only [force, dotX, ← Finset.sum_add_distrib, ← mul_add, gam.compat s, pd_matrix_elem h]

lemma curl_force (h : Smooth x G) (s : ∀ k, (pd k G x).IsSymm) (i k l) :
    curl (force G i) k l x = dotX (fun j z => linR G z i j k l) x := by
  rw [curl, force, force, dot_pd (fun j => gam.diff h i j l), dot_pd (fun j => gam.diff h i j k),
    gam.comm s i k l, add_sub_add_left_eq_sub, dot_sub]
  exact dot_congr (fun j => gam.curl h i j k l)

/-- Hypotheses of the exterior Korn step. -/
structure Data (p q : ℝ) (G : Tensor) : Prop where
  low : 0.62 ≤ p
  high : 1.1 ≤ q
  le : p ≤ q
  decay : Decay p G
  symm : ∀ᶠ x in outer, (G x).IsSymm
  fast : Decay (q+1+1) (linR G)

namespace Data

variable (m : Data p q G)
include m

lemma p0 : 0 + 0.1 ≤ p := (by norm_num : (0:ℝ) + 0.1 ≤ 0.62).trans m.low

lemma raw (i j) : Decay p (force G i j) := contract (fun k => gam.decay m.decay i k j)
lemma rate (i j) : Decay p (row G i j) := Euler.decay (m.raw i j) m.p0
lemma ode (i j) : op 0 (row G i j) =ᶠ[outer] force G i j :=
  (identities (m.raw i j) m.p0).2

lemma symmetric (i j) :
    ∀ᶠ x in outer, row G i j x + row G j i x = G x i j := by
  have h := ((m.rate i j).add (m.rate j i)).sub (m.decay.ent i j)
  refine (unique h m.p0 ?_).mono fun _ h => sub_eq_zero.mp h
  filter_upwards [(m.rate i j).cd, (m.rate j i).cd, m.decay.cd, throughout m.symm,
    m.ode i j, m.ode j i] with x a b c s e f
  rw [Euler.sub ((d a).fun_add (d b)) ((d c).matrix_elem i j),
    Euler.add (d a) (d b), e, f, add_force (d c) (pd_symmetric (d c) s), sub_self, Pi.zero_apply]

lemma almost (i k l) : Decay (q+1) (curl (row G i) k l) := by
  have base : Decay (p+1) (curl (row G i) k l) :=
    ((m.rate i l).diff k).sub ((m.rate i k).diff l)
  refine improve (α := 0+1) base (by linarith only [m.low]) ?_ (by linarith only [m.high])
  have raw := contract (fun j => (((m.fast.ap i).ap j).ap k).ap l)
  refine raw.congr ((curl_diff 0 (m.rate i) (m.ode i) k l).trans ?_)
  filter_upwards [m.decay.cd, throughout m.symm] with _ c s
  exact curl_force c (pd_symmetric (d c) s) i k l

/-- Approximate symmetrized gradient. -/
lemma gradient :
    ∃ u : X → X, Decay (-0.38) u ∧ Decay p (jacmat u) ∧
      Decay q (fun x => G x - jacmat u x - (jacmat u x)ᵀ) := by
  have each (i) := Euler.lift (by norm_num : (-0.38:ℝ) < 0) (by linarith only [m.high])
    (row G i) (fun j => (m.rate i j).mono (by linarith only [m.low])) (m.almost i)
  choose f rate err using each
  let u x i := f i x
  have raw : Decay (-0.38) u := .pi rate
  have good (i j) : Decay q (fun x => row G i j x - jacmat u x i j) := by
    refine (err i j).congr ?_
    filter_upwards [raw.cd] with x h
    rw [jacmat_apply, ← pd_apply (d h)]
  refine ⟨u, raw, .mat fun i j => ?_, .mat fun i j => ?_⟩
  · simpa using (m.rate i j).sub ((good i j).mono m.le)
  · refine ((good i j).add (good j i)).congr ?_
    filter_upwards [m.symmetric i j] with x h
    simp only [Matrix.sub_apply, Matrix.transpose_apply, ← h]
    ring

end Data

end Korn

variable {Y : X → X}

def perturb (Y : X → X) (x) := jacmat Y x - 1

lemma korn (m : Korn.Data p q G) :
    ∃ Y, Change Y ∧ Decay p (perturb Y) ∧
      Decay q (fun x => G x + η * perturb Y x + (perturb Y x)ᵀ * η) := by
  obtain ⟨u, base, grad, err⟩ := m.gradient
  let L := (Matrix.toLin' η).toContinuousLinearMap
  let Y (x : X) := x - L (u x)
  have j : ∀ᶠ x in outer, perturb Y x = -(η * jacmat u x) := by
    filter_upwards [base.cd] with x c
    ext i k
    change pd k (fun z => id z - (L ∘ u) z) x i - (1:M) i k = _
    rw [pd_fun_sub differentiableAt_id (L.differentiableAt.comp x (d c)),
      pd_comp L.differentiableAt (d c), L.fderiv, Pi.sub_apply,
      ← jacmat_apply, jacmat_id, sub_right_comm, sub_self, zero_sub]
    rfl
  refine ⟨Y, ?_, ((grad.left η).neg.congr j), err.congr ?_⟩
  · simpa [Change, Y] using (base.map L).neg
  · filter_upwards [j] with x h
    rw [h, Matrix.transpose_neg, Matrix.transpose_mul, (isSymm_eta 4).eq, neg_mul,
      mul_neg, ← mul_assoc, eta_mul_eta, one_mul,
      mul_assoc, eta_mul_eta, mul_one, ← sub_eq_add_neg, ← sub_eq_add_neg]

/-! ## Curvature expansion -/

namespace Curvature

lemma raise (h : IsMetricAt ∞ G x) (i j k) :
    christ G x i k j = ∑ a, (G x)⁻¹ i a * gam G a j k x := by
  have s := pd_symmetric (d h.contDiffAt) h.eventually_isSymm
  rw [christ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [gam, (s k).apply a j, (s j).apply a k, (s a).apply j k]
  ring

set_option backward.isDefEq.respectTransparency.types false in
lemma lower (h : IsMetricAt ∞ G x) (i j k) :
    gam G i j k x = ∑ a, G x i a * christ G x a k j := by
  simp_rw [raise h, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, ← Matrix.mul_apply, Matrix.mul_nonsing_inv _ h.isUnit_det]
  simp

lemma pd_low (h : ∀ᶠ y in 𝓝 x, IsMetricAt ∞ G y) (i j k l) :
    pd l (gam G i j k) x = ∑ a,
      (pd l G x i a * christ G x a k j + G x i a * pd l (christ G) x a k j) := by
  have g := d h.self_of_nhds.contDiffAt
  have c := d (h.self_of_nhds.christ_contDiffAt (by simp))
  have ca (a) := differentiableAt_pi.mp c a
  have cb a := differentiableAt_pi.mp (ca a) k
  have cc a := differentiableAt_pi.mp (cb a) j
  have e : gam G i j k =ᶠ[𝓝 x] fun y => ∑ a, G y i a * christ G y a k j :=
    h.mono fun _ h => lower h i j k
  rw [e.pd_eq, pd_fun_sum (fun a _ => (g.matrix_elem i a).fun_mul (cc a))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [pd_fun_mul (g.matrix_elem i a) (cc a), pd_matrix_elem g,
    pd_apply (cb a), pd_apply (ca a), pd_apply c]

def error (G : Tensor) (x : X) : T4 4 :=
  fun i j k l => ∑ a,
    (G x i a * (∑ b,
      (christ G x a k b * christ G x b l j - christ G x a l b * christ G x b k j)) -
      pd k G x i a * christ G x a l j + pd l G x i a * christ G x a k j)

lemma expansion (h : ∀ᶠ y in 𝓝 x, IsMetricAt ∞ G y) :
    riemann G x - linR G x = error G x := by
  funext i j k l
  simp only [Pi.sub_apply, riemann, riemannUp, ← gam.curl h.self_of_nhds.contDiffAt,
    pd_low h, ← Finset.sum_sub_distrib, error]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

lemma nonsingular {b : M} (hb : b.det ≠ 0) : ∀ᶠ A in 𝓝 b, A.det ≠ 0 :=
  continuous_id.matrix_det.continuousAt.eventually_ne hb

lemma eta_det : Matrix.det η ≠ 0 := by
  have s := congrArg Matrix.det (eta_mul_eta 4)
  intro e
  simp [Matrix.det_mul, e] at s

lemma pd_rate (h : Decay p (fun x => G x - η)) (i) : Decay (p+1) (pd i G) :=
  (h.diff i).congr (.of_forall fun _ => (pd_sub_const η).symm)

lemma chr (h : Decay p (fun x => G x - η)) (hp : 0 < p) (i j k) :
    Decay (p+1) (fun x => christ G x i j k) := by
  have inv := (h.smooth hp ((nonsingular eta_det).mono fun _ h => contDiffAt_matrix_inv h)).baseline hp.le
  have r a := (pd_rate h a).ent
  unfold christ
  refine Decay.scale (Decay.sum fun a => ?_) _
  exact ((inv.ent i a).mul (((r j k a).add (r k j a)).sub (r a j k))).mono (by simp)

lemma quadratic (h : Decay p (fun x => G x - η)) (hp : 0 < p)
    (met : ∀ᶠ x in outer, IsMetricAt ∞ G x) :
    Decay (p+1+(p+1)) (fun x => riemann G x - linR G x) := by
  refine Decay.congr ?_ ((throughout met).mono fun _ m => expansion m)
  have c := chr h hp
  have r a := (pd_rate h a).ent
  unfold error
  refine .pi fun i => .pi fun j => .pi fun k => .pi fun l => .sum fun a => ?_
  refine .add (.sub ?_ ((r k i a).mul (c a l j))) ((r l i a).mul (c a k j))
  exact (((h.baseline hp.le).ent i a).mul (.sum fun b =>
    ((c a k b).mul (c b l j)).sub ((c a l b).mul (c b k j)))).mono (by simp)

end Curvature

/-! ## Pullback errors

The coordinate change affects tensors via

* A shift, costing an extra 0.62 orders
* Multiplication by Jacobian factors, `1 + O(r⁻ᵖ)`
-/

lemma pull4_error {T : X → T4 4} (h : Decay q T) (k : Decay p (fun x => G x - 1)) (hp : 0 < p) :
    Decay (q+p) (fun x => pull4 (T x) (G x) - T x) := by
  refine Decay.congr (f := fun x => pull4 (T x) (G x) - pull4 (T x) 1) ?_
    (.of_forall fun x => by simp only [pull4_one])
  refine .pi fun i => .pi fun j => .pi fun m => .pi fun l => ?_
  simp only [Pi.sub_apply, pull4, eval4, Matrix.col_apply, ← Finset.sum_sub_distrib, mul_assoc]
  refine .sum fun a => .sum fun b => .sum fun c => .sum fun d => ?_
  simp only [← mul_sub]
  refine ((((h.ap a).ap b).ap c).ap d).mul ?_
  let f (A : M) := A a i * (A b j * (A c m * A d l))
  refine k.smooth hp (k := f) (.of_forall fun A => ?_)
  have r := (contDiffAt_id (𝕜 := ℝ) (n := ∞) (x := A)).matrix_elem
  exact (r a i).mul ((r b j).mul ((r c m).mul (r d l)))

private lemma det_ne_aux {F : Filter X} (k : Tendsto G F (𝓝 1)) :
    ∀ᶠ x in F, (G x).det ≠ 0 :=
  k.eventually (Curvature.nonsingular (by simp))

lemma det_ne (k : Decay p (fun x => G x - 1)) (hp : 0 < p) :
    ∀ᶠ x in outer, (G x).det ≠ 0 :=
  det_ne_aux (k.limit hp)

lemma riemann_move [CurvatureAPI] (met : ∀ᶠ x in outer, IsMetricAt ∞ G x)
    (h : Decay 3 (riemann G)) (f : Change Y)
    (k : Decay 0.62 (perturb Y)) :
    Decay 3.6 (fun x => riemann (pullback Y G) x - riemann G x) := by
  have pos : (0:ℝ) < 0.62 := by norm_num
  refine (((pull4_error (f.pre h) (G := jacmat Y) k pos).add (f.sub h)).mono (by norm_num)).congr ?_
  filter_upwards [f.outer_map.eventually met, f.basic.cd, det_ne (G := jacmat Y) k pos] with x m c t
  rw [(m.of_le (by decide : (2:ℕ∞ω) ≤ ∞)).riemann_pullback (c.of_le (by decide)) t]
  simp

private lemma nonlinear (g J : M) :
    pull g J - g - η * (J - 1) - (J - 1)ᵀ * η =
      (g - η) * (J - 1) + (J - 1)ᵀ * (g - η) + (J - 1)ᵀ * g * (J - 1) := by
  simp only [pull, Matrix.transpose_sub, Matrix.transpose_one]
  noncomm_ring

lemma pull_error (hp : 0 ≤ p) (h : Decay p (fun x => G x - η))
    (f : Change Y) (k : Decay p (perturb Y)) :
    Decay (p+p) (fun x =>
      pullback Y G x - G (Y x) - η * perturb Y x - (perturb Y x)ᵀ * η) := by
  have t : Decay p (fun x => (perturb Y x)ᵀ * G (Y x)) := by
    simpa only [add_zero, Function.comp_apply] using k.tr.mm (f.pre (h.baseline hp))
  have u := f.pre h
  exact (((u.mm k).add (k.tr.mm u)).add (t.mm k)).congr (.of_forall fun _ => nonlinear _ _)

/-! ## Bootstrap

Suppose the metric G matches η+H to order p, and its
curvature matches linR H to order 3.6. Then in new coordinates
the metric matches to improved order. We need the step for
p = 0.62 and p = 1.
-/

structure Model (H : Tensor) : Prop where
  decay : Decay 1 H
  symm : ∀ᶠ x in outer, (H x).IsSymm

def error (G H : Tensor) (x) := G x - η - H x

structure Match (p : ℝ) (G H : Tensor) : Prop where
  met : ∀ᶠ x in outer, IsMetricAt ∞ G x
  metric : Decay p (error G H)
  curvature : Decay 3.6 (fun x => riemann G x - linR H x)

lemma error_lin (g : ∀ᶠ x in outer, Smooth x G) (h : ∀ᶠ x in outer, Smooth x H) :
    ∀ᶠ x in outer, linR (error G H) x = linR G x - linR H x := by
  filter_upwards [throughout (g.and h)] with x hs
  obtain ⟨g, h⟩ := hs.self_of_nhds
  have once i : pd i (error G H) =ᶠ[𝓝 x] fun y => pd i G y - pd i H y := by
    filter_upwards [hs] with y s
    unfold error
    rw [pd_fun_sub ((d s.1).sub_const _) (d s.2), pd_sub_const]
  have twice i j : pd i (pd j (error G H)) x = pd i (pd j G) x - pd i (pd j H) x := by
    rw [(once j).pd_eq, pd_fun_sub (d (pd_s g j)) (d (pd_s h j))]
  funext i j k l
  simp only [Pi.sub_apply, linR, twice, Matrix.sub_apply]
  ring

namespace Match

variable (g : Match p G H) (h : Model H)
include g h

lemma raw (hp : p ≤ 1) : Decay p (fun x => G x - η) := by
  simpa [error] using g.metric.add (h.decay.mono hp)

lemma riem : Decay 3 (riemann G) := by
  simpa using (g.curvature.mono (show (3:ℝ) ≤ 3.6 by norm_num)).add
    (h.decay.lin.mono (by norm_num))

lemma data (low : 0.62 ≤ p) (high : p ≤ 1) :
    Korn.Data p (p+0.6) (error G H) where
  low := low
  high := by linarith only [low]
  le := by linarith only
  decay := g.metric
  symm := by
    filter_upwards [g.met, h.symm] with _ g h
    exact (g.isSymm.sub (isSymm_eta 4)).sub h
  fast := by
    have quad := Curvature.quadratic (g.raw h high) (by linarith only [low]) g.met
    refine ((g.curvature.mono (by linarith only [high])).sub (quad.mono (by linarith only [low]))).congr ?_
    filter_upwards [error_lin (g.met.mono fun _ m => m.contDiffAt) h.decay.cd] with x e
    rw [e]
    abel

lemma step [CurvatureAPI] (low : 0.62 ≤ p) (high : p ≤ 1) :
    ∃ Y, Change Y ∧ Match (p+0.6) (pullback Y G) H := by
  obtain ⟨Y, f, k, err⟩ := korn (g.data h low high)
  have pos : 0 < p := by linarith only [low]
  refine ⟨Y, f, ?_, ?_, ?_⟩
  · filter_upwards [f.outer_map.eventually g.met, f.basic.cd,
      det_ne (G := jacmat Y) k pos] with x m c t
    exact m.pullback (c.of_le (by simp)) t
  · have b := g.raw h high
    refine ((err.add ((f.sub b).mono (by linarith only))).add
      ((pull_error pos.le b f k).mono (by linarith only [low]))).congr ?_
    exact .of_forall fun x => by simp only [error]; abel
  · simpa using (riemann_move g.met (g.riem h) f (k.mono low)).add g.curvature

end Match

lemma iterations [CurvatureAPI] (g : Match 0.62 G H) (h : Model H) :
    ∃ Y, Change Y ∧ Decay 1.6 (error (pullback Y G) H) := by
  obtain ⟨Y, f, m⟩ := g.step h le_rfl (by norm_num)
  have one : Match 1 (pullback Y G) H := ⟨m.met, m.metric.mono (by norm_num), m.curvature⟩
  obtain ⟨Z, k, n⟩ := one.step h (by norm_num) le_rfl
  refine ⟨Y ∘ Z, f.comp k, (n.metric.mono (by norm_num)).congr ?_⟩
  filter_upwards [k.outer_map.eventually f.basic.cd, k.basic.cd] with x a b
  rw [error, error, pullback_comp (d a) (d b)]

/-! ## Passing to the exterior germs -/

def sector (s : ℝ) := {x : X | |x 0| < s * rad (sp x)}

variable {s : ℝ}

lemma sector_open : IsOpen (sector s) :=
  isOpen_lt (continuous_apply 0).abs (continuous_const.mul (continuous_rad.comp continuous_sp))

lemma sector_dirs (h : 0 < s) : ∀ᶠ a in dirs, a ∈ sector s :=
  mem_nhdsSet_iff_forall.mpr fun a ha => sector_open.mem_nhds (show |a 0| < _ by
    simpa [ha.1] using mul_pos h (rad_pos_iff.mpr ha.2))

abbrev spacelike (x : X) := |x 0| < rad (sp x)

lemma space_open : IsOpen {x | spacelike x} :=
  isOpen_lt (continuous_apply 0).abs (continuous_rad.comp continuous_sp)

lemma space_dirs : ∀ᶠ a in dirs, spacelike a := by
  simpa only [spacelike, sector, mem_ofPred_eq, one_mul] using sector_dirs zero_lt_one

lemma space_outer : ∀ᶠ x in outer, spacelike x := by
  rw [test]
  filter_upwards [space_dirs] with a ha r
  filter_upwards [r.near.mem (space_open.mem_nhds ha), r.pos] with _ h p
  simp only [spacelike, big, Pi.smul_apply, smul_eq_mul, abs_mul, sp_smul, rad_smul]
  exact mul_lt_mul_of_pos_left h (abs_pos.mpr (inv_pos.mpr p).ne')

variable {t : ℝ}

lemma scale_model (h : RestModel H) (hx : spacelike x) (ht : 0 < t) :
    H (big t x) = t • H x := by
  rw [← h.homog x hx _ (inv_pos.mpr ht), smul_inv_smul₀ ht.ne']
  rfl

lemma model (h : RestModel H) : Model H := by
  refine ⟨⟨space_outer.mono (fun x hx => h.cd x hx), ?_⟩,
    space_outer.mono (fun x hx => h.symm x hx)⟩
  filter_upwards [space_dirs] with a ha r
  have jet : AllJetAt .base (r.d ^ (0:ℝ)) H r.z := by
    simpa using AllJetAt.of_near (h.cd a ha) r.near
  have v := scaleJet r 1 jet
  rw [zero_add] at v
  refine v.congr ?_
  filter_upwards [r.near.mem (space_open.mem_nhds ha), r.pos] with _ s t
  filter_upwards [space_open.mem_nhds s] with x hx
  rw [Real.rpow_one]
  exact scale_model h hx t

lemma pd_scale {b : ℝ} (ht : 0 < t)
    (h : ∀ x, spacelike x → G (big t x) = b • G x) (i) (x) (hx : spacelike x) :
    pd i G (big t x) = (t*b) • pd i G x := by
  have e : (G ∘ big t) =ᶠ[𝓝 x] b • G :=
    (eventually_mem_set.mpr (space_open.mem_nhds hx)).mono h
  rw [mul_smul, ← pd_const_smul, ← e.pd_eq]
  simp only [pd, Function.comp_def, big, fderiv_comp_smul, smul_apply, smul_inv_smul₀ ht.ne']

lemma scale_lin (h : RestModel H) (hx : spacelike x) (ht : 0 < t) :
    linR H (big t x) = t^2 • t • linR H x := by
  have once := pd_scale ht (fun x hx => scale_model h hx ht)
  funext i j k l
  simp only [Pi.smul_apply, linR, pd_scale ht (once _) _ x hx, Matrix.smul_apply, smul_eq_mul]
  ring

lemma initial (g : Rough G H) (h : RestModel H) : Match 0.62 G H := by
  obtain ⟨s, hs, raw⟩ := g
  have get a (ha : a ∈ sector s) (r : Probe a) :=
    raw r.d r.z a r.pos r.small r.near ha
  have dirs := sector_dirs hs.1
  have met : ∀ᶠ x in outer, IsMetricAt ∞ G x :=
    test.mpr (dirs.mono fun a ha r => (get a ha r).1)
  have base : Decay 0.62 (fun x => G x - η) :=
    ⟨met.mono (fun _ m => m.contDiffAt.sub contDiffAt_const),
      dirs.mono (fun a ha r => (get a ha r).2.1)⟩
  have m := (model h).decay
  refine ⟨met, base.sub (m.mono (by norm_num)),
    Decay.mono (p := 1.605+2) ⟨?_, ?_⟩ (by norm_num)⟩
  · filter_upwards [met, m.lin.cd] with x g c
    exact (g.riemann_contDiffAt (by decide)).sub c
  · filter_upwards [dirs, space_dirs] with a ha hz r
    refine (scaleJet r 2 (get a ha r).2.2).congr ?_
    filter_upwards [r.pos, r.near.mem (space_open.mem_nhds hz)] with _ ht hs
    filter_upwards [space_open.mem_nhds hs] with x hx
    rw [Function.comp_apply, scale_lin h hx ht, Real.rpow_two, smul_sub, inv_pow,
      smul_inv_smul₀ (pow_ne_zero 2 ht.ne')]
    rfl

theorem provider [CurvatureAPI] : GaugeAPI where
  adjust := by
    intro G H h g
    obtain ⟨Y, f, m⟩ := iterations (initial g h) (model h)
    refine ⟨Y, fun t z a p s n hz hx => ?_⟩
    have ha : a ∈ equator := ⟨hz, hx⟩
    let r : Probe a :=
      ⟨t, z, tendsto_nhdsWithin_iff.mpr ⟨near_zero_iff.mpr s, p⟩, n⟩
    refine ⟨?_, (dirs_here m.jets ha r).congr ?_, dirs_here (test.mp f.basic.cd) ha r⟩
    · have v := scaleJet r 1 (dirs_here (Decay.jets f) ha r)
      rw [show (-0.38:ℝ) + 1 = 0.62 by norm_num] at v
      simpa only [Real.rpow_one] using! v
    · filter_upwards [p, n.mem (space_open.mem_nhds (dirs_here space_dirs ha))] with _ ht hs
      filter_upwards [space_open.mem_nhds hs] with x hx
      simp only [Function.comp_apply, error, r, scale_model h hx ht]
      rfl

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.NP.Alt.Gauge.provider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.Gauge
