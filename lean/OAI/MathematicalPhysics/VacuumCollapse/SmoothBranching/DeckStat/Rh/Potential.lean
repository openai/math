module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Rh.Active
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Rh.SignalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency

/-!
# Bessel calculus at the weld

This file gives some exact identities for physical Bessel multipliers on
the smooth periodic fields of Rh, and more generally Sobolev lifting. A
`Smooth` field has all absolute regularity orders, but need not be a family
of C-infinity fields. The Fourier identities are genuine eventual exact
equalities of functions.

* `rayAnalyze`: Fourier coefficients for testing an identity.
* `Runs`: operators mapping Sobolev orders on the arrays; lifted mapping
  properties for smooth periodic fields.
* `lighter`, `heavier`: the Bessel multipliers of orders -1 and 1.
  Inverse laws, derivative identities, norm payments.
* `Plush`: tangent approximation supplement for nonlinear maps of potentials.
* `stripe`, `reel`: Fourier-array interface supplement.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Rh

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped ComplexConjugate FastInstances FastInstances.Normed
open Ultra Micro Stat Filter

local notation "N" => Freq.N
local notation "ii" => Complex.I

/-- Basic Fourier identities on the torus. -/
class Harmony : Prop where
  analyze_synth {a : Arr (Λ 3)} : Summable a → analyze (synth a) = a
  analyze_pd {u : V 3 → ℂ} : TPer u → ContDiff ℝ 1 u → ∀ i,
    analyze (pd i u) = diffOp i (analyze u)

attribute [local irreducible] GBound
attribute [local instance 1002] Pi.addCommGroup Pi.addCommMonoid Pi.module

section Fourier
open SmoothBranching.Extensions

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {u v : Stage E} {a b s t : ℝ} {c : Hy ℝ}

/-! ## Absolute smoothness -/

theorem Smooth.diff (hu : Smooth u) : Ev (Differentiable ℝ u) :=
  hu.cd_one.mono fun h => h.differentiable one_ne_zero

theorem Smooth.cont (hu : Smooth u) : Ev (Continuous u) :=
  hu.diff.mono fun h => h.continuous

theorem Smooth.neg (hu : Smooth u) : Smooth (-u) :=
  hu.map (-(ContinuousLinearMap.id ℝ E))

theorem Smooth.sub (hu : Smooth u) (hv : Smooth v) : Smooth (u - v) := by
  simp only [sub_eq_add_neg]
  exact hu.add hv.neg

theorem Smooth.sum {ι : Type} {s : Finset ι} {f : Hy (ι → V 3 → E)}
    (h : ∀ i ∈ s, Smooth (f i)) : Smooth (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Smooth.pd_map (hu : Smooth u) (i) (p : E →L[ℝ] F) :
    Ev (pd i (fun x => p (u x)) = fun x => p (pd i u x)) :=
  hu.diff.mono fun h => funext fun x => pd_clm_comp p (h x)

protected theorem Smooth.pd_add (hu : Smooth u) (hv : Smooth v) (i) :
    Ev (pd i (u + v) = pd i u + pd i v) :=
  (hu.diff.and hv.diff).mono fun h => funext fun x => SmoothBranching.pd_add (h.1 x) (h.2 x)

protected theorem Smooth.pd_sub (hu : Smooth u) (hv : Smooth v) (i) :
    Ev (pd i (u - v) = pd i u - pd i v) :=
  (hu.diff.and hv.diff).mono fun h => funext fun x => SmoothBranching.pd_sub (h.1 x) (h.2 x)

protected theorem Smooth.pd (hu : Smooth u) (i) : Smooth (pd i u) :=
  ⟨hu.per.mono (by
    intro _ h x k
    have e : (fun y => u (y + grid k)) = u := funext fun y => h y k
    unfold SmoothBranching.pd
    rw [← fderiv_comp_add_right, e]),
   fun k => (hu.cd (k + 1)).mono fun h => h.pd i (by simp)⟩

theorem Smooth.channel_pd [Harmony] (hu : Smooth u) (i) :
    Ev (∀ p, rayAnalyze p (pd i u) = diffOp i (rayAnalyze p u)) := by
  filter_upwards [hu.per, hu.cd_one] with _ hp hd p
  let q := Complex.ofRealCLM.comp p
  have e : pd i (fun x => q (u x)) = fun x => q (pd i u x) :=
    funext fun x => pd_clm_comp q (hd.differentiable one_ne_zero x)
  change analyze (fun x => q (pd i u x)) = _
  rw [← e]
  exact Harmony.analyze_pd (hp.map q) (q.contDiff.comp hd) i

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- Test an identity on all modes and all real channels. Torus Sobolev
embedding contains the separation fact we need. -/
theorem Smooth.channels [TorBoxAPI] (hu : Smooth u) (hv : Smooth v)
    (h : Ev (∀ p, rayAnalyze p u = rayAnalyze p v)) : Ev (u = v) := by
  have H : Macro (u - v) 0 := by
    intro k
    unfold Sob GBound
    refine ⟨0, ?_, .refl _⟩
    filter_upwards [(hu.sub hv).per, (hu.sub hv).cont, h] with _ hp hc h
    refine TorBall.mk hp hc le_rfl fun p => ?_
    change Ball _ (rayAnalyze p (u - v)) _
    rw [map_sub, h p, sub_self, mul_zero]
    exact .zero
  simp only [funext_iff, ev_forall]
  intro x
  have h : Ev (‖(u - v) x‖ = 0) := by
    fgrow [H.bound x]
  exact h.mono fun hx => sub_eq_zero.mp (norm_eq_zero.mp hx)

/-! ## Lifting

Doing a Fourier-side operation on every real channel, with reality by
flip-conjugation. -/

abbrev Motor := Op (Λ 3) (Λ 3)

def Faces (T : Motor) : Prop :=
  ∀ x, flipConj (T x) = T (flipConj x)

private theorem Faces.real {T : Motor} (ht : Faces T) (g) :
    star ((synth ∘ₗ T ∘ₗ analyze) g) = (synth ∘ₗ T ∘ₗ analyze) (star g) := by
  simp only [LinearMap.comp_apply, ← synth_flipConj, ht _, flipConj_analyze]

theorem Faces.map {T : Motor} (ht : Faces T) (p : E →L[ℝ] F) (f) :
    Physical.lift T (fun x => p (f x)) = fun x => p (Physical.lift T f x) := by
  rw [Physical.lift_eq, Physical.lift_eq]
  exact (Physical.act_natural ht.real p.toLinearMap f).symm

theorem Faces.send {T : Motor} (ht : Faces T) (p : E →L[ℝ] ℝ) (f) :
    (fun x => (p (Physical.lift T f x) : ℂ)) = synth (T (rayAnalyze p f)) := by
  rw [Physical.lift_eq]
  exact Physical.act_project ht.real (Complex.ofRealCLM.comp p).toLinearMap f

private theorem faces_spread {f : V 3 → E}
    (h : ∀ p : E →L[ℝ] ℝ, TPer (fun x => (p (f x) : ℂ)) ∧
      Continuous (fun x => (p (f x) : ℂ))) : TPer f ∧ Continuous f := by
  let b := Module.finBasis ℝ E
  have h₁ (i) : TPer (fun x => b.repr (f x) i) ∧ Continuous (fun x => b.repr (f x) i) := by
    have hci := h (b.coord i).toContinuousLinearMap
    exact ⟨hci.1.map Complex.re, Complex.continuous_re.comp hci.2⟩
  refine ⟨fun x k => b.repr.injective (Finsupp.ext fun i => (h₁ i).1 x k), ?_⟩
  have hc : Continuous (fun x => ∑ i, b.repr (f x) i • b i) :=
    continuous_finsetSum _ fun i _ => (h₁ i).2.smul continuous_const
  simpa only [b.sum_repr] using hc

structure Runs (T : Hy Motor) : Prop where
  faces : Ev (Faces T)
  order (t : ℝ) : ∃ s : ℝ, Ev (Maps (sob s) (sob t) T)

variable {T : Hy Motor} {R : Hy ℝ → Hy ℝ → Prop} {B : Budget}

namespace Runs

variable [TorBoxAPI]

theorem fits (ht : Runs T) (hu : Smooth u) (t : ℝ) :
    Ev (∀ p, Fits (sob t) (T (rayAnalyze p u))) := by
  obtain ⟨s, hs⟩ := ht.order t
  obtain ⟨_, hm⟩ := hu.exists_macro
  filter_upwards [hs, (hm.sob s).mem] with i ht hu p
  obtain ⟨_, ht⟩ := ht
  obtain ⟨_, hu⟩ := hu
  exact (ht.ap (TorBall.ray hu p)).fits

theorem summable (ht : Runs T) (hu : Smooth u) :
    Ev (∀ p, Summable (T (rayAnalyze p u))) :=
  (ht.fits hu 2).mono fun h p => (h p).summable_sob (by norm_num)

theorem cont (ht : Runs T) (hu : Smooth u) :
    Ev (TPer (Physical.lift T u) ∧ Continuous (Physical.lift T u)) := by
  filter_upwards [ht.faces, ht.summable hu] with i hf hs
  refine faces_spread fun p => ?_
  rw [hf.send]
  exact ⟨tper_synth _, continuous_synth (hs p)⟩

variable [Harmony]

theorem channel (ht : Runs T) (hu : Smooth u) :
    Ev (∀ p, rayAnalyze p (Physical.lift T u) = T (rayAnalyze p u)) := by
  filter_upwards [ht.faces, ht.summable hu] with i hf hs p
  exact (congrArg analyze (hf.send p u)).trans (Harmony.analyze_synth (hs p))

theorem bill [hR : GRel R B] {d : Hy ℝ}
    (ht : Runs T) (hb : Ev (Bd (sob s) (sob t) T d))
    (hx : Sob R s u c) (hu : Smooth u) :
    Sob R t (Physical.lift T u) (d * c) := by
  unfold Sob GBound at hx ⊢
  obtain ⟨r, hx, hr⟩ := hx
  refine ⟨d * r, ?_, GRel.mul_right (.refl d) hr⟩
  filter_upwards [hx, hb, ht.cont hu, ht.channel hu] with i hx hb hc h
  refine TorBall.mk hc.1 hc.2 (mul_nonneg hb.nonneg (TorBall.nonneg hx)) fun p => ?_
  change Ball _ (rayAnalyze p (Physical.lift T u)) _
  rw [h p, mul_left_comm]
  exact hb.ap (TorBall.ray hx p)

theorem bill_one [hR : GRel R B]
    (ht : Runs T) (hb : Ev (Bd (sob s) (sob t) T 1))
    (hx : Sob R s u c) (hu : Smooth u) :
    Sob R t (Physical.lift T u) c := by
  simpa only [one_mul] using ht.bill hb hx hu

theorem smooth (ht : Runs T) (hu : Smooth u) : Smooth (Physical.lift T u) := by
  refine ⟨(ht.cont hu).mono (fun h => h.1), fun k => ?_⟩
  obtain ⟨s, hs⟩ := ht.order (k+2)
  obtain ⟨d, hd⟩ := ev_exists.mp hs
  obtain ⟨_, hm⟩ := hu.exists_macro
  exact (ht.bill hd (hm.sob s) hu).tor_cd (by push_cast; linarith only)

end Runs

/-! ## Bessel multipliers -/

def wind (s : ℝ) : (V 3 → E) →ₗ[ℝ] V 3 → E := Physical.lift (drift s)

def heavier : (V 3 → E) →ₗ[ℝ] V 3 → E := wind 1

theorem drift_apply (a : ℝ) (x : Arr (Λ 3)) (k) :
    drift a x k = (sob a k : ℂ) * x k := rfl

theorem faces_drift (s : ℝ) : Faces (drift s) := by
  intro x
  funext k
  simp [flipConj_apply, drift_apply, sob_apply, brk_neg]

theorem bd_drift (a t : ℝ) : Bd (sob (t + a)) (sob t) (drift a) 1 := by
  rw [sob_add]
  exact bd_weightOp (sob a) _

theorem runs_drift (a : ℝ) : Runs (drift a) :=
  ⟨.of_forall (faces_drift a), fun t => ⟨_, .of_forall ⟨_,bd_drift a t⟩⟩⟩

theorem wind_map (a : ℝ) (p : E →L[ℝ] F) (f) :
    wind a (fun x => p (f x)) = fun x => p (wind a f x) :=
  (faces_drift a).map p f

theorem lighter_map (p : E →L[ℝ] F) (f) :
    lighter (fun x => p (f x)) = fun x => p (lighter f x) :=
  wind_map _ p f

theorem heavier_map (p : E →L[ℝ] F) (f) :
    heavier (fun x => p (f x)) = fun x => p (heavier f x) :=
  wind_map _ p f

theorem drift_laplace (x : Arr (Λ 3)) :
    drift 1 (drift 1 x) = x - ∑ i, diffOp i (diffOp i x) := by
  funext k
  rw [drift_apply, drift_apply, ← mul_assoc, ← sq, sob_one, ← Complex.ofReal_pow, brk_sq]
  have h (r z : ℂ) : ii * r * (ii * r * z) = -(r^2 * z) := by
    rw [← mul_assoc, ← sq, mul_pow, Complex.I_sq, neg_one_mul, neg_mul]
  rw [Pi.sub_apply, Finset.sum_apply]
  simp only [Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_one,
    diffOp_apply, h, Finset.sum_neg_distrib]
  rw [sub_neg_eq_add, ← Finset.sum_mul, add_mul, one_mul]

variable [TorBoxAPI] [Harmony]

namespace Smooth

protected theorem wind (hu : Smooth u) (a : ℝ) : Smooth (wind a u) :=
  (runs_drift a).smooth hu

protected theorem lighter (hu : Smooth u) : Smooth (lighter u) :=
  hu.wind (-1)

protected theorem heavier (hu : Smooth u) : Smooth (heavier u) :=
  hu.wind 1

theorem channel_wind (hu : Smooth u) (a : ℝ) :
    Ev (∀ p, rayAnalyze p (wind a u) = drift a (rayAnalyze p u)) :=
  (runs_drift a).channel hu

theorem channel_lighter (hu : Smooth u) :
    Ev (∀ p, rayAnalyze p (lighter u) = drift (-1) (rayAnalyze p u)) :=
  hu.channel_wind _

theorem channel_heavier (hu : Smooth u) :
    Ev (∀ p, rayAnalyze p (heavier u) = drift 1 (rayAnalyze p u)) :=
  hu.channel_wind _

theorem wind_wind (hu : Smooth u) (a b : ℝ) :
    Ev (wind a (wind b u) = wind (a + b) u) := by
  apply ((hu.wind b).wind _).channels (hu.wind _)
  filter_upwards [(hu.wind b).channel_wind a, hu.channel_wind b, hu.channel_wind (a + b)]
    with _ h₁ h₂ h₃ p
  rw [h₁ p, h₂ p, h₃ p]
  funext k
  rw [drift_apply, drift_apply, drift_apply, sob_add, Wt.mul_apply, Complex.ofReal_mul, mul_assoc]

theorem wind_zero (hu : Smooth u) : Ev (wind 0 u = u) := by
  apply (hu.wind _).channels hu
  filter_upwards [hu.channel_wind 0] with _ h p
  rw [h p]
  funext k
  rw [drift_apply, sob_zero, Wt.one_apply, Complex.ofReal_one, one_mul]

theorem lighter_heavier (hu : Smooth u) :
    Ev (lighter (heavier u) = u) := by
  filter_upwards [hu.wind_wind (-1) 1, hu.wind_zero] with _ e h
  rw [neg_add_cancel, h] at e
  exact e

theorem heavier_lighter (hu : Smooth u) :
    Ev (heavier (lighter u) = u) := by
  filter_upwards [hu.wind_wind 1 (-1), hu.wind_zero] with _ e h
  rw [add_neg_cancel, h] at e
  exact e

theorem wind_pd (hu : Smooth u) (a : ℝ) (i) :
    Ev (wind a (pd i u) = pd i (wind a u)) := by
  apply ((hu.pd i).wind _).channels ((hu.wind _).pd _)
  filter_upwards [hu.channel_pd i, (hu.pd i).channel_wind a, hu.channel_wind a,
    (hu.wind a).channel_pd i] with _ h₁ h₂ h₃ h₄ p
  rw [h₂ p, h₁ p, h₄ p, h₃ p]
  funext k
  rw [drift_apply, diffOp_apply, diffOp_apply, drift_apply]
  exact mul_left_comm ..

theorem lighter_pd (hu : Smooth u) (i) :
    Ev (lighter (pd i u) = pd i (lighter u)) :=
  hu.wind_pd _ i

theorem heavier_pd (hu : Smooth u) (i) :
    Ev (heavier (pd i u) = pd i (heavier u)) :=
  hu.wind_pd _ i

theorem heavier_heavier (hu : Smooth u) :
    Ev (heavier (heavier u) = u - ∑ i, pd i (pd i u)) := by
  apply hu.heavier.heavier.channels (hu.sub (sum fun i _ => (hu.pd i).pd i))
  filter_upwards [hu.channel_heavier, hu.heavier.channel_heavier,
    eventually_all.mpr hu.channel_pd, eventually_all.mpr fun i => (hu.pd i).channel_pd i]
    with _ h₁ h₂ h₃ h₄ p
  rw [h₂ p, h₁ p, drift_laplace, map_sub, map_sum]
  simp only [h₄, h₃]

/-- Recover the potential from the function and the gradient. -/
theorem recover (hu : Smooth u) :
    Ev (heavier u = lighter u - ∑ i, pd i (lighter (pd i u))) := by
  filter_upwards [hu.heavier_heavier, hu.heavier.lighter_heavier,
    eventually_all.mpr fun i => (hu.pd i).lighter_pd i] with _ h₁ h₂ h₃
  simpa only [h₁, map_sub, map_sum, h₃] using h₂.symm

end Smooth

/-! ## Accounting -/

namespace Sob
variable [hR : GRel R B]
include hR

protected theorem wind (hx : Sob R s u c) (hu : Smooth u) (a : ℝ) :
    Sob R (s - a) (wind a u) c :=
  (runs_drift a).bill_one (.of_forall (bd_drift _ _))
    (by simpa only [sub_add_cancel] using hx) hu

protected theorem lighter (hx : Sob R s u c) (hu : Smooth u) :
    Sob R (s + 1) (lighter u) c := by
  simpa only [sub_neg_eq_add] using! hx.wind hu (-1)

protected theorem heavier (hx : Sob R s u c) (hu : Smooth u) :
    Sob R (s - 1) (heavier u) c :=
  hx.wind hu 1

end Sob

protected theorem Macro.wind (hu : Macro u c) (a : ℝ) : Macro (wind a u) c := by
  intro k
  simpa only [add_sub_cancel_right] using (hu.sob (k+a)).wind hu.smooth a

protected theorem Macro.lighter (hu : Macro u c) : Macro (lighter u) c :=
  hu.wind _

protected theorem Macro.heavier (hu : Macro u c) : Macro (heavier u) c :=
  hu.wind _

variable [Freq]

protected theorem Active.lighter (hu : Active u c) : Active (lighter u) c :=
  fun k => ((hu k).lighter hu.smooth).lower (le_add_of_nonneg_right zero_le_one)

protected theorem Active.heavier (hu : Active u c) : Active (heavier u) (N*c) := by
  intro k
  simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, pow_succ, mul_assoc]
    using (hu (k+1)).heavier hu.smooth

protected theorem Paid.lighter (hu : Paid s u) : Paid (s+1) (lighter u) :=
  ⟨hu.active.lighter, hu.bill.lighter hu.active.smooth⟩

protected theorem Paid.heavier [Later] (hu : Paid s u) (hs : 0 ≤ s) :
    Paid (s-1) (heavier u) :=
  ⟨(hu.small_active hs).heavier.trans (by fgrow []), hu.bill.heavier hu.active.smooth⟩

end Fourier

/-! ## Supplement: a Taylor budget

The deterministic tool for smooth nonlinear operations on potentials in
Rh. We need a quadratic pointwise gain at small amplitude, to use with
`Paid.of_bound`; as with the Bessel identities above, all maps can have
just absolute smoothness.
-/

section Taylor
open Metric

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {u v : Stage E}

/-- A smooth rule about the range of `u`. -/
def Plush (φ : Hy (E → F)) (u : Stage E) : Prop :=
  ∀ (x : Hy (V 3)) (z : Hy E), ‖z - u x‖ ≺[sharp] 1 → AllJetAt sharp 1 φ z

variable {φ : Hy (E → F)}

namespace Plush
open scoped Ultra.Grow

theorem deriv (hp : Plush φ u) : Plush (fderiv ℝ φ) u :=
  fun x z hz => (hp x z hz).fderiv

private theorem diff (hp : Plush φ u) (x : Hy (V 3)) (z : Hy E)
    (hz : ‖z-u x‖ ≺[sharp] 1) : Ev (DifferentiableAt ℝ φ z) :=
  (hp x z hz 1).cd.mono fun h => h.differentiableAt (by simp)

omit [NormedSpace ℝ E] in
private theorem center (z : Hy E) : ‖z - z‖ ≺[sharp] 1 := by
  simp only [sub_self, norm_zero]; ugrow []

theorem jet (hp : Plush φ u) (x : Hy (V 3)) : AllJetAt sharp 1 φ (u x) :=
  hp x _ (center _)

theorem move (hp : Plush φ u) (hv : ∀ x : Hy (V 3), ‖v x - u x‖ ≺[sharp] 1) :
    Plush φ v := by
  intro x z hz
  refine hp x z ?_
  have h : ‖z - u x‖ ≲[sharp] ‖z - v x‖ + ‖v x - u x‖ :=
    .of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_sub_le_norm_sub_add_norm_sub ..))
  ugrow [h, hv x, hz]

theorem chain (hp : Plush φ u) (hu : Smooth u) (i) :
    Ev (pd i (fun x => φ (u x)) = fun x => fderiv ℝ φ (u x) (pd i u x)) := by
  simp only [funext_iff, ev_forall]
  intro x
  filter_upwards [hp.diff x _ (center _), hu.diff] with _ hf hd using pd_fun_comp hf (hd x)

private theorem approx (hp : Plush φ u) (x : Hy (V 3)) (y : Hy E)
    (hy : ‖y - u x‖ ≺[sharp] 1) (L : Hy (E →L[ℝ] F)) (r : Hy ℝ)
    (h : ∀ z : Hy E, ‖z - u x‖ ≲[sharp] ‖y - u x‖ → ‖fderiv ℝ φ z - L‖ ≲[sharp] r) :
    ‖φ y - φ (u x) - L (y - u x)‖ ≲[sharp] r * ‖y - u x‖ := by
  let s : Hy (Set E) := closedBall (u x) ‖y - u x‖
  have hs (z : Hy E) (hz : Ev (z ∈ s)) : ‖z - u x‖ ≲[sharp] ‖y - u x‖ :=
    .of_le (.of_forall (norm_nonneg _)) (by
      simpa only [s, mem_closedBall, dist_eq_norm] using hz)
  have hd : Ev (∀ z ∈ s, DifferentiableAt ℝ φ z) :=
    ev_forall.mpr fun z => ev_imp.mpr fun hz => hp.diff x z (by ugrow [hs z hz, hy])
  obtain ⟨C, hC, _, hm⟩ := GRel.uniform (R := sharp.Bound) (fun z => z ∈ s)
    (fun z => ‖fderiv ℝ φ z - L‖) (fun _ => r) (fun z hz => h z (hs z hz))
  have hv : ‖φ y - φ (u x) - L (y - u x)‖ ≲[sharp] C * |r| * ‖y - u x‖ := by
    refine .of_le (.of_forall (norm_nonneg _)) ?_
    filter_upwards [hd, hm] with _ hd hm
    exact (convex_closedBall _ _).norm_image_sub_le_of_norm_fderiv_le' hd
      (fun z hz => (le_abs_self _).trans (hm z hz))
      (mem_closedBall_self (norm_nonneg _)) (by rw [mem_closedBall, dist_eq_norm])
  ugrow [hC,hv]

theorem lip (hp : Plush φ u) (x : Hy (V 3)) (y : Hy E) (hy : ‖y - u x‖ ≺[sharp] 1) :
    ‖φ y - φ (u x)‖ ≲[sharp] ‖y - u x‖ := by
  have h (z : Hy E) (hz : ‖z - u x‖ ≲[sharp] ‖y - u x‖) :
      ‖fderiv ℝ φ z - 0‖ ≲[sharp] 1 := by
    simp only [sub_zero]
    exact (hp.deriv x z (by ugrow [hz,hy])).val
  simpa only [zero_apply, sub_zero, one_mul] using hp.approx x y hy 0 1 h

theorem quad (hp : Plush φ u) (x : Hy (V 3)) (y : Hy E) (hy : ‖y - u x‖ ≺[sharp] 1) :
    ‖φ y - φ (u x) - fderiv ℝ φ (u x) (y - u x)‖ ≲[sharp] ‖y - u x‖ * ‖y - u x‖ :=
  hp.approx x y hy _ _ fun z hz => (hp.deriv.lip x z (by ugrow [hz,hy])).trans hz

end Plush

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [TorBoxAPI]

theorem Macro.plush (hu : Macro u 1) (hp : Plush φ u) : Macro (fun x => φ (u x)) 1 :=
  hu.comp hp.jet

variable [Freq]

theorem Wide.tighten {c d : Hy ℝ} (hu : Wide u c)
    (h : ∀ x : Hy (V 3), ‖u x‖ ≲ₛ d) (hcd : c ≲[poly] d) : Wide u d :=
  ⟨hu.active.improve (GBound.tor_of_eval hu.active.smooth.per hu.active.smooth.cont h) hcd, h⟩

omit [FiniteDimensional ℝ E] [TorBoxAPI] in
theorem Wide.of_pair (hu : Wide u 1) (hv : Wide (v - u) N⁻¹) : Wide v 1 :=
  ((hv.trans (by fgrow [Freq.large])).add hu).congr (.of_forall (sub_add_cancel ..))

theorem Wide.plush [Later] (hu : Wide u 1) (hp : Plush φ u) : Wide (fun x => φ (u x)) 1 :=
  hu.comp fun x => (hp.jet x).mono_budget sharp_le

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [TorBoxAPI] [Freq] in
def tangentRest (φ : E → F) (base value : E) : F :=
  φ value - φ base - fderiv ℝ φ base (value - base)

variable [Later]

omit [FiniteDimensional ℝ E] [TorBoxAPI] in
theorem Wide.faint (hu : Wide u N⁻¹) (x : Hy (V 3)) : ‖u x‖ ≺[sharp] 1 := by
  fgrow [hu.bound x, Freq.large, sharp_le]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [TorBoxAPI] in
theorem Plush.shift (hp : Plush φ u) (hv : Wide (v - u) N⁻¹) : Plush φ v :=
  hp.move hv.faint

theorem Plush.rest (hp : Plush φ u) (hu : Wide u 1) (hv : Wide (v - u) N⁻¹) :
    Wide (fun x => tangentRest φ (u x) (v x)) (N⁻¹ * N⁻¹) := by
  have hd := hv.bilin (hu.plush hp.deriv) (ContinuousLinearMap.apply ℝ F)
  have hw : Wide (fun x => tangentRest φ (u x) (v x)) 1 :=
    (((hu.of_pair hv).plush (hp.shift hv)).sub (hu.plush hp)).sub
      (hd.trans (by fgrow [Freq.large]))
  refine hw.tighten (fun x => ?_) (Freq.tame.inv.mul Freq.tame.inv).2
  exact ((hp.quad x (v x) (hv.faint x)).mono sharp_le).trans
    ((hv.bound x).mul (hv.bound x))

theorem Wide.pay {s : ℝ} (hu : Wide u (N⁻¹ * N⁻¹)) (hs : s < 1) : Paid s u :=
  Paid.of_bound (hu.active.trans (by fgrow [Freq.large])) hs hu.bound

end Taylor

/-! ## Supplement: connecting Fourier arrays to fields

The deterministic signal rules are about real fields; statistical
preparation often expressed on Fourier side. Scalar and component-array
bridges. -/

section Reels

def stripe : (V 3 → ℝ) →ₗ[ℝ] Arr (Λ 3) :=
  rayAnalyze (ContinuousLinearMap.id ℝ ℝ)

/-- Synthesize a real field from the coefficients. -/
def playStripe : Arr (Λ 3) →ₗ[ℝ] V 3 → ℝ :=
  ((Complex.reLm.compLeft _).comp (synth.restrictScalars ℝ))

variable {R : Hy ℝ → Hy ℝ → Prop} {B : Budget} {s : ℝ} {c : Hy ℝ}
  {u : Stage ℝ} {ξ : Hy (Arr (Λ 3))}

theorem flip_stripe (f) : flipConj (stripe f) = stripe f :=
  flipConj_analyze_real _

protected theorem Sob.stripe (hu : Sob R s u c) :
    RBall R (sob s) (stripe u) c := by
  refine GBound.map hu (.of_forall fun r h => ?_)
  have h := TorBall.ray h (ContinuousLinearMap.id ℝ ℝ)
  rw [ContinuousLinearMap.norm_id, one_mul] at h
  exact h

private theorem ray_stripe (p : ℝ →L[ℝ] ℝ) (f) :
    rayAnalyze p f = (p 1 : ℂ) • stripe f := by
  change analyze (fun x => (p (f x) : ℂ)) = _ • analyze (fun x => (f x : ℂ))
  rw [← map_smul]
  refine congrArg analyze (funext fun x => ?_)
  rw [Pi.smul_apply, smul_eq_mul, mul_comm, ← Complex.ofReal_mul, ← smul_eq_mul,
    ← p.map_smul, smul_eq_mul, mul_one]

theorem Sob.of_stripe (hp : Ev (TPer u)) (hc : Ev (Continuous u))
    (h : RBall R (sob s) (stripe u) c) : Sob R s u c := by
  apply GBound.map h
  filter_upwards [hp, hc] with _ hp hc r hr
  change Ball _ _ _ at hr
  refine TorBall.mk hp hc hr.nonneg fun p => ?_
  change Ball _ (rayAnalyze p u) _
  rw [ray_stripe]
  exact (hr.smul _).mono (mul_le_mul_of_nonneg_right
    (by rw [Complex.norm_real]; simpa using p.le_opNorm 1) hr.nonneg)

structure Quick (ξ : Hy (Arr (Λ 3))) : Prop where
  flip : Ev (flipConj ξ = ξ)
  fits (s : ℝ) : Ev (Fits (sob s) ξ)

theorem Smooth.quick [TorBoxAPI] (hu : Smooth u) : Quick (stripe u) := by
  obtain ⟨_, hm⟩ := hu.exists_macro
  exact ⟨.of_forall (flip_stripe _), fun s => (hm.sob s).stripe.fits⟩

namespace Quick

theorem summable (h : Quick ξ) : Ev (Summable ξ) :=
  (h.fits 2).mono fun hx => hx.summable_sob (by norm_num)

theorem synth_real (h : Quick ξ) : Ev (∀ x, (playStripe ξ x : ℂ) = synth ξ x) := by
  filter_upwards [h.flip] with _ he x
  have : star (synth ξ) = synth ξ := by rw [← synth_flipConj, he]
  exact Complex.conj_eq_iff_re.mp (congrFun this x)

variable [Harmony]

theorem replay (h : Quick ξ) : Ev (stripe (playStripe ξ) = ξ) := by
  filter_upwards [h.synth_real,h.summable] with _ he hs
  exact (congrArg analyze (funext he)).trans (Harmony.analyze_synth hs)

theorem sob (h : Quick ξ) (hb : RBall R (sob s) ξ c) :
    Sob R s (playStripe ξ) c :=
  .of_stripe (.of_forall ((tper_synth _).map Complex.re))
    (h.summable.mono fun hs => Complex.continuous_re.comp (continuous_synth hs))
    (hb.congr (h.replay.mono Eq.symm))

theorem smooth [TorBoxAPI] (h : Quick ξ) : Smooth (playStripe ξ) := by
  refine ⟨.of_forall ((tper_synth _).map Complex.re), fun k => ?_⟩
  obtain ⟨_, hw⟩ := ev_exists.mp (h.fits (k+2))
  exact (h.sob (RBall.of_ball (b := sharp) hw)).tor_cd (by push_cast; linarith only)

end Quick

theorem Smooth.unplay [TorBoxAPI] [Harmony] (hu : Smooth u) :
    Ev (playStripe (stripe u) = u) := by
  apply hu.quick.smooth.channels hu
  filter_upwards [hu.quick.replay] with _ h p
  rw [ray_stripe, ray_stripe, h]

variable {I : Type}

/-- Package the coefficients of an array of fields. -/
def reel : (V 3 → I → ℝ) →ₗ[ℝ] FSeq 3 I where
  toFun f := vanalyze fun x i => f x i
  map_add' f g := by
    rw [← map_add]
    exact congrArg vanalyze (funext fun _ => funext fun _ => Complex.ofReal_add ..)
  map_smul' r f := by
    rw [RingHom.id_apply, ← vanalyze.map_smul_of_tower]
    exact congrArg vanalyze (funext fun _ => funext fun _ => Complex.ofReal_mul ..)

/-- Play the real field from coefficients. -/
def playReel : FSeq 3 I →ₗ[ℝ] V 3 → I → ℝ where
  toFun ξ x i := playStripe (pr i ξ) x
  map_add' _ _ := funext fun x => funext fun i => by
    simp only [map_add, Pi.add_apply]
  map_smul' _ _ := funext fun x => funext fun i => by
    simp only [LinearMap.map_smul_of_tower, RingHom.id_apply, Pi.smul_apply]

theorem pr_reel (i : I) (f) : pr i (reel f) = stripe (fun x => f x i) := rfl

theorem playReel_apply (ζ : FSeq 3 I) (x i) :
    playReel ζ x i = (vsynth ζ x i).re := rfl

theorem vflip_reel (f : V 3 → I → ℝ) : vflipConj (reel f) = reel f :=
  (vflipConj_vanalyze (fun x i => (f x i : ℂ))).trans
    (congrArg vanalyze (funext fun _ => funext fun _ => Complex.conj_ofReal _))

structure VQuick (ζ : Hy (FSeq 3 I)) : Prop where
  flip : Ev (vflipConj ζ = ζ)
  fits (s : ℝ) : Ev (Fits (vsob s) ζ)

variable {ζ : Hy (FSeq 3 I)}

theorem pay_pr (h : RBall R (vsob s) ζ c) (i : I) :
    RBall R (sob s) (pr i ζ) c :=
  GBound.map h (.of_forall fun _ hh => Ball.pr hh i)

theorem VQuick.coord (h : VQuick ζ) (i : I) : Quick (pr i ζ) :=
  ⟨h.flip.mono (by intro _ hx; rw [← pr_vflipConj, hx]), fun s =>
   (h.fits s).mono fun hh => hh.pr i⟩

variable [Fintype I] {f : Stage (I → ℝ)}

theorem VQuick.vsynth_real (h : VQuick ζ) :
    Ev (∀ x i, (playReel ζ x i : ℂ) = vsynth ζ x i) := by
  filter_upwards [eventually_all.mpr fun i => (h.coord i).synth_real] with _ he x i using he i x

section
variable [hR : GRel R B]
include hR

theorem pay_prs (h : ∀ i : I, RBall R (sob s) (pr i ζ) c) :
    RBall R (vsob s) ζ c := by
  have h' (i : I) : RBall R (vsob s) (inj i (pr i ζ)) c :=
    GBound.map (h i) (.of_forall fun _ hh => Ball.inj hh i)
  simpa only [sum_inj_pr] using RBall.sum (t := Finset.univ) fun i _ => h' i

protected theorem Sob.reel (h : Sob R s f c) :
    RBall R (vsob s) (reel f) c :=
  pay_prs fun i => (h.map (ContinuousLinearMap.proj i)).stripe

theorem Sob.of_reel (hp : Ev (TPer f)) (hc : Ev (Continuous f))
    (h : RBall R (vsob s) (reel f) c) : Sob R s f c :=
  .pi fun i => .of_stripe (hp.mono fun hx => hx.map (· i))
    (hc.mono fun hx => continuous_pi_iff.mp hx i) (pay_pr h i)

theorem VQuick.sob [Harmony] (h : VQuick ζ) (hb : RBall R (vsob s) ζ c) :
    Sob R s (playReel ζ) c :=
  .pi fun i => (h.coord i).sob (pay_pr hb i)

end

theorem VQuick.replay [Harmony] (h : VQuick ζ) : Ev (reel (playReel ζ) = ζ) := by
  filter_upwards [eventually_all.mpr fun i => (h.coord i).replay] with _ he
  exact funext fun p => congrFun (he p.2) p.1

variable [TorBoxAPI]

theorem Smooth.vquick (h : Smooth f) : VQuick (reel f) := by
  obtain ⟨_, hm⟩ := h.exists_macro
  exact ⟨.of_forall (vflip_reel _), fun s => (hm.sob s).reel.fits⟩

variable [Harmony]

theorem VQuick.smooth (h : VQuick ζ) : Smooth (playReel ζ) :=
  .pi fun i => (h.coord i).smooth

theorem Smooth.play_reel (h : Smooth f) : Ev (playReel (reel f) = f) := by
  filter_upwards [eventually_all.mpr fun i => (h.map (ContinuousLinearMap.proj i)).unplay] with _ he
  exact funext fun x => funext fun i => congrFun (he i) x

end Reels

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Rh
