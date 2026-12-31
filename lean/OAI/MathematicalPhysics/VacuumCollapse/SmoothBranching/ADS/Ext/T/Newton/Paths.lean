module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.Topology.ContinuousMap.Units
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# The Newton orbit equations on a half-circle

For the Newton construction in ADS tglide. `Good` below describes a
solution (orbit and widths) and a few open conditions for continuing it.
We will obtain such solutions by an implicit function theorem in
continuous functions on `[0,π]`. A separate argument handles the singular
perturbation for the main orbit; for now just consider point sources at
positive distance.

This file:
* Tools for calculus on paths (lifting pointwise formulas, compactness of
  the primitive operator, etc.)
* The force fields
* The states along the orbit, and the equations
* The half-circle problem and pitch, period and area observables
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Newton

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped RealArith

open Filter Set Topology
open scoped ContDiff ComplexConjugate FastInstances FastInstances.Normed
open scoped Real

abbrev half := Icc 0 Real.pi
abbrev Arc := ↥half

def start : Arc := ⟨0, left_mem_Icc.mpr Real.pi_pos.le⟩
def finish : Arc := ⟨Real.pi, right_mem_Icc.mpr Real.pi_pos.le⟩

def clip : ℝ → Arc := projIcc 0 Real.pi Real.pi_pos.le

lemma continuous_clip : Continuous clip := continuous_projIcc

lemma clip_at (s : Arc) : clip s = s := projIcc_of_mem _ s.2

abbrev Trail (E : Type) [TopologicalSpace E] := C(Arc, E)

-- Additional instance shortcuts for calculus, à la FastInstances.

@[reducible] scoped instance (priority := 1002) normedTrail
    (E : Type) [NormedAddCommGroup E] : NormedAddCommGroup (Trail E) := by infer_instance

@[reducible] scoped instance (priority := 1002) spaceTrail
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : NormedSpace ℝ (Trail E) := by
  infer_instance

@[reducible] scoped instance (priority := 1002) spaceComplex :
    NormedSpace ℝ ℂ := by infer_instance

/-! ## After lifting to the path space -/

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {k : ℕ∞ω}

def evAt (s : Arc) : Trail E →L[ℝ] E := ContinuousMap.evalCLM ℝ s

def plain : E →L[ℝ] Trail E := ContinuousLinearMap.const ℝ Arc

def along (L : E →L[ℝ] F) : Trail E →L[ℝ] Trail F :=
  L.compLeftContinuous ℝ Arc

open Classical in
/-- As path, if continuous. -/
def pack (f : Arc → E) : Trail E :=
  if h : Continuous f then ⟨f, h⟩ else 0

omit [NormedSpace ℝ E] in
lemma pack_eq {f : Arc → E} (h : Continuous f) : ⇑(pack f) = f := by
  rw [pack, dite_eq_left h]
  rfl

lemma Extensions.ContDiffAt.ncomp {f : E → F} {g : F → G} {x : E} {y : F}
    (hg : ContDiffAt ℝ k g y) (hf : ContDiffAt ℝ k f x) (e : f x = y) :
    ContDiffAt ℝ k (fun t => g (f t)) x :=
  (show ContDiffAt ℝ k g (f x) from e.symm ▸ hg).comp _ hf

lemma Extensions.ContDiffAt.nmap {f : E → F} {x : E}
    (h : ContDiffAt ℝ k f x) (L : F →L[ℝ] G) :
    ContDiffAt ℝ k (fun y => L (f y)) x :=
  L.contDiff.contDiffAt.comp x h

/-- A local regularity predicate: after lifting to functions of the angle.
We can stay in pointwise formulas, even with singularities off the local region. -/
def Traces (k : ℕ∞ω) (f : E → Arc → F) (x : E) : Prop :=
  ∃ g : E → Trail F, ContDiffAt ℝ k g x ∧ ∀ᶠ y in 𝓝 x, ∀ s, g y s = f y s

open Newton.Extensions

namespace Traces

variable {f g : E → Arc → F} {x : E}

lemma mk {f : E → Trail F} (h : ContDiffAt ℝ k f x) :
    Traces k (fun y s => f y s) x :=
  ⟨_, h, Eventually.of_forall fun _ _ => rfl⟩

lemma base {f : E → F} (h : ContDiffAt ℝ k f x) :
    Traces k (fun y _ => f y) x :=
  mk (h.nmap plain)

lemma const (a : F) : Traces k (fun _ _ => a) x :=
  base contDiffAt_const

lemma curve {f : Arc → F} (h : Continuous f) :
    Traces k (fun _ => f) x :=
  mk (f := fun _ => ⟨f, h⟩) contDiffAt_const

lemma congr (hf : Traces k f x) (he : ∀ᶠ y in 𝓝 x, ∀ s, f y s = g y s) :
    Traces k g x := by
  obtain ⟨p, hp, h⟩ := hf
  exact ⟨p, hp, (h.and he).mono fun _ e s => (e.1 s).trans (e.2 s)⟩

lemma eq (hf : Traces k f x) (he : ∀ y s, f y s = g y s) : Traces k g x :=
  hf.congr (Eventually.of_forall he)

lemma cont (hf : Traces k f x) : ∀ᶠ y in 𝓝 x, Continuous (f y) := by
  obtain ⟨p, _, h⟩ := hf
  exact h.mono fun y hy => (funext hy : ⇑(p y) = f y) ▸ (p y).continuous

lemma packed (hf : Traces k f x) : ContDiffAt ℝ k (fun y => pack (f y)) x := by
  have hc := hf.cont
  obtain ⟨p, hp, h⟩ := hf
  apply hp.congr_of_eventuallyEq
  filter_upwards [hc, h] with y hy e
  exact ContinuousMap.coe_injective ((pack_eq hy).trans (funext e).symm)

lemma at_time (hf : Traces k f x) (s : Arc) : ContDiffAt ℝ k (fun y => f y s) x := by
  obtain ⟨p, hp, h⟩ := hf
  exact (hp.nmap (evAt s)).congr_of_eventuallyEq (h.mono fun _ e => (e s).symm)

lemma map (hf : Traces k f x) (L : F →L[ℝ] G) :
    Traces k (fun y s => L (f y s)) x := by
  obtain ⟨p, hp, h⟩ := hf
  exact ⟨_, hp.nmap (along L), h.mono fun _ e s => congrArg L (e s)⟩

lemma add (hf : Traces k f x) (hg : Traces k g x) :
    Traces k (fun y s => f y s + g y s) x := by
  obtain ⟨p, hp, h⟩ := hf
  obtain ⟨q, hq, h'⟩ := hg
  exact ⟨_, hp.add hq, (h.and h').mono fun _ e s => congrArg₂ (· + ·) (e.1 s) (e.2 s)⟩

lemma neg (hf : Traces k f x) : Traces k (fun y s => -f y s) x :=
  hf.map (-ContinuousLinearMap.id ..)

lemma sub (hf : Traces k f x) (hg : Traces k g x) :
    Traces k (fun y s => f y s - g y s) x :=
  (hf.add hg.neg).eq fun _ _ => (sub_eq_add_neg ..).symm

lemma sum {ι : Type} {f : ι → E → Arc → F} (h : ∀ i, Traces k (f i) x) (t : Finset ι) :
    Traces k (fun y s => ∑ i ∈ t, f i y s) x := by
  classical
  induction t using Finset.induction_on with
  | empty => exact (const 0).eq fun _ _ => Finset.sum_empty.symm
  | insert i t hi ih => exact ((h i).add ih).eq fun _ _ => by rw [Finset.sum_insert hi]

lemma pi {ι : Type} [Fintype ι] {f : E → Arc → ι → F}
    (h : ∀ i, Traces k (fun y s => f y s i) x) : Traces k f x := by
  classical
  refine (sum (fun i => (h i).map (ContinuousLinearMap.single ℝ (fun _ => F) i)) Finset.univ).eq ?_
  intro y s
  exact Finset.univ_sum_single _

lemma keep (hf : Traces k f x) {U : Set F} (ho : IsOpen U) (he : ∀ s, f x s ∈ U) :
    ∀ᶠ y in 𝓝 x, ∀ s, f y s ∈ U := by
  obtain ⟨p, hp, h⟩ := hf
  have hx : MapsTo (p x) univ U := fun s _ => by rw [h.self_of_nhds s]; exact he s
  have hU := ContinuousMap.isOpen_setOfPred_mapsTo (X := Arc) isCompact_univ ho
  filter_upwards [h, hp.continuousAt (hU.mem_nhds hx)] with y hy hy' s
  rw [← hy s]
  exact hy' (mem_univ s)

lemma stay (hf : Traces k f x) (hn : ∀ s, f x s ≠ 0) :
    ∀ᶠ y in 𝓝 x, ∀ s, f y s ≠ 0 :=
  hf.keep isClosed_singleton.isOpen_compl hn

lemma pos {f : E → Arc → ℝ} (hf : Traces k f x) (hn : ∀ s, 0 < f x s) :
    ∀ᶠ y in 𝓝 x, ∀ s, 0 < f y s :=
  hf.keep isOpen_Ioi hn

section Scalars
variable {K : Type} [RCLike K] {f g : E → Arc → K}

lemma mul (hf : Traces k f x) (hg : Traces k g x) :
    Traces k (fun y s => f y s * g y s) x := by
  obtain ⟨p, hp, h⟩ := hf
  obtain ⟨q, hq, h'⟩ := hg
  exact ⟨_, hp.mul hq, (h.and h').mono fun _ e s => congrArg₂ (· * ·) (e.1 s) (e.2 s)⟩

lemma pow (hf : Traces k f x) (n : ℕ) : Traces k (fun y s => f y s ^ n) x := by
  induction n with
  | zero => exact (const 1).eq fun _ _ => (pow_zero _).symm
  | succ n ih => exact (ih.mul hf).eq fun _ _ => (pow_succ ..).symm

lemma inv (hf : Traces k f x) (hn : ∀ s, f x s ≠ 0) :
    Traces k (fun y s => (f y s)⁻¹) x := by
  obtain ⟨p, hp, h⟩ := hf
  have hu := (p x).isUnit_iff_forall_ne_zero.mpr fun s =>
    (h.self_of_nhds s).trans_ne (hn s)
  refine ⟨_, (contDiffAt_ringInverse ℝ hu.unit).comp x hp, ?_⟩
  filter_upwards [h, hp.continuousAt (Units.isOpen.mem_nhds hu)] with y hy hy' s
  rw [← hy s]
  symm
  apply inv_eq_of_mul_eq_one_right
  exact congrArg (evAt s) (Ring.mul_inverse_cancel (p y) hy')

lemma div (hf : Traces k f x) (hg : Traces k g x) (hn : ∀ s, g x s ≠ 0) :
    Traces k (fun y s => f y s / g y s) x :=
  (hf.mul (hg.inv hn)).eq fun _ _ => (div_eq_mul_inv ..).symm

end Scalars

variable {z : E → Arc → ℂ} {u v : E → Arc → ℝ}

lemma re (hz : Traces k z x) : Traces k (fun y s => (z y s).re) x :=
  hz.map Complex.reCLM

lemma im (hz : Traces k z x) : Traces k (fun y s => (z y s).im) x :=
  hz.map Complex.imCLM

lemma conjg (hz : Traces k z x) : Traces k (fun y s => conj (z y s)) x :=
  hz.map Complex.conjCLE.toContinuousLinearMap

lemma ofReal (hu : Traces k u x) : Traces k (fun y s => (u y s : ℂ)) x :=
  hu.map Complex.ofRealCLM

lemma complex (hu : Traces k u x) (hv : Traces k v x) :
    Traces k (fun y s => Complex.mk (u y s) (v y s)) x :=
  (hu.ofReal.add (hv.ofReal.mul (.const Complex.I))).eq fun y s =>
    Complex.re_add_im ⟨u y s, v y s⟩

end Traces

/-! ## Primitive -/

section
variable [CompleteSpace E]

def anti (p : Trail E) (s : ℝ) : E :=
  ∫ t in (0:ℝ)..s, p (clip t)

lemma anti_deriv (p : Trail E) (s : ℝ) :
    HasDerivAt (anti p) (p (clip s)) s :=
  ((p.continuous.comp continuous_clip).integral_hasStrictDerivAt 0 s).hasDerivAt

lemma anti_deriv_at (p : Trail E) (s : Arc) :
    HasDerivAt (anti p) (p s) s := by
  simpa only [clip_at] using anti_deriv p s

omit [CompleteSpace E] in
lemma anti_zero (p : Trail E) : anti p 0 = 0 :=
  intervalIntegral.integral_same

omit [CompleteSpace E] in
lemma norm_anti_sub (p : Trail E) (s t : ℝ) :
    ‖anti p s - anti p t‖ ≤ ‖p‖ * |s - t| := by
  have hc : Continuous (fun u => p (clip u)) := p.continuous.comp continuous_clip
  rw [anti, anti, intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable ..)
    (hc.intervalIntegrable ..)]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun _ _ => p.norm_coe_le_norm _

omit [CompleteSpace E] in
lemma norm_anti (p : Trail E) (s : Arc) :
    ‖anti p s‖ ≤ π * ‖p‖ := by
  have h := norm_anti_sub p s 0
  rw [anti_zero, sub_zero, sub_zero, abs_of_nonneg s.2.1, mul_comm] at h
  exact h.trans (mul_le_mul_of_nonneg_right s.2.2 (norm_nonneg _))

def primLin : Trail E →ₗ[ℝ] Trail E where
  toFun p := ⟨fun s => anti p s,
    (continuous_iff_continuousAt.mpr fun s => (anti_deriv p s).continuousAt).comp
      continuous_subtype_val⟩
  map_add' p q := ContinuousMap.ext fun _ =>
    intervalIntegral.integral_add
      ((p.continuous.comp continuous_clip).intervalIntegrable ..)
      ((q.continuous.comp continuous_clip).intervalIntegrable ..)
  map_smul' r p := ContinuousMap.ext fun _ =>
    intervalIntegral.integral_smul r (fun s => p (clip s))

def prim : Trail E →L[ℝ] Trail E :=
  primLin.mkContinuous π fun p =>
    (ContinuousMap.norm_le _ (mul_nonneg Real.pi_pos.le (norm_nonneg _))).mpr (norm_anti p)

lemma prim_at (p : Trail E) (s : Arc) : prim p s = anti p s := rfl

lemma anti_of_deriv (p : Trail E) {f : ℝ → E}
    (h : ∀ s : Arc, HasDerivAt f (p s) s) (s : Arc) :
    anti p s = f s - f 0 := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_
    ((p.continuous.comp continuous_clip).intervalIntegrable ..)
  intro t ht
  rw [uIcc_of_le s.2.1] at ht
  let u : Arc := ⟨t, ht.1, ht.2.trans s.2.2⟩
  exact (h u).congr_deriv (congrArg p (clip_at u).symm)

lemma prim_compact [ProperSpace E] : IsCompactOperator (prim (E := E)) := by
  let s : Set (Trail E) := {p | ‖p‖ < 1}
  have hs : s ∈ 𝓝 0 :=
    continuous_norm.continuousAt (gt_mem_nhds (by rw [norm_zero]; exact zero_lt_one))
  refine (isCompactOperator_iff_exists_mem_nhds_isCompact_closure_image _).mpr
    ⟨s, hs, ?_⟩
  let H := (ContinuousMap.isometryEquivBoundedOfCompact Arc E).toHomeomorph
  apply H.isCompact_image.mp
  rw [H.image_closure]
  apply BoundedContinuousFunction.arzela_ascoli _ (isCompact_closedBall 0 π)
  · rintro _ t ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_anti p t).trans (mul_le_of_le_one_right Real.pi_pos.le (le_of_lt hp))
  · intro t
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, ?_⟩
    rintro u hu ⟨_, _, ⟨p, hp, rfl⟩, rfl⟩
    rw [dist_comm] at hu
    rw [dist_eq_norm]
    exact lt_of_le_of_lt ((norm_anti_sub p t u).trans
      (mul_le_of_le_one_left (abs_nonneg _) (le_of_lt hp))) hu

end

/-! ## Tangents

Convenience notation, e.g. when differentiating the residual at a known solution.
Carry both the value and the derivative.
-/

structure Tan (s : ℝ) (f : ℝ → E) (x dx : E) : Prop where
  value : f s = x
  deriv : HasDerivAt f dx s

namespace Tan

variable {s : ℝ} {f g : ℝ → E} {x y dx dy : E}

lemma const (a : E) : Tan s (fun _ => a) a 0 :=
  ⟨rfl, hasDerivAt_const ..⟩

lemma param (s : ℝ) : Tan s (fun t => t) s 1 :=
  ⟨rfl, hasDerivAt_id ..⟩

lemma as_eq (h : Tan s f x dx) (hx : x = y) (hd : dx = dy) : Tan s f y dy :=
  hx ▸ hd ▸ h

lemma change (h : Tan s f x dx) (hd : dx = dy) : Tan s f x dy :=
  hd ▸ h

lemma unique (h : Tan s f x dx) (g : Tan s f y dy) : dx = dy :=
  h.deriv.unique g.deriv

lemma congr (h : Tan s f x dx) (he : f =ᶠ[𝓝 s] g) : Tan s g x dx :=
  ⟨he.symm.self_of_nhds.trans h.value, h.deriv.congr_of_eventuallyEq he.symm⟩

lemma eq (h : Tan s f x dx) (he : ∀ t, f t = g t) : Tan s g x dx :=
  h.congr (Eventually.of_forall he)

lemma bind {g : E → F} {L : E →L[ℝ] F}
    (h : Tan s f x dx) (hg : HasFDerivAt g L x) :
    Tan s (fun t => g (f t)) (g x) (L dx) :=
  ⟨congrArg g h.value, (h.value.symm ▸ hg : HasFDerivAt g L (f s)).comp_hasDerivAt s h.deriv⟩

lemma map (h : Tan s f x dx) (L : E →L[ℝ] F) :
    Tan s (fun t => L (f t)) (L x) (L dx) :=
  h.bind L.hasFDerivAt

lemma add (hf : Tan s f x dx) (hg : Tan s g y dy) :
    Tan s (fun t => f t + g t) (x + y) (dx + dy) :=
  ⟨congrArg₂ (· + ·) hf.value hg.value, hf.deriv.add hg.deriv⟩

lemma sub (hf : Tan s f x dx) (hg : Tan s g y dy) :
    Tan s (fun t => f t - g t) (x - y) (dx - dy) :=
  ⟨congrArg₂ (· - ·) hf.value hg.value, hf.deriv.sub hg.deriv⟩

lemma neg (hf : Tan s f x dx) :
    Tan s (fun t => - f t) (-x) (-dx) :=
  ⟨congrArg Neg.neg hf.value, hf.deriv.neg⟩

lemma pair {g : ℝ → F} {y dy : F}
    (hf : Tan s f x dx) (hg : Tan s g y dy) :
    Tan s (fun t => (f t, g t)) (x,y) (dx,dy) :=
  ⟨congrArg₂ Prod.mk hf.value hg.value, hf.deriv.prodMk hg.deriv⟩

section Scalar
variable {K : Type} [RCLike K] {f g : ℝ → K} {x y dx dy : K}

lemma mul (hf : Tan s f x dx) (hg : Tan s g y dy) :
    Tan s (fun t => f t * g t) (x*y) (dx*y + x*dy) := by
  obtain ⟨rfl, hf⟩ := hf
  obtain ⟨rfl, hg⟩ := hg
  exact ⟨rfl, hf.mul hg⟩

lemma lmul (hf : Tan s f x dx) (a : K) :
    Tan s (fun t => a * f t) (a*x) (a*dx) :=
  ⟨congrArg _ hf.value, hf.deriv.const_mul a⟩

lemma rmul (hf : Tan s f x dx) (a : K) :
    Tan s (fun t => f t * a) (x*a) (dx*a) :=
  ⟨congrArg (· * a) hf.value, hf.deriv.mul_const a⟩

lemma sq (hf : Tan s f x dx) :
    Tan s (fun t => f t ^ 2) (x^2) (2*x*dx) := by
  obtain ⟨rfl, hf⟩ := hf
  exact ⟨rfl, by simpa using hf.fun_pow 2⟩

lemma cube (hf : Tan s f x dx) :
    Tan s (fun t => f t ^ 3) (x^3) (3*x^2*dx) := by
  obtain ⟨rfl, hf⟩ := hf
  exact ⟨rfl, by simpa using hf.fun_pow 3⟩

lemma inv (hf : Tan s f x dx) (hne : x ≠ 0) :
    Tan s (fun t => (f t)⁻¹) x⁻¹ (-dx/x^2) := by
  obtain ⟨rfl, hf⟩ := hf
  exact ⟨rfl, hf.inv hne⟩

lemma div (hf : Tan s f x dx) (hg : Tan s g y dy) (hne : y ≠ 0) :
    Tan s (fun t => f t / g t) (x/y) ((dx*y - x*dy)/y^2) := by
  obtain ⟨rfl, hf⟩ := hf
  obtain ⟨rfl, hg⟩ := hg
  exact ⟨rfl, hf.div hg hne⟩

end Scalar

variable {f : ℝ → ℂ} {x dx : ℂ} {g : ℝ → ℝ} {y dy : ℝ}

lemma re (h : Tan s f x dx) : Tan s (fun t => (f t).re) x.re dx.re :=
  h.map Complex.reCLM

lemma im (h : Tan s f x dx) : Tan s (fun t => (f t).im) x.im dx.im :=
  h.map Complex.imCLM

lemma conjg (h : Tan s f x dx) : Tan s (fun t => conj (f t)) (conj x) (conj dx) :=
  h.map Complex.conjCLE.toContinuousLinearMap

lemma ofReal (h : Tan s g y dy) : Tan s (fun t => (g t : ℂ)) y dy :=
  h.map Complex.ofRealCLM

lemma sin (h : Tan s g y dy) :
    Tan s (fun t => Real.sin (g t)) (Real.sin y) (Real.cos y * dy) := by
  obtain ⟨rfl, h⟩ := h
  exact ⟨rfl, h.sin⟩

lemma cos (h : Tan s g y dy) :
    Tan s (fun t => Real.cos (g t)) (Real.cos y) (-Real.sin y * dy) := by
  obtain ⟨rfl, h⟩ := h
  exact ⟨rfl, h.cos⟩

end Tan

lemma Extensions.HasDerivAt.ntan {f : ℝ → E} {s : ℝ} {x : E} (h : HasDerivAt f x s) :
    Tan s f (f s) x := ⟨rfl, h⟩

/-! ## Fields

`Bank` describes the regular field: the normalized central log, a tilt,
and up to four far-field terms. `World` adds two other on-axis sources, to be
used for satellites. Here and below the field is the *gradient* of the
normalized potential; actual Newton force has the opposite sign.
-/

abbrev Two := Fin 2 → ℝ
abbrev Four := Fin 4 → ℝ
abbrev Bank := ℝ × Four × Four
abbrev World := Bank × Two × Two
abbrev Param := World × ℝ

namespace Bank

def tilt (w : Bank) := w.1
def d (w : Bank) := w.2.1
def a (w : Bank) := w.2.2

def den (w : Bank) (i : Fin 4) (z : ℂ) : ℂ :=
  1 + w.d i * conj z

def field (w : Bank) (z : ℂ) : ℂ :=
  (conj z)⁻¹ - w.tilt - ∑ i, w.a i * (conj z / w.den i z)

def Clear (w : Bank) (z : ℂ) : Prop :=
  z ≠ 0 ∧ ∀ i, w.den i z ≠ 0

def slope (w : Bank) (z : ℂ) : ℂ :=
  -1 / (conj z)^2 - ∑ i, w.a i / (w.den i z)^2

end Bank

namespace World

def bank (w : World) := w.1
def loc (w : World) := w.2.1
def power (w : World) := w.2.2

def den (w : World) (j : Fin 2) (z : ℂ) : ℂ :=
  conj z - w.loc j

def field (w : World) (z : ℂ) : ℂ :=
  w.bank.field z + ∑ j, w.power j * (w.den j z)⁻¹

def Clear (w : World) (z : ℂ) : Prop :=
  w.bank.Clear z ∧ ∀ j, w.den j z ≠ 0

def slope (w : World) (z : ℂ) : ℂ :=
  w.bank.slope z - ∑ j, w.power j / (w.den j z)^2

end World

def Param.world (p : Param) := p.1
def Param.ell (p : Param) := p.2

namespace Traces
variable {x : E}

lemma fst {f : E → Arc → F × G} (hf : Traces k f x) :
    Traces k (fun y s => (f y s).1) x :=
  hf.map (ContinuousLinearMap.fst ..)

lemma snd {f : E → Arc → F × G} (hf : Traces k f x) :
    Traces k (fun y s => (f y s).2) x :=
  hf.map (ContinuousLinearMap.snd ..)

lemma get {ι : Type} [Fintype ι] {f : E → Arc → ι → F}
    (hf : Traces k f x) (i : ι) :
    Traces k (fun y s => f y s i) x :=
  hf.map (ContinuousLinearMap.proj i)

variable {w : E → Arc → World} {b : E → Arc → Bank} {z : E → Arc → ℂ}

lemma bank_den (hb : Traces k b x) (hz : Traces k z x) (i : Fin 4) :
    Traces k (fun y s => (b y s).den i (z y s)) x :=
  (const 1).add ((hb.snd.fst.get i).ofReal.mul hz.conjg)

lemma world_den (hw : Traces k w x) (hz : Traces k z x) (j : Fin 2) :
    Traces k (fun y s => (w y s).den j (z y s)) x :=
  hz.conjg.sub (hw.snd.fst.get j).ofReal

lemma bank (hb : Traces k b x) (hz : Traces k z x)
    (hc : ∀ s, (b x s).Clear (z x s)) :
    Traces k (fun y s => (b y s).field (z y s)) x :=
  ((hz.conjg.inv fun s => (map_ne_zero _).mpr (hc s).1).sub hb.fst.ofReal).sub
    (sum (fun i => (hb.snd.snd.get i).ofReal.mul
      (hz.conjg.div (hb.bank_den hz i) fun s => (hc s).2 i)) _)

lemma field (hw : Traces k w x) (hz : Traces k z x)
    (hc : ∀ s, (w x s).Clear (z x s)) :
    Traces k (fun y s => (w y s).field (z y s)) x :=
  (hw.fst.bank hz fun s => (hc s).1).add
    (sum (fun j => (hw.snd.snd.get j).ofReal.mul
      ((hw.world_den hz j).inv fun s => (hc s).2 j)) _)

lemma bank_clear (hb : Traces k b x) (hz : Traces k z x)
    (hc : ∀ s, (b x s).Clear (z x s)) :
    ∀ᶠ y in 𝓝 x, ∀ s, (b y s).Clear (z y s) := by
  have he := eventually_all.mpr fun i => (hb.bank_den hz i).stay fun s => (hc s).2 i
  filter_upwards [hz.stay fun s => (hc s).1, he] with _ h₁ h₂ s
  exact ⟨h₁ s, fun i => h₂ i s⟩

lemma clear (hw : Traces k w x) (hz : Traces k z x)
    (hc : ∀ s, (w x s).Clear (z x s)) :
    ∀ᶠ y in 𝓝 x, ∀ s, (w y s).Clear (z y s) := by
  have he := eventually_all.mpr fun i => (hw.world_den hz i).stay fun s => (hc s).2 i
  filter_upwards [hw.fst.bank_clear hz fun s => (hc s).1, he] with _ h₁ h₂ s
  exact ⟨h₁ s, fun i => h₂ i s⟩

end Traces

namespace Tan
variable {s : ℝ}

lemma sum {ι : Type} {f : ι → ℝ → E} {x dx : ι → E}
    (h : ∀ i, Tan s (f i) (x i) (dx i)) (t : Finset ι) :
    Tan s (fun v => ∑ i ∈ t, f i v) (∑ i ∈ t, x i) (∑ i ∈ t, dx i) :=
  ⟨Finset.sum_congr rfl (fun i _ => (h i).value), .fun_sum fun i _ => (h i).deriv⟩

variable {f : ℝ → ℂ} {z dz : ℂ}

lemma bank_den (hf : Tan s f z dz) (b : Bank) (i : Fin 4) :
    Tan s (fun t => b.den i (f t)) (b.den i z) (b.d i * conj dz) :=
  ((const 1).add (hf.conjg.lmul _)).change (zero_add _)

lemma bank (hf : Tan s f z dz) (b : Bank) (hc : b.Clear z) :
    Tan s (fun t => b.field (f t)) (b.field z) (b.slope z * conj dz) := by
  have hi (i : Fin 4) : Tan s
      (fun t => b.a i * (conj (f t) / b.den i (f t)))
      (b.a i * (conj z / b.den i z)) (b.a i / (b.den i z)^2 * conj dz) := by
    refine ((hf.conjg.div (hf.bank_den b i) (hc.2 i)).lmul _).change ?_
    unfold Bank.den
    ring
  refine (((hf.conjg.inv ((map_ne_zero _).mpr hc.1)).sub
    (const _)).sub (sum hi Finset.univ)).change ?_
  rw [Bank.slope, sub_mul, Finset.sum_mul, sub_zero]
  ring

lemma world_den (hf : Tan s f z dz) (w : World) (j : Fin 2) :
    Tan s (fun t => w.den j (f t)) (w.den j z) (conj dz) :=
  (hf.conjg.sub (const _)).change (sub_zero _)

lemma field (hf : Tan s f z dz) (w : World) (hc : w.Clear z) :
    Tan s (fun t => w.field (f t)) (w.field z) (w.slope z * conj dz) := by
  have hj (j : Fin 2) : Tan s
      (fun t => w.power j * (w.den j (f t))⁻¹)
      (w.power j * (w.den j z)⁻¹) (-(w.power j / (w.den j z)^2 * conj dz)) :=
    (((hf.world_den w j).inv (hc.2 j)).lmul _).change (by ring)
  refine ((hf.bank w.bank hc.1).add (sum hj Finset.univ)).change ?_
  rw [World.slope, sub_mul, Finset.sum_mul, Finset.sum_neg_distrib, ← sub_eq_add_neg]

end Tan

lemma Bank.den_conj (b : Bank) (z : ℂ) (i : Fin 4) :
    b.den i (conj z) = conj (b.den i z) := by
  simp [Bank.den]

lemma World.den_conj (w : World) (z : ℂ) (j : Fin 2) :
    w.den j (conj z) = conj (w.den j z) := by
  simp [World.den]

lemma Bank.field_conj (b : Bank) (z : ℂ) :
    b.field (conj z) = conj (b.field z) := by
  simp [Bank.field, Bank.den_conj]

lemma World.field_conj (w : World) (z : ℂ) :
    w.field (conj z) = conj (w.field z) := by
  simp [World.field, Bank.field_conj, World.den_conj]

lemma World.clear_conj (w : World) (z : ℂ) :
    w.Clear (conj z) ↔ w.Clear z := by
  simp [World.Clear, Bank.Clear, World.den_conj, Bank.den_conj]

/-! ## State

Write `w` for the velocity, and `n = -i w` (same magnitude; outward
along the base circle). The four complex slots are:

* position z
* n
* renormalized width u + i u'
* energy width v + i v'

The width equations are below. This convention makes time reversal conjugate
the entire state.
-/

abbrev Phase := Fin 4 → ℂ

namespace Phase

def z (x : Phase) := x 0
def n (x : Phase) := x 1
def u (x : Phase) := (x 2).re
def pu (x : Phase) := (x 2).im
def v (x : Phase) := (x 3).re
def pv (x : Phase) := (x 3).im

def mk (z n : ℂ) (u pu v pv : ℝ) : Phase :=
  ![z, n, ⟨u, pu⟩, ⟨v, pv⟩]

lemma ext {x y : Phase} (hz : x.z = y.z) (hn : x.n = y.n) (hu : x.u = y.u)
    (hpu : x.pu = y.pu) (hv : x.v = y.v) (hpv : x.pv = y.pv) : x = y := by
  funext i
  fin_cases i
  · exact hz
  · exact hn
  · exact Complex.ext hu hpu
  · exact Complex.ext hv hpv

def slot (i : Fin 4) : Phase →L[ℝ] ℂ := ContinuousLinearMap.proj i

def zL : Phase →L[ℝ] ℂ := slot 0
def nL : Phase →L[ℝ] ℂ := slot 1
def uL : Phase →L[ℝ] ℝ := Complex.reCLM.comp (slot 2)
def puL : Phase →L[ℝ] ℝ := Complex.imCLM.comp (slot 2)
def vL : Phase →L[ℝ] ℝ := Complex.reCLM.comp (slot 3)
def pvL : Phase →L[ℝ] ℝ := Complex.imCLM.comp (slot 3)

def rev (x : Phase) : Phase := fun i => conj (x i)

def revL : Phase →L[ℝ] Phase :=
  ContinuousLinearMap.pi fun i => Complex.conjCLE.toContinuousLinearMap.comp (slot i)

def Axis (x : Phase) : Prop :=
  ∀ i, (x i).im = 0

lemma rev_rev (x : Phase) : x.rev.rev = x :=
  funext fun _ => starRingEnd_self_apply _

lemma Axis.rev_eq {x : Phase} (h : x.Axis) : x.rev = x := by
  funext i
  refine Complex.ext rfl ?_
  change -(x i).im = _
  rw [h, neg_zero]

end Phase

namespace Traces
variable {f : E → Arc → Phase} {x : E}

lemma z (h : Traces k f x) : Traces k (fun y s => (f y s).z) x :=
  h.map Phase.zL

lemma n (h : Traces k f x) : Traces k (fun y s => (f y s).n) x :=
  h.map Phase.nL

lemma u (h : Traces k f x) : Traces k (fun y s => (f y s).u) x :=
  h.map Phase.uL

lemma pu (h : Traces k f x) : Traces k (fun y s => (f y s).pu) x :=
  h.map Phase.puL

lemma v (h : Traces k f x) : Traces k (fun y s => (f y s).v) x :=
  h.map Phase.vL

lemma pv (h : Traces k f x) : Traces k (fun y s => (f y s).pv) x :=
  h.map Phase.pvL

lemma phase {z n : E → Arc → ℂ} {u pu v pv : E → Arc → ℝ}
    (hz : Traces k z x) (hn : Traces k n x) (hu : Traces k u x)
    (hpu : Traces k pu x) (hv : Traces k v x) (hpv : Traces k pv x) :
    Traces k (fun y s => Phase.mk (z y s) (n y s) (u y s) (pu y s) (v y s) (pv y s)) x := by
  apply pi
  intro i
  fin_cases i
  · exact hz
  · exact hn
  · exact hu.complex hpu
  · exact hv.complex hpv

end Traces

namespace Tan
variable {s : ℝ} {f : ℝ → Phase} {x dx : Phase}

lemma z (h : Tan s f x dx) : Tan s (fun t => (f t).z) x.z dx.z :=
  h.map Phase.zL

lemma n (h : Tan s f x dx) : Tan s (fun t => (f t).n) x.n dx.n :=
  h.map Phase.nL

lemma u (h : Tan s f x dx) : Tan s (fun t => (f t).u) x.u dx.u :=
  h.map Phase.uL

lemma pu (h : Tan s f x dx) : Tan s (fun t => (f t).pu) x.pu dx.pu :=
  h.map Phase.puL

lemma v (h : Tan s f x dx) : Tan s (fun t => (f t).v) x.v dx.v :=
  h.map Phase.vL

lemma pv (h : Tan s f x dx) : Tan s (fun t => (f t).pv) x.pv dx.pv :=
  h.map Phase.pvL

end Tan

lemma Phase.deriv {f : ℝ → Phase} {s : ℝ} {dx : Phase}
    (hz : HasDerivAt (fun t => (f t).z) dx.z s)
    (hn : HasDerivAt (fun t => (f t).n) dx.n s)
    (hu : HasDerivAt (fun t => (f t).u) dx.u s)
    (hpu : HasDerivAt (fun t => (f t).pu) dx.pu s)
    (hv : HasDerivAt (fun t => (f t).v) dx.v s)
    (hpv : HasDerivAt (fun t => (f t).pv) dx.pv s) :
    HasDerivAt f dx s := by
  have helper {g : ℝ → ℂ} {b : ℂ}
      (h₁ : HasDerivAt (fun t => (g t).re) b.re s)
      (h₂ : HasDerivAt (fun t => (g t).im) b.im s) : HasDerivAt g b s := by
    have h := h₁.ntan.ofReal.add (h₂.ntan.ofReal.rmul Complex.I)
    exact ((h.change (Complex.re_add_im b)).eq fun t => Complex.re_add_im (g t)).deriv
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact hz
  · exact hn
  · exact helper hu hpu
  · exact helper hv hpv

open Complex (I)

def dot (z w : ℂ) : ℝ := z.re * w.re + z.im * w.im

lemma dot_self (z : ℂ) : dot z z = ‖z‖ ^ 2 :=
  Complex.normSq_eq_norm_sq z

lemma dot_comm (z w : ℂ) : dot z w = dot w z := by unfold dot; rarith

lemma dot_conj (z w : ℂ) : dot (conj z) (conj w) = dot z w := by
  simp [dot]

lemma dot_neg_left (z w : ℂ) : dot (-z) w = -dot z w := by
  simp [dot, add_comm]

lemma Tan.dot {s : ℝ} {f g : ℝ → ℂ} {x dx y dy : ℂ}
    (hf : Tan s f x dx) (hg : Tan s g y dy) :
    Tan s (fun t => dot (f t) (g t)) (dot x y) (dot dx y + dot x dy) :=
  ((hf.re.mul hg.re).add (hf.im.mul hg.im)).change (by unfold Newton.dot; rarith)

lemma Traces.dot {f g : E → Arc → ℂ} {x : E}
    (hf : Traces k f x) (hg : Traces k g x) :
    Traces k (fun y s => dot (f y s) (g y s)) x :=
  (hf.re.mul hg.re).add (hf.im.mul hg.im)

def Phase.m (x : Phase) : ℝ := dot x.n x.n

lemma Phase.m_rev (x : Phase) : x.rev.m = x.m := dot_conj ..

lemma Traces.m {f : E → Arc → Phase} {x : E} (hf : Traces k f x) :
    Traces k (fun y s => (f y s).m) x :=
  hf.n.dot hf.n

/-! ## Right hand side

With period parameter `l`, the orbit system is `z' = l i n`, `n' = l i g`.
Write `m = |n|²`, `r = m'/(2m)`, `b = 2l n·g/m`, `q = 2l² |g|²/m`.
We use transformed widths u (Pinney width) and v (energy width):
`u ∝ √m ρ`, `v = √m ξ`. This absorbs the second derivative of √m,
so the right hand side contains no differentiation of the field.

    u'' = 2 r u' - q u + 2 m²/u³
    v'' = 2 r v' - q v + l b
-/

def logRate (l : ℝ) (x : Phase) (g : ℂ) : ℝ :=
  -(l * dot (I*x.n) g) / x.m

def bend (l : ℝ) (x : Phase) (g : ℂ) : ℝ :=
  2*l*dot x.n g / x.m

def stiffness (l : ℝ) (x : Phase) (g : ℂ) : ℝ :=
  2*l^2 * dot g g / x.m

def pin (x : Phase) : ℝ :=
  2*x.m^2 / x.u^3

def rhs (l : ℝ) (x : Phase) (g : ℂ) : Phase :=
  Phase.mk
    (l * (I*x.n)) (l * (I*g))
    x.pu (2*logRate l x g*x.pu - stiffness l x g*x.u + pin x)
    x.pv (2*logRate l x g*x.pv - stiffness l x g*x.v + l*bend l x g)

namespace Param

def g (p : Param) (x : Phase) := p.world.field x.z
def r (p : Param) (x : Phase) := logRate p.ell x (p.g x)
def b (p : Param) (x : Phase) := bend p.ell x (p.g x)
def q (p : Param) (x : Phase) := stiffness p.ell x (p.g x)
def flow (p : Param) (x : Phase) := rhs p.ell x (p.g x)

/-- Pole-free and in the physical component for speed, width and period. -/
structure OK (p : Param) (x : Phase) : Prop where
  clear : p.world.Clear x.z
  m : 0 < x.m
  u : 0 < x.u
  ell : 0 < p.ell

lemma OK.rev {p : Param} {x : Phase} (h : p.OK x) : p.OK x.rev :=
  ⟨(p.world.clear_conj _).mpr h.clear, (x.m_rev.trans_gt h.m), h.u, h.ell⟩

lemma g_rev (p : Param) (x : Phase) : p.g x.rev = conj (p.g x) :=
  p.world.field_conj _

private lemma n_rev (x : Phase) : x.rev.n = conj x.n := rfl

private lemma I_conj (z : ℂ) : I * conj z = -conj (I*z) := by simp

lemma r_rev (p : Param) (x : Phase) : p.r x.rev = -p.r x := by
  unfold r logRate
  rw [g_rev, n_rev, I_conj, dot_neg_left, dot_conj, Phase.m_rev]
  rarith

lemma b_rev (p : Param) (x : Phase) : p.b x.rev = p.b x := by
  unfold b bend
  rw [g_rev, n_rev, dot_conj, Phase.m_rev]

lemma q_rev (p : Param) (x : Phase) : p.q x.rev = p.q x := by
  unfold q stiffness
  rw [g_rev, dot_conj, Phase.m_rev]

lemma flow_rev (p : Param) (x : Phase) :
    p.flow x.rev = -(p.flow x).rev := by
  have e (z : ℂ) : p.ell * (I * conj z) = -conj (p.ell * (I*z)) := by simp
  have pinrev : pin x.rev = pin x := by
    unfold pin
    rw [Phase.m_rev]
    rfl
  apply Phase.ext
  · exact e _
  · change p.ell * (I * p.g x.rev) = -conj (p.ell * (I * p.g x))
    rw [g_rev, e]
  · rfl
  · change 2*p.r x.rev*(-x.pu) - p.q x.rev*x.u + pin x.rev =
      - -(2*p.r x*x.pu - p.q x*x.u + pin x)
    rw [r_rev, q_rev, pinrev]
    rarith
  · rfl
  · change 2*p.r x.rev*(-x.pv) - p.q x.rev*x.v + p.ell*p.b x.rev =
      - -(2*p.r x*x.pv - p.q x*x.v + p.ell*p.b x)
    rw [r_rev, q_rev, b_rev]
    rarith

end Param

namespace Traces

variable {x : E} {p : E → Arc → Param}
  {l : E → Arc → ℝ} {f : E → Arc → Phase} {g : E → Arc → ℂ}

lemma logRate (hl : Traces k l x) (hf : Traces k f x) (hg : Traces k g x)
    (hm : ∀ s, (f x s).m ≠ 0) :
    Traces k (fun y s => logRate (l y s) (f y s) (g y s)) x :=
  (hl.mul (((const I).mul hf.n).dot hg)).neg.div hf.m hm

lemma bend (hl : Traces k l x) (hf : Traces k f x) (hg : Traces k g x)
    (hm : ∀ s, (f x s).m ≠ 0) :
    Traces k (fun y s => bend (l y s) (f y s) (g y s)) x :=
  (((const 2).mul hl).mul (hf.n.dot hg)).div hf.m hm

lemma stiffness (hl : Traces k l x) (hf : Traces k f x) (hg : Traces k g x)
    (hm : ∀ s, (f x s).m ≠ 0) :
    Traces k (fun y s => stiffness (l y s) (f y s) (g y s)) x :=
  (((const 2).mul (hl.pow 2)).mul (hg.dot hg)).div hf.m hm

lemma pin (hf : Traces k f x) (hu : ∀ s, (f x s).u ≠ 0) :
    Traces k (fun y s => pin (f y s)) x :=
  ((const 2).mul (hf.m.pow 2)).div (hf.u.pow 3) (fun s => pow_ne_zero _ (hu s))

lemma rhs (hl : Traces k l x) (hf : Traces k f x) (hg : Traces k g x)
    (hm : ∀ s, (f x s).m ≠ 0) (hu : ∀ s, (f x s).u ≠ 0) :
    Traces k (fun y s => rhs (l y s) (f y s) (g y s)) x := by
  have hr := (const 2).mul (hl.logRate hf hg hm)
  have hb := hl.bend hf hg hm
  have hq := hl.stiffness hf hg hm
  exact phase
    (hl.ofReal.mul ((const I).mul hf.n)) (hl.ofReal.mul ((const I).mul hg))
    hf.pu (((hr.mul hf.pu).sub (hq.mul hf.u)).add (hf.pin hu))
    hf.pv (((hr.mul hf.pv).sub (hq.mul hf.v)).add (hl.mul hb))

lemma ok (hp : Traces k p x) (hf : Traces k f x)
    (h : ∀ s, (p x s).OK (f x s)) :
    ∀ᶠ y in 𝓝 x, ∀ s, (p y s).OK (f y s) := by
  filter_upwards [
    hp.fst.clear hf.z fun s => (h s).clear,
    hf.m.pos fun s => (h s).m,
    hf.u.pos fun s => (h s).u,
    hp.snd.pos fun s => (h s).ell
  ] with _ h₁ h₂ h₃ h₄ s
  exact ⟨h₁ s, h₂ s, h₃ s, h₄ s⟩

lemma flow (hp : Traces k p x) (hf : Traces k f x)
    (h : ∀ s, (p x s).OK (f x s)) :
    Traces k (fun y s => (p y s).flow (f y s)) x :=
  hp.snd.rhs hf (hp.fst.field hf.z fun s => (h s).clear)
    (fun s => (h s).m.ne') (fun s => (h s).u.ne')

end Traces

/-! ## Equations on the closed half-circle -/

/-- Derivative along the half-circle, via extension. -/
def Along (f d : Arc → E) : Prop :=
  ∃ g : ℝ → E, ∀ s : Arc, Tan s g (f s) (d s)

lemma Along.change {f d e : Arc → E}
    (h : Along f d) (he : ∀ s, d s = e s) : Along f e :=
  (funext he : d = e) ▸ h

lemma Along.primitive [CompleteSpace E] {f : Arc → E} {d : Trail E}
    (h : Along f d) (s : Arc) : anti d s = f s - f start := by
  obtain ⟨g, hg⟩ := h
  rw [anti_of_deriv d (fun s => (hg s).deriv), (hg s).value]
  exact congrArg _ (hg start).value

lemma Along.unchanged [CompleteSpace E] {f : Arc → E}
    (h : Along f (fun _ => 0)) (s : Arc) : f s = f start := by
  rw [← sub_eq_zero, ← Along.primitive (d := 0) h s, ← prim_at, map_zero]
  rfl

abbrev Track := Trail Phase

def Phase.freq (x : Phase) : ℝ := √2 * x.m / x.u^2

def Param.slip (p : Param) (x : Phase) : ℝ := (p.b x * x.v - p.ell) / x.m

def angle (x : Track) : Trail ℝ := prim (pack fun s => (x s).freq)

def lag (p : Param) (x : Track) : Trail ℝ := prim (pack fun s => p.slip (x s))

lemma angle_start (x : Track) : angle x start = 0 := anti_zero _

lemma lag_start (p : Param) (x : Track) : lag p x start = 0 := anti_zero _

def pitch (x : Track) := angle x finish / π

/-- Will be the energy derivative of the period parameter. -/
def shear (p : Param) (x : Track) := lag p x finish / π

def vavgL : Track →L[ℝ] ℝ :=
  π⁻¹ • ((evAt finish).comp (prim.comp (along Phase.vL)))

lemma vavgL_eq (x : Track) : vavgL x = anti (along Phase.vL x) π / π := by
  rw [div_eq_inv_mul]
  rfl

/-- Will be the normalized area derivative with respect to period parameter. -/
def areaSlope (p : Param) (x : Track) : ℝ := p.ell * vavgL x / shear p x

def Safe (p : Param) (x : Track) := ∀ s, p.OK (x s)

structure Ready (p : Param) (x : Track) : Prop where
  ok : Safe p x
  sin1 : Real.sin (angle x finish) ≠ 0
  sin2 : Real.sin (2 * angle x finish) ≠ 0
  shear_ne : shear p x ≠ 0

structure Runs (p : Param) (x : Track) : Prop where
  motion : Along x (fun s => p.flow (x s))
  start_axis : (x start).Axis
  finish_axis : (x finish).Axis

structure Good (p : Param) (x : Track) : Prop extends Ready p x, Runs p x

lemma Along.prim_of [CompleteSpace E] {f : Arc → E} (hf : Continuous f) :
    Along (prim (pack f)) f :=
  ⟨anti (pack f), fun s => ⟨rfl, (anti_deriv_at ..).congr_deriv (congrFun (pack_eq hf) s)⟩⟩

lemma Traces.freq {x : E} {f : E → Arc → Phase}
    (hf : Traces k f x) (hu : ∀ s, (f x s).u ≠ 0) :
    Traces k (fun y s => (f y s).freq) x :=
  ((const √2).mul hf.m).div (hf.u.pow 2) fun s => pow_ne_zero _ (hu s)

lemma Traces.slip {x : E} {p : E → Arc → Param} {f : E → Arc → Phase}
    (hp : Traces k p x) (hf : Traces k f x) (ho : ∀ s, (p x s).OK (f x s)) :
    Traces k (fun y s => (p y s).slip (f y s)) x :=
  let hm := fun s => (ho s).m.ne'
  let hg := hp.fst.field hf.z fun s => (ho s).clear
  (((hp.snd.bend hf hg hm).mul hf.v).sub hp.snd).div hf.m hm

abbrev Request := Param × Track

namespace Safe
variable {p : Param} {x : Track}

lemma params : Traces ω (fun y : Request => fun _ => y.1) (p,x) :=
  Traces.base contDiffAt_fst

lemma states : Traces ω (fun y : Request => fun s => y.2 s) (p,x) :=
  Traces.mk contDiffAt_snd

lemma eventually (h : Safe p x) : ∀ᶠ y in 𝓝 (p,x), Safe y.1 y.2 :=
  params.ok states h

lemma trSlip (h : Safe p x) :
    Traces ω (fun y : Request => fun s => y.1.slip (y.2 s)) (p,x) :=
  params.slip states h

lemma trFreq (h : Safe p x) :
    Traces ω (fun y : Track => fun s => (y s).freq) x :=
  (Traces.mk contDiffAt_id).freq fun s => (h s).u.ne'

lemma trFlow (h : Safe p x) :
    Traces ω (fun y : Request => fun s => y.1.flow (y.2 s)) (p,x) :=
  params.flow states h

lemma angle_motion (h : Safe p x) : Along (angle x) (fun s => (x s).freq) :=
  .prim_of h.trFreq.cont.self_of_nhds

lemma lag_motion (h : Safe p x) : Along (lag p x) (fun s => p.slip (x s)) :=
  .prim_of h.trSlip.cont.self_of_nhds

lemma angle_cd (h : Safe p x) : ContDiffAt ℝ ω angle x :=
  h.trFreq.packed.nmap prim

lemma lag_cd (h : Safe p x) :
    ContDiffAt ℝ ω (fun y : Request => lag y.1 y.2) (p,x) :=
  h.trSlip.packed.nmap prim

lemma pitch_cd (h : Safe p x) : ContDiffAt ℝ ω pitch x :=
  (h.angle_cd.nmap (evAt finish)).div_const _

lemma shear_cd (h : Safe p x) :
    ContDiffAt ℝ ω (fun y : Request => shear y.1 y.2) (p,x) :=
  (h.lag_cd.nmap (evAt finish)).div_const _

end Safe

lemma Ready.area_cd {p : Param} {x : Track} (h : Ready p x) :
    ContDiffAt ℝ ω (fun y : Request => areaSlope y.1 y.2) (p,x) :=
  (contDiffAt_fst.snd.mul (contDiffAt_snd.nmap vavgL)).div h.ok.shear_cd h.shear_ne

lemma Ready.eventually {p : Param} {x : Track} (h : Ready p x) :
    ∀ᶠ y in 𝓝 (p,x), Ready y.1 y.2 := by
  have hs (s : ℝ) : ContinuousAt Real.sin s := (Real.hasDerivAt_sin s).continuousAt
  have ha : ContinuousAt (fun y : Request => angle y.2 finish) (p,x) :=
    ((h.ok.angle_cd.nmap (evAt finish)).ncomp contDiffAt_snd rfl).continuousAt
  filter_upwards [
    h.ok.eventually,
    ((hs _).comp ha).eventually_ne h.sin1,
    ((hs _).comp (ha.const_mul 2)).eventually_ne h.sin2,
    h.ok.shear_cd.continuousAt.eventually_ne h.shear_ne
  ] with _ ho h1 h2 hd
  exact ⟨ho, h1, h2, hd⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Newton
