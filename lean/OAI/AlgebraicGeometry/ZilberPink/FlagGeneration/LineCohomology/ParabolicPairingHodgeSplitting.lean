module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.ParabolicPairingWirtinger
public import OAI.NumberTheory.Transcendence.IteratedPeriods.PeriodDiskLimits
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.PolarizationTwist
import OAI.NumberTheory.Transcendence.MumfordTate.H.VHSChart

/-!
# Local calculus of high and low pieces

Uses the VHS flag/projector calculus in OAI.NumberTheory.Transcendence; compare the
related Energy calculation in OAI.NumberTheory.Transcendence.MumfordTate.H.VHS.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.ParabolicPairing
open Topology Filter Complex
open scoped ContDiff ComplexConjugate

open Matrix
open OAI.NumberTheory.Transcendence.MumfordTate.Spec OAI.NumberTheory.Transcendence.MumfordTate.H.VHS

variable {n : Type} [DecidableEq n] [Fintype n] {B : Pairing n}

variable {x y : n → ℂ} {f g : ℂ → n → ℂ} {z : ℂ} {p q w : ℤ}

lemma star_h : star (B.h x y) = B.h y x := B.model.symm.eq ..

lemma h_sm (B : Pairing n) (hf : ContDiffAt ℝ ∞ f z) (hg : ContDiffAt ℝ ∞ g z) :
    ContDiffAt ℝ ∞ (fun z => B.h (f z) (g z)) z :=
  (B.model.form.contDiff.contDiffAt.comp z hf).clm_apply hg

lemma h_diff (B : Pairing n) (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    DifferentiableAt ℝ (fun z => B.h (f z) (g z)) z :=
  (B.model.form.hasFDerivAt_of_bilinear hf.hasFDerivAt hg.hasFDerivAt).differentiableAt

lemma dd_h (b) (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dd b (fun z => B.h (f z) (g z)) z = B.h (dd (!b) f z) (g z) + B.h (f z) (dd b g z) := by
  have hh (v) : fderiv ℝ (fun z => B.h (f z) (g z)) z v =
      B.h (f z) (fderiv ℝ g z v) + B.h (fderiv ℝ f z v) (g z) :=
    DFunLike.congr_fun (B.model.form.hasFDerivAt_of_bilinear hf.hasFDerivAt hg.hasFDerivAt).fderiv v
  cases b <;> simp [dd, ddL_def, hh, ddI, map_ofNat] <;> ring

def ReturnEstimates (B : Pairing n) (A : Filtration n) (p : ℤ) (v : n → ℂ) : Prop :=
  ∀ x ∈ A p, B.h x v = 0

variable {A : Filtration n}

lemma ReturnEstimates.flip (hy : ReturnEstimates B A p y) (hx : x ∈ A p) : B.h y x = 0 :=
  B.model.symm.eq_iff.mpr (hy x hx)

lemma ReturnEstimates.sub (hx : ReturnEstimates B A p x) (hy : ReturnEstimates B A p y) : ReturnEstimates B A p (x-y) :=
  fun v hv => by rw [map_sub, hx v hv, hy v hv, sub_zero]

lemma ReturnEstimates.neg (hx : ReturnEstimates B A p x) : ReturnEstimates B A p (-x) :=
  fun v hv => by rw [map_neg, hx v hv, neg_zero]

lemma low_star_iff (ha : OAI.NumberTheory.Transcendence.IteratedPeriods.Antipodal B w A) (e : p + q = w + 1) :
    ReturnEstimates B A p (star x) ↔ x ∈ A q := by
  unfold ReturnEstimates
  rw [← ha.2, star_star, show w - p + 1 = q by omega]

def high (B : Pairing n) (p : ℤ) (A : Filtration n) (v : n → ℂ) : n → ℂ :=
  B.P A p *ᵥ v

def low (B : Pairing n) (p : ℤ) (A : Filtration n) (v : n → ℂ) : n → ℂ :=
  v - high B p A v

lemma high_mem (ha : B.Positive A) : high B p A x ∈ A p := (ha.proj p).mem x

lemma low_mem (ha : B.Positive A) : ReturnEstimates B A p (low B p A x) := by
  intro v hv
  rw [low, map_sub, sub_eq_zero]
  exact ((ha.eq_P_iff (p := p) (x := x)).mp rfl |>.2 v hv).symm

lemma high_zero (ha : B.Positive A) (hx : ReturnEstimates B A p x) : high B p A x = 0 :=
  Eq.symm (ha.eq_P_iff.mpr ⟨zero_mem _, fun v hv => (map_zero (B.h v)).trans (hx v hv).symm⟩)

lemma high_fix (ha : B.Positive A) (hx : x ∈ A p) : high B p A x = x :=
  (ha.proj p).fix x hx

lemma high_push (ha : B.Positive A) {g} (hg : B.Isom g) :
    high B p (push g A) (g *ᵥ x) = g *ᵥ high B p A x := by
  rw [high, high, mulVec_mulVec, ha.P_push hg, ← mulVec_mulVec]

lemma low_push (ha : B.Positive A) {g} (hg : B.Isom g) :
    low B p (push g A) (g *ᵥ x) = g *ᵥ low B p A x := by
  rw [low, low, mulVec_sub, high_push ha hg]

variable {F : ℂ → Filtration n}

lemma high_sm (ha : ∀ z, B.Positive (F z)) (hh : Horizontal F z)
    (hf : ContDiffAt ℝ ∞ f z) :
    ContDiffAt ℝ ∞ (fun z => high B p (F z) (f z)) z := by
  have hp := Horizontal.analyticAt_P (F := fun z => (ha z).flag) hh p
  let r := ContinuousLinearMap.restrictScalarsL ℂ (n → ℂ) (n → ℂ) ℝ ℝ
  refine ((r.contDiff.contDiffAt.comp z hp.contDiffAt).clm_apply hf).congr_of_eventuallyEq ?_
  exact .of_forall fun z => (ha z).P_mulVec ..

lemma low_dd (ha : ∀ z, B.Positive (F z)) (hh : Horizontal F z)
    (hf : DifferentiableAt ℝ f z) (hm : ∀ᶠ z in 𝓝 z, ReturnEstimates B (F z) p (f z))
    (b : Bool) :
    ReturnEstimates B (F z) (if b then p+1 else p) (dd b f z) := by
  intro x hx
  obtain ⟨g, hg, rfl, hd⟩ := hh.lift _ _ hx
  have he : (fun z => B.h (g z) (f z)) =ᶠ[𝓝 z] fun _ => 0 :=
    (hm.and hg.mem).mono fun z h => h.1 _ ((ha z).anti (by cases b <;> simp) h.2)
  have h := dd_congr b he
  have ho := hg.hol.differentiableAt
  have h0 : dd (!b) g z ∈ F z p := by
    cases b
    · simp [dm_zero ho]
    · simpa [dp_deriv ho.hasFDerivAt.hasDerivAt] using hd 1
  rwa [dd_h _ (ho.restrictScalars ℝ) hf, hm.self_of_nhds _ h0, zero_add, dd_const] at h

lemma high_dd (ha : ∀ z, OAI.NumberTheory.Transcendence.IteratedPeriods.Antipodal B w (F z)) (hh : Horizontal F z)
    (hf : DifferentiableAt ℝ f z) (hm : ∀ᶠ z in 𝓝 z, f z ∈ F z p)
    (b : Bool) :
    dd b f z ∈ F z (if b then p else p-1) := by
  let q := w+1-p
  have h := low_dd (p := q) (fun z => (ha z).1) hh hf.star
    (hm.mono fun z hz => (low_star_iff (ha z) (q := p) (by omega)).mpr hz) (!b)
  rw [dd_star, Bool.not_not] at h
  exact (low_star_iff (ha z) (by cases b <;> simp [q])).mp h
