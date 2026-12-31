module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Profiles
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Frame
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Spec.tralBoundsOnCylinder
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Spec.Vertical
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Spec.EvalAux.HorizontalAndMixedSpectralBounds
import OAI.Algebra.BigOperators.SumPair
import OAI.Analysis.VectorCalculus.PartialDerivatives
import OAI.Analysis.Calculus.JetBounds.Taylor
import OAI.Analysis.Calculus.JetBounds.CompositionDifference
import Mathlib.Analysis.Complex.ExponentialBounds
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic

/-!
# Modulated envelopes

Profile estimates common to both preparation proofs. `postage` gives the
main bound; see the last section.
-/

open OAI.Algebra.BigOperators OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.NormEstimates
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.VortexLayer

open Set Filter
open scoped Topology FastVector ContDiff

/-! ## Letters and the horizontal plane -/

/-- Inclusion used when slicing horizontally. -/
def insetXY : R2 →L[ℝ] R3 :=
  putCLM.comp (ContinuousLinearMap.inl ℝ R2 ℝ)

lemma insetXY_apply (v : R2) : insetXY v = put v 0 := rfl

lemma norm_insetXY_apply (v : R2) : ‖insetXY v‖ = ‖v‖ := norm_put_zero _

lemma norm_insetXY : ‖insetXY‖ ≤ 1 :=
  insetXY.opNorm_le_bound zero_le_one (by simp [norm_insetXY_apply])

/-- The planar message: two horizontal vorticity components,
then vertical impulse. -/
def letter (p : R3 → ℝ) (x : R3) : R3 := !₂[partialDeriv 1 p x, -partialDeriv 0 p x, p x]

/-- The entries that carry a message. -/
def select : GS →L[ℝ] R3 := GS.pick 3 4 2

/-- Insert message entries (other entries zero). -/
def embed : R3 →L[ℝ] GS :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => !₂[0, 0, x 2, x 0, x 1, 0, 0, 0, 0, 0]
    map_add' := by intros; ext i; fin_cases i <;> simp
    map_smul' := by intros; ext i; fin_cases i <;> simp
  }

lemma embed_apply (x : R3) :
    embed x = !₂[0, 0, x 2, x 0, x 1, 0, 0, 0, 0, 0] := rfl

lemma select_embed (x : R3) : select (embed x) = x := by
  ext i; fin_cases i <;> rfl

lemma norm_embed (x : R3) : ‖embed x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, embed_apply]
  ring

lemma embed_le : ‖embed‖ ≤ 1 :=
  embed.opNorm_le_bound zero_le_one fun x => by rw [one_mul, norm_embed]

lemma weighted_slot (i : Fin 10) :
    (GS.power i = 0 ∧ ∀ x : GS, embed (select x) i = x i) ∨
    (0.05 ≤ GS.power i ∧ ∀ x : R3, embed x i = 0) := by
  have big : (0.05 : ℝ) ≤ 3 := by norm_num
  have bigger : (0.05 : ℝ) ≤ 3.05 := by norm_num
  fin_cases i
  all_goals first
    | exact .inl ⟨rfl, fun _ => rfl⟩
    | refine .inr ⟨?_, fun _ => rfl⟩
      first | exact big | exact bigger | exact le_refl _

lemma profile_zero {Λ : Carriers} {f : Target} {x : R3}
    (h : ∀ a ∈ Λ.base, f a x = 0) :
    profile Λ f x = 0 :=
  Finset.sum_eq_zero fun a ha => by simp [h a ha]

lemma letter_zero {x : R3} {φ : R3 → ℝ} (h : φ =ᶠ[𝓝 x] 0) :
    letter φ x = 0 := by
  rw [letter]
  simp [partialDeriv, h.fderiv_eq, h.eq_of_nhds]

lemma letter_line {u v : R3 → ℝ} (a : ℝ) (hu : Differentiable ℝ u) (hv : Differentiable ℝ v) :
    letter (u + a • v) = letter u + a • letter v := by
  funext x
  have h := ((hu x).hasFDerivAt.add ((hv x).hasFDerivAt.const_smul a)).fderiv
  ext i
  fin_cases i <;> simp [letter, partialDeriv, h]
  exact add_comm ..

private def oscillator (a : ℝ) : R3 →L[ℝ] ℂ :=
  Complex.I • Complex.ofRealCLM.comp (a • EuclideanSpace.proj 0)

lemma wave_smooth (a : ℝ) {k} : ContDiff ℝ k (wave a) :=
  (oscillator a).contDiff.cexp

lemma wave_jet {k : ℕ} {σ a r : ℝ} {x} (hr : 0 ≤ r) (ha : |a| * r ≤ 1) :
    JetBoundAt k σ r (wave a) x 3 := by
  refine (jetAt_wave (EuclideanSpace.proj 0 : R3 →L[ℝ] ℝ) ?_).weaken Real.exp_one_lt_three.le
  rw [max_eq_right hr, ← mul_assoc]
  exact ProductBound.le_one ha (norm_nonneg _) (norm_euc_proj_le _)

lemma smooth_profile {Λ : Carriers} {f : Target}
    (h : ∀ a ∈ Λ.base, ContDiff ℝ ∞ (f a)) : ContDiff ℝ ∞ (profile Λ f) :=
  ContDiff.sum fun a ha => Complex.reCLM.contDiff.comp
    ((h a ha).mul (wave_smooth a))

/-!
## Envelope budgets

We prove the launch estimates first for one target or direction, then take
the required pairs by linearity.

Our basic estimate `Cap` bundles a horizontal Gevrey jet (all orders)
with a finite mixed jet *in shorter vertical units*. By using sufficiently
short units this costs almost nothing beyond the horizontal budget (the
mixed jet differs from its horizontal restriction by a small vertical
perturbation). Thus the carrier discounts are kept even on mixed derivatives.
-/

namespace Envelope
section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uniform jet bound in two vertical units: at zero unit through all
orders, and at unit `d` through order `k`. -/
structure Cap (k : ℕ) (d σ r : ℝ) (f : R3 → E) (A : ℝ) : Prop where
  jet : ∀ {δ : ℝ} {j : ℕ}, δ = 0 ∨ (δ = d ∧ j ≤ k) →
    ∀ x, JetBoundAt j σ r (fun y => f (x + vertScale δ y)) 0 A

namespace Cap

variable {k : ℕ} {d σ r A B : ℝ} {f g : R3 → E}

lemma mono {l : ℕ} {s : ℝ} (hf : Cap k d σ r f A)
    (hl : l ≤ k) (hs : s ≤ r) (hb : A ≤ B) :
    Cap l d σ s f B :=
  ⟨fun h x => ((hf.jet (h.imp_right (And.imp_right (·.trans hl))) x).shrink hs).weaken hb⟩

lemma shrink {s : ℝ} (hf : Cap k d σ r f A) (hs : s ≤ r) : Cap k d σ s f A :=
  hf.mono le_rfl hs le_rfl

lemma weaken (hf : Cap k d σ r f A) (hb : A ≤ B) : Cap k d σ r f B :=
  hf.mono le_rfl le_rfl hb

lemma add (hf : Cap k d σ r f A) (hg : Cap k d σ r g B) :
    Cap k d σ r (fun x => f x + g x) (A + B) :=
  ⟨fun h x => (hf.jet h x).add (hg.jet h x)⟩

lemma mul {f g : R3 → ℂ} (hf : Cap k d σ r f A) (hg : Cap k d σ r g B) :
    Cap k d σ r (fun x => f x * g x) (A * B) :=
  ⟨fun h x => (hf.jet h x).mul (hg.jet h x)⟩

lemma const (c : E) : Cap k d σ r (fun _ => c) ‖c‖ :=
  ⟨fun _ _ => JetBoundAt.const _⟩

lemma re {f : R3 → ℂ} (hf : Cap k d σ r f A) :
    Cap k d σ r (fun x => (f x).re) A :=
  ⟨fun h x => (hf.jet h x).map_of_le_one Complex.reCLM (by simp)⟩

lemma sum {ι : Type*} {s : Finset ι} {f : ι → R3 → E} {A : ι → ℝ}
    (hf : ∀ i ∈ s, Cap k d σ r (f i) (A i)) :
    Cap k d σ r (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, A i) :=
  ⟨fun h x => JetBoundAt.sum (fun i hi => (hf i hi).jet h x)⟩

lemma wave {a : ℝ} (hr : 0 ≤ r) (ha : |a| * r ≤ 1) (hd : |d| ≤ 1) :
    Cap k d σ r (wave a) 3 := by
  refine ⟨?_⟩
  intro δ j h x
  have hδ : |δ| ≤ 1 := h.elim (by rintro rfl; simp) (by rintro ⟨rfl, _⟩; exact hd)
  exact (wave_jet hr ha).pull (vertScale δ)
    (mul_le_of_le_one_left hr ((norm_vertScale_le δ).trans (max_le le_rfl hδ)))

lemma regular (hf : Cap k d σ r f A) (hd : d ≠ 0) : ContDiff ℝ k f := by
  rw [contDiff_iff_contDiffAt]
  intro x
  refine DJetAt.smooth (d := d) ⟨(hf.jet (.inr ⟨rfl, le_rfl⟩) x).smooth, le_rfl⟩ hd

lemma toDJet (hf : Cap k d σ r f A) {R : ℝ} (hR : 1 ≤ R)
    (hr : 1 ≤ R * (r / (k + 1 : ℝ) ^ |σ|)) :
    DJetOn k d f univ (R ^ k * A) := by
  intro x _
  exact (((hf.jet (.inr ⟨rfl, le_rfl⟩) x).orderChange (abs_nonneg σ)
    ((le_abs_self σ).trans (le_add_of_nonneg_left (zero_le_one.trans (le_max_left ..))))).scale
      hR).shrink hr

lemma pd_vert (hf : Differentiable ℝ f) {i : Fin 3} (hi : i ≠ 2) (d : ℝ) (x y : R3) :
    partialDeriv i (fun z => f (x + vertScale d z)) y = partialDeriv i f (x + vertScale d y) := by
  have h : vertScale d (unitVec i) = unitVec i := by
    apply coord_ext <;> simp [unitVec_apply, Ne.symm hi]
  have hj := ((hf _).hasFDerivAt.comp y ((vertScale d).hasFDerivAt.const_add x)).fderiv
  rw [Function.comp_def] at hj
  rw [partialDeriv, hj, ContinuousLinearMap.comp_apply, h]; rfl

lemma pd (hf : Cap (k + 1) d σ r f A) (hd : d ≠ 0) (hr : 0 < r) (hσ : 1 ≤ σ)
    {i : Fin 3} (hi : i ≠ 2) :
    Cap k d σ (r / 2 ^ σ) (partialDeriv i f) (A / (r / 2 ^ σ)) := by
  have hf' := (hf.regular hd).differentiable (by simp)
  refine ⟨?_⟩
  intro δ j h x
  rw [← funext (pd_vert hf' hi δ x)]
  have hj := hf.jet (j := j + 1) (h.imp_right (And.imp_right Nat.succ_le_succ)) x
  exact (hj.fderiv_half hr hσ).map_of_le_one _ (norm_apply_unitVec_le ℝ E i)

private lemma slice_eq (x y : R3) :
    x + vertScale 0 y = put (hor x + hor y) (x 2) := by
  simpa only [vertScale_apply, zero_mul, put_hor, add_zero] using
    (put_add (hor x) (hor y) (x 2) 0).symm

lemma horiz (hf : Cap k d σ r f A) (hr : 0 ≤ r) (j : ℕ) (z : ℝ) :
    JetBoundOn j σ r (fun X => f (put X z)) univ A := by
  intro X _
  have h := hf.jet (j := j) (.inl rfl) (put X z)
  rw [← neg_add_cancel (insetXY X)] at h
  have g := h.pull insetXY (mul_le_of_le_one_left hr norm_insetXY)
  simp only [slice_eq] at g
  simpa only [insetXY_apply, hor_put, put_2, map_add, map_neg,
    add_neg_cancel_left] using g

private lemma norm_diff (hd : 0 ≤ d) : ‖vertScale d - vertScale 0‖ ≤ d := by
  refine ContinuousLinearMap.opNorm_le_bound _ hd (fun x => ?_)
  rw [sub_apply, vertScale_apply, vertScale_apply, ← put_sub,
      sub_self, zero_mul, sub_zero]
  apply (norm_put_le ..).trans
  rw [norm_zero, zero_add, abs_mul, abs_of_nonneg hd]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x 2) hd

private lemma mixed_diff (hf : JetBoundOn (k + 1) 1 1 f univ B)
    (hd : 0 ≤ d) (hd1 : d ≤ 1) (x : R3) :
    JetBoundAt k 1 1 (fun y => f (x + vertScale d y) - f (x + vertScale 0 y)) 0
      ((k + 1 : ℝ) * B * d) := by
  have hu (u : ℝ) (hu : |u| ≤ 1) : jetSeminorm k 1 1 (vertScale u) 0 ≤ 1 := by
    apply (jetSeminorm_clm _).trans
    rw [max_eq_right zero_le_one, one_mul]
    exact (norm_vertScale_le _).trans (max_le le_rfl hu)
  have hu₀ := hu 0 (by simp)
  have hud := hu d (by rwa [abs_of_nonneg hd])
  have diff : jetNorm k 1 1
    (vertScale d - vertScale 0 : Mat 3 3) 0 ≤ d := by
    rw [jetNorm_eq, map_zero, norm_zero, zero_add]
    apply (jetSeminorm_clm _).trans
    rw [max_eq_right zero_le_one, one_mul]
    exact norm_diff hd
  simpa only [max_self, Real.rpow_one, div_one] using
    JetBoundOn.comp_sub (g := fun y => f (x + y)) (A := B) (fun y _ => (hf _ trivial).shift)
      zero_lt_one (vertScale 0).contDiff.contDiffAt (vertScale d).contDiff.contDiffAt
      hu₀ hud diff

lemma of_horiz (hh : ∀ z j, JetBoundOn j σ r (fun X => f (put X z)) univ A)
    (hm : JetBoundOn (k + 1) 1 1 f univ B)
    (hd : 0 ≤ d) (hd1 : d ≤ 1) (hσ : 1 ≤ σ) (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    Cap k d σ r f ((k + 1 : ℝ) * B * d + A) := by
  refine ⟨?_⟩
  intro δ j h x
  have hz : JetBoundAt j σ r (fun y => f (x + vertScale 0 y)) 0 A := by
    simp only [slice_eq]
    exact (hh (x 2) j _ trivial).pull hor (mul_le_of_le_one_left hr norm_hor_le_one)
  have hg := mixed_diff hm hd hd1 x
  rcases h with rfl | ⟨rfl, hj⟩
  · exact hz.weaken (le_add_of_nonneg_left hg.nonneg)
  · simpa only [sub_add_cancel] using (hg.mono hj hσ hr1).add hz

end Cap

/-! ## Differentiated profile -/

/-- Envelope formula for the derivative. -/
def twist (i : Fin 3) (f : Target) : Target :=
  fun a x => partialDeriv i (f a) x + Complex.I * ↑(a * (unitVec i : R3) 0) * f a x

lemma twist_zero {x : R3} {a : ℝ} {f : Target} (h : f a =ᶠ[𝓝 x] 0) (i : Fin 3) :
    twist i f a x = 0 := by
  rw [twist, h.self_of_nhds, (eventuallyEq_partialDeriv h i).self_of_nhds,
    partialDeriv_zero, Pi.zero_apply, mul_zero, add_zero]

open Complex

lemma pd_profile {f : Target} {Λ : Carriers}
    (hf : ∀ a ∈ Λ.base, Differentiable ℝ (f a)) (i : Fin 3) :
    partialDeriv i (profile Λ f) = profile Λ (twist i f) := by
  funext x
  let L := oscillator
  have hw a : HasFDerivAt (wave a) (wave a x • L a) x := (L a).hasFDerivAt.cexp
  have ht a ha := (hf a ha x).fun_mul (hw a).differentiableAt
  refine (partialDeriv_sum i (fun a ha => reCLM.differentiableAt.comp x (ht a ha))).trans ?_
  refine Finset.sum_congr rfl (fun a ha => (partialDeriv_clm i reCLM (ht a ha)).trans ?_)
  apply congrArg reCLM
  rw [partialDeriv_mul i (hf a ha x) (hw a).differentiableAt, twist, add_mul]
  have e : partialDeriv i (wave a) x = wave a x * L a
    (unitVec i) := by rw [partialDeriv, (hw a).fderiv]; rfl
  rw [e, mul_comm _ (L a _), ← mul_assoc, mul_comm (f a x)]
  rfl

lemma Cap.twist {k : ℕ} {d σ r a A P s : ℝ} {f : Target}
    (hf : Cap (k + 1) d σ r (f a) A) (ha : |a| ≤ P)
    (hd : d ≠ 0) (hr : 0 < r) (hσ : 1 ≤ σ) {i : Fin 3} (hi : i ≠ 2)
    (hs : s ≤ r / 2 ^ σ) (hs' : s ≤ r) :
    Cap k d σ s (twist i f a) (A / (r / 2 ^ σ) + P * A) := by
  have hterm : ‖I * ↑(a * (unitVec i : R3) 0)‖ ≤ P := by
    rw [norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    have hu := PiLp.norm_apply_le (unitVec i : R3) 0
    rw [norm_unitVec] at hu
    exact (mul_le_of_le_one_right (abs_nonneg _) hu).trans ha
  exact ((hf.pd hd hr hσ hi).shrink hs).add
    (((Cap.const _).weaken hterm).mul (hf.mono (Nat.le_succ _) hs' le_rfl))

end

/-!
## Local spectral budgets at launch

On one box we can represent a modulated envelope as a product:
* the rounded carrier wave at the matching spectral cost;
* a periodicized envelope (box cutoff, demodulation error wave) which
  retains the envelope budget including the probe discount.

`EvalAux.mixed` then puts this last factor into the spectral gauge. In a
silent room the nonzero carriers are not needed at all.
-/

section

open Set
open Spec hiding wave
open scoped FastVector Real

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {w : Weight} {d : ℝ} {q : ℕ} {A B : ℝ}

lemma vert_wave (a : ℝ) :
    (Vert w d q).Bounds (wave a) (2 * Real.exp (w.cost (a • unitVec 0))) := by
  induction q with
  | zero =>
    rw [vert_zero]
    exact fun _ => hor_line w a 0
  | succ q ih =>
    refine vert_succ.mpr ⟨ih, fun h => ((Vert w d q).zero.mono ih.nonneg).congr (fun x => ?_)⟩
    simp [vdiff, wave]

lemma rounded {a : ℝ} (hw : ∀ {k}, ‖perFreq 16 k - a • unitVec 0‖ ≤ 2 →
      Real.exp (w.cost (perFreq 16 k)) ≤ B) :
    ∃ c, |a - c| ≤ 1 ∧ Real.exp (w.cost (c • unitVec 0)) ≤ B := by
  let s := 2 * π / 16
  let n := round (a / s)
  let c : ℝ := s * n
  have hs : 0 < s := by unfold s; positivity
  have h : |a - c| ≤ 1 := by
    calc
      _ = s * |a / s - n| := by
        rw [← abs_of_pos hs, ← abs_mul, abs_of_pos hs, mul_sub, mul_div_cancel₀ _ hs.ne']
      _ ≤ s * (1 / 2) := mul_le_mul_of_nonneg_left (abs_sub_round _) hs.le
      _ ≤ 1 := by unfold s; pay [Real.pi_le_four]
  let k (i : Fin 2) := if i = 0 then n else 0
  have hk : perFreq 16 k = c • unitVec 0 := by
    ext i
    by_cases hi : i = 0
    · simp [perFreq, perShift, k, hi, c, s]
    · simp [perFreq, perShift, k, hi]
  refine ⟨_, h, ?_⟩
  rw [← hk]
  apply hw
  rw [hk, ← sub_smul, norm_smul, norm_unitVec, mul_one, Real.norm_eq_abs, abs_sub_comm]
  exact h.trans (by norm_num)

/-- Local spectral representation on a box. -/
def Proxy (w : Weight) (d : ℝ) (q : ℕ) (y : R3) (f : R3 → E) (A : ℝ) : Prop :=
  ∃ v : R3 → E, ContDiff ℝ q v ∧ EqOn v f (box y 1 4) ∧ (Vert w d q).Bounds v A

variable {y : R3}

namespace Proxy

variable {f g : R3 → E}

lemma zero : Proxy w d q y (fun _ => (0 : E)) 0 :=
  ⟨_, contDiff_const, fun _ _ => rfl, (Vert w d q).zero⟩

lemma weaken (hf : Proxy w d q y f A) (h : A ≤ B) : Proxy w d q y f B := by
  obtain ⟨v, hc, he, hv⟩ := hf
  exact ⟨v, hc, he, hv.mono h⟩

lemma congr (hf : Proxy w d q y f A) (h : EqOn f g (box y 1 4)) : Proxy w d q y g A := by
  obtain ⟨v, hc, he, hv⟩ := hf
  exact ⟨v, hc, he.trans h, hv⟩

lemma add (hf : Proxy w d q y f A) (hg : Proxy w d q y g B) :
    Proxy w d q y (fun x => f x + g x) (A + B) := by
  obtain ⟨u, hc, he, hu⟩ := hf
  obtain ⟨v, kc, ke, hv⟩ := hg
  exact ⟨_, hc.add kc, fun x hx => congrArg₂ _ (he hx) (ke hx), hu.add hv⟩

lemma sum {ι : Type} {s : Finset ι} {f : ι → R3 → E} {A : ι → ℝ}
    (hf : ∀ i ∈ s, Proxy w d q y (f i) (A i)) :
    Proxy w d q y (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, A i) := by
  simpa only [← Finset.sum_apply] using sum_induction₂ (Proxy w d q y) zero add hf

lemma map {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hf : Proxy w d q y f A) (L : E →L[ℝ] F) :
    Proxy w d q y (fun x => L (f x)) (‖L‖ * A) := by
  obtain ⟨u, hc, he, hu⟩ := hf
  exact ⟨_, L.contDiff.comp hc, fun x hx => congrArg L (he hx), hu.map L⟩

lemma mul {f g : R3 → ℂ} (hf : Proxy w d q y f A) (hg : Proxy w d q y g B) :
    Proxy w d q y (fun x => f x * g x) (2 ^ (q + 1) * A * B) := by
  obtain ⟨u, hc, he, hu⟩ := hf
  obtain ⟨v, kc, ke, hv⟩ := hg
  refine ⟨_, hc.mul kc, fun x hx => congrArg₂ (· * ·) (he hx) (ke hx), ?_⟩
  rw [← vert_loss (w := w) (d := d)]
  exact hu.bilin_one hv _ (ContinuousLinearMap.opNorm_mul_le ℝ ℂ)

lemma remod {f : R3 → ℂ} {a c : ℝ}
    (hf : Proxy w d q y (fun x => f x * wave (a - c) x) A)
    (hw : Real.exp (w.cost (c • unitVec 0)) ≤ B) :
    Proxy w d q y (fun x => (f x * wave a x).re) (2 ^ (q + 1) * A * (2 * B)) := by
  have waveCost : Proxy w d q y (wave c) (2 * B) :=
    ⟨_, wave_smooth _, fun _ _ => rfl, (vert_wave c).mono (by gcongr)⟩
  refine (((hf.mul waveCost).map Complex.reCLM).congr (fun x _ => ?_)).weaken (by simp)
  rw [mul_assoc, wave, wave, ← Complex.exp_add, ← mul_add, ← Complex.ofReal_add,
    ← add_mul, sub_add_cancel]
  rfl

end Proxy

lemma wrap_cap {k : ℕ} {σ r : ℝ} {f : R3 → E}
    (hf : Cap k d σ r f A) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (hσ : 2 ≤ σ) (hr : r ≤ 1 / 8192) (y : R3) :
    ∃ v, EqOn v f (box y 1 4) ∧ HPer 16 v ∧ Cap k d σ r v (36 * A) := by
  let g := fun x => bcut y 1 4 5 x • f x
  refine ⟨_, fun x hx => ?_, (hPer_represent y).post g, ⟨?_⟩⟩
  · unfold g
    rw [represent_eq hx (by norm_num : (4 : ℝ) < 8), bcut_one (by norm_num) hx, one_smul]
  intro δ j hj x
  have hδ : 0 ≤ δ ∧ δ ≤ 1 := by
    rcases hj with rfl | ⟨rfl, _⟩
    · simp
    · exact ⟨hd, hd1⟩
  have hg (z : R3) : JetBoundAt j σ r (fun h => g (z + vertScale δ h)) 0 (36 * A) := by
    refine JetBoundAt.smul ?_ (hf.jet hj z)
    exact (jet_bcut (by norm_num) (by norm_num) hδ.1 hδ.2 _).mono le_rfl hσ
      (hr.trans (by norm_num))
  refine jet_represent (B := 1) (by norm_num : (5 : ℝ) < 8)
    (fun z hz => ?_) (hg x).nonneg (fun z _ => hg z) x
  unfold g
  rw [bcut_zero (by norm_num) (by norm_num) hz, zero_smul]

end

/-!
## Paying the postage

Output in `Delivery`: profile and letter controlled in finite scaled
jets, and letter also admits a spectral proxy. Only fixed-power
separations are needed here; `postage` has a uniform power
C for all the requirements.
-/

open Spec hiding wave

structure Delivery (q : ℕ) (κ A K M d : ℝ) (Λ : Carriers) (f : Target) : Prop where
  profile : DJetOn (q + 1) d (profile Λ f) univ M
  letter : DJetOn (q + 1) d (letter (VortexLayer.profile Λ f)) univ M
  proxy {w : Weight} (cap : w.cap ≤ K) (allow : Allows w (κ ^ (0.984 : ℝ)))
      (y : R3) (cost : ∀ a ∈ Λ.base,
        (∀ j, ‖perFreq 16 j - a • unitVec 0‖ ≤ 2 →
          Real.exp (w.cost (perFreq 16 j)) ≤ M ^ (0.1 : ℝ) * A ^ (Λ.probe a).natAbs) ∨
        ∀ x ∈ box y 1 4, f a =ᶠ[𝓝 x] 0) :
    Proxy w d q y (VortexLayer.letter (VortexLayer.profile Λ f)) M

private def price (Λ : Carriers) (A a : ℝ) := A ^ (Λ.probe a).natAbs

private def Discount (q : ℕ) (σ κ P A d : ℝ) (Λ : Carriers) (f : Target) : Prop :=
  ∀ a ∈ Λ.base, Cap (q + 1) d σ (κ ^ (0.981 : ℝ))⁻¹ (f a) (P ^ 4 / price Λ A a)

def ink (i : Fin 3) : ℝ →L[ℝ] R3 :=
  ContinuousLinearMap.toSpanSingleton ℝ (unitVec i)

lemma ink_norm (i : Fin 3) : ‖ink i‖ = 1 := by simp [ink]

lemma letter_def (u : R3 → ℝ) :
    letter u = fun x => ink 0 (partialDeriv 1 u x) + (-ink 1) (partialDeriv 0 u x) + ink 2 (u x) := by
  funext x
  ext i
  fin_cases i <;> simp [letter, ink, unitVec_apply]

variable {q l : ℕ} {σ κ P A K M d mixed : ℝ} {Λ : Carriers} {f : Target}

/-- Simple scale hierarchy, grouped to aid the budget arithmetic. -/
private abbrev Ordered (K κ P M : ℝ) : Prop :=
  2 ≤ K ∧ 0 < κ ∧ K ≤ κ ^ (0.0001 : ℝ) ∧ κ ≤ P ∧ 0 < M ∧ P ≤ M ^ (0.001 : ℝ)

private lemma discount (hσ : 2 ≤ σ) (ord : Ordered K κ P M) (wa : 1 ≤ A)
    (deg : (↑(q + 1 + 1 : ℕ) : ℝ) + 1 ≤ K)
    (half : 2 ^ σ ≤ K)
    (hc : CarrierOK Λ κ P l) (hf : f.Bounds Λ σ κ P A (q + 3) mixed)
    (hd : 0 < d) (hm : 1 ≤ mixed) (hs : d * mixed * A ≤ 1) :
    Discount q σ κ P A d Λ f ∧
      ∀ i : Fin 3, i ≠ 2 → Discount q σ κ P A d Λ (twist i f) := by
  unfold Ordered at ord
  have pos : 0 < (2 : ℝ) ^ σ := by positivity
  have hs' : 1 ≤ σ := by pay [hσ]
  have one a : 1 ≤ price Λ A a := one_le_pow₀ wa
  have env a (ha : a ∈ Λ.base) :
      Cap (q + 1 + 1) d σ (κ ^ (-0.98051 : ℝ)) (f a) (P ^ 2 / price Λ A a) := by
    have hp : price Λ A a ≤ A := calc
      _ ≤ A ^ 1 := pow_le_pow_right₀ wa
        (by rw [← Int.ofNat_le, Int.natCast_natAbs]; exact hc.probe_base ha)
      _ = _ := pow_one _
    exact (Cap.of_horiz (k := q + 1 + 1) (A := P / price Λ A a) (hf.horiz a ha) (hf.mixed a ha)
      hd.le (by pay [hd, hm, wa, hs]) hs' (by pay [ord])
      (by pay [ord])).weaken (by pay [deg, wa, hd, hm, hs, hp, one a, ord])
  exact ⟨fun a ha => (env a ha).mono (Nat.le_succ _) (by pay [ord]) (by pay [ord, one a]),
    fun i hi a ha => ((env a ha).twist (hc.freq a ha) hd.ne' (by pay [ord]) hs' hi
      (by pay [ord, half, pos]) (by pay [ord])).weaken (by pay [ord, one a, half, pos])⟩

private lemma raise {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {r : ℝ} {g : R3 → E} (ord : Ordered K κ P M)
    (power : (P ^ 2) ^ k ≤ M ^ (0.1 : ℝ))
    (deg : ((k : ℝ) + 1) ^ |σ| ≤ K) (hr : P⁻¹ ≤ r)
    (hg : Cap k d σ r g A) :
    DJetOn k d g univ (M ^ (0.1 : ℝ) * A) := by
  unfold Ordered at ord
  have : 0 < ((k : ℝ) + 1) ^ |σ| := by positivity
  exact (hg.toDJet (R := P ^ 2) (by pay [ord]) (by pay [ord, hr, deg, this])).weaken
    (mul_le_mul_of_nonneg_right power (hg.jet (j := 0) (.inl rfl) 0).nonneg)

/-- Two ways to use a capped envelope. -/
private structure Wrapped (q : ℕ) (σ K κ P M d : ℝ) : Prop where
  globalJet {g : R3 → ℝ} {B : ℝ} (hg : Cap (q + 1) d σ P⁻¹ g B) :
    DJetOn (q + 1) d g univ (M ^ (0.1 : ℝ) * B)
  localSpec {w : Weight} (cap : w.cap ≤ K) (allow : Allows w (κ ^ (0.984 : ℝ)))
      {g : R3 → ℂ} {B : ℝ} (hg : Cap (q + 1) d σ (κ ^ (0.981 : ℝ))⁻¹ g B) (y : R3) :
    Proxy w d q y g (M ^ (0.5 : ℝ) * B)

private lemma wrap {C : ℕ} (crit : EvalAux.MixedCriterion σ q C) (hσ : 2 ≤ σ)
    (ord : Ordered K κ P M) (deg : ((↑(q + 1 : ℕ) : ℝ) + 1) ^ |σ| ≤ K)
    (power : (P ^ 2) ^ max (q + 1) C ≤ M ^ (0.1 : ℝ))
    (band : K ^ C ≤ κ ^ (0.0001 : ℝ))
    (hd : 0 < d) (hd1 : d ≤ 1) : Wrapped q σ K κ P M d := by
  have o := ord
  unfold Ordered at o
  have one : 1 ≤ P ^ 2 := by pay [o]
  have pk := (pow_le_pow_right₀ one (le_max_left ..)).trans power
  have mult : (K * κ ^ (0.981 : ℝ)) ^ C ≤ M ^ (0.1 : ℝ) :=
    (pow_le_pow_left₀ (by pay [o]) (by pay [o]) C).trans
      ((pow_le_pow_right₀ one (le_max_right ..)).trans power)
  refine ⟨raise ord pk deg le_rfl, ?_⟩
  intro w cap allow g B hg y
  have hB := (hg.jet (j := 0) (.inl rfl) 0).nonneg
  obtain ⟨v, he, per, hv⟩ := wrap_cap hg hd.le hd1 hσ (by pay [o]) y
  refine ⟨v, (hv.regular hd.ne').of_le (by simp), he, ?_⟩
  refine (crit.mixed (R := κ ^ (0.981 : ℝ)) (A := M ^ (0.3 : ℝ) * B) o.1
    (by pay [o]) hd cap (allow.mono (by pay [o, band])) per ?_ ?_).mono ?_
  · exact fun z => (hv.horiz (by pay [o]) _ z).weaken (by pay [o, hB])
  · exact fun _ _ => (jet_vertical hd (raise ord pk deg (by pay [o]) hv _ trivial)).weaken
      (by pay [o, hB])
  · pay [mult, hB, o]

private lemma deliver (b : Wrapped q σ K κ P M d) (ord : Ordered K κ P M)
    (wa : 1 ≤ A) (hd : |d| ≤ 1) (hc : CarrierOK Λ κ P l) (hl : 1 ≤ l)
    (diff : ∀ a ∈ Λ.base, Differentiable ℝ (f a))
    (loss : (2 : ℝ) ^ (q + 1) ≤ K)
    (df : Discount q σ κ P A d Λ f)
    (dt : ∀ i : Fin 3, i ≠ 2 → Discount q σ κ P A d Λ (twist i f)) :
    Delivery q κ A K M d Λ f := by
  unfold Ordered at ord
  have card : (Λ.base.card : ℝ) ≤ P :=
    (Nat.cast_le.mpr (Finset.card_le_card (hc.base_sub hl))).trans hc.card
  have one a : 1 ≤ price Λ A a := one_le_pow₀ wa
  have d0 := dt 0 (by decide)
  have d1 := dt 1 (by decide)

  -- First use: wave modulation then global jet.
  have jet {u} (hu : Discount q σ κ P A d Λ u) :
      DJetOn (q + 1) d (profile Λ u) univ (M ^ (0.2 : ℝ)) := by
    refine (b.globalJet (Cap.sum (A := fun _ => P ^ 5) ?_)).weaken ?_
    · intro a ha
      exact (((hu a ha).shrink (by pay [ord])).mul
        (Cap.wave (by pay [ord]) (by pay [ord, hc.freq a ha]) hd)).re.weaken
          (by pay [ord, one a])
    · rw [Finset.sum_const, nsmul_eq_mul]
      pay [card, ord]
  refine ⟨(jet df).weaken (by pay [ord]), ?_, ?_⟩
  · rw [letter_def, pd_profile diff, pd_profile diff]
    exact ((((jet d1).map _).add ((jet d0).map _)).add ((jet df).map _)).weaken
      (by simp only [norm_neg, ink_norm]; pay [ord])

  -- Second use: residual modulation, spectrum, then full modulation.
  intro w cap allow y cost
  have px {u} (hu : Discount q σ κ P A d Λ u)
      (zero : ∀ {a x}, f a =ᶠ[𝓝 x] 0 → u a x = 0) :
      Proxy w d q y (profile Λ u) (M ^ (0.9 : ℝ)) := by
    refine (Proxy.sum (A := fun _ => M ^ (0.8 : ℝ)) ?_).weaken ?_
    · intro a ha
      rcases cost a ha with hw | hz
      · obtain ⟨c, hdiff, he⟩ := rounded (fun {_} => hw _)
        have env := b.localSpec cap allow ((hu a ha).mul
          (Cap.wave (a := a - c) (by pay [ord]) (by pay [ord, hdiff]) hd)) y
        change _ ≤ _ * price Λ A a at he
        exact (env.remod he).weaken (by pay [ord, loss, one a])
      · exact (Proxy.zero.weaken (by pay [ord])).congr (fun x hx => by simp [zero (hz _ hx)])
    · rw [Finset.sum_const, nsmul_eq_mul]
      pay [card, ord]
  rw [letter_def, pd_profile diff, pd_profile diff]
  exact ((((px d1 (fun h => twist_zero h _)).map _).add
    ((px d0 (fun h => twist_zero h _)).map _)).add
      ((px df (fun h => h.self_of_nhds)).map _)).weaken
        (by simp only [norm_neg, ink_norm]; pay [ord])

def Postal (q : ℕ) (σ K κ P A M : ℝ) : Prop :=
  ∀ {Λ l}, CarrierOK Λ κ P l → 1 ≤ l → ∀ {f : Target} {d mixed : ℝ},
    f.Bounds Λ σ κ P A (q + 3) mixed →
    0 < d → 1 ≤ mixed → d * mixed * A ≤ 1 →
      Delivery q κ A K M d Λ f

/-- Uniform bound for modulated envelopes. For fixed q and σ, take K
sufficiently large and impose two fixed-power separations:
K ≪ κ ≤ P ≪ M (A needn't enter this hierarchy). -/
theorem postage (q : ℕ) {σ : ℝ} (hσ : 2 ≤ σ) :
    ∃ C : ℕ, ∀ᶠ K : ℝ in atTop, ∀ {κ P A M : ℝ},
      0 < κ → κ ≤ P → 1 ≤ A → 0 < M →
      K ^ C ≤ κ ^ (0.0001 : ℝ) →
      (P ^ 2) ^ C ≤ M ^ (0.001 : ℝ) →
      Postal q σ K κ P A M := by
  obtain ⟨c, crit⟩ := EvalAux.mixed σ q
  refine ⟨max (q + 1) c, ?_⟩
  let big (r : ℝ) := eventually_ge_atTop r
  filter_upwards [big 2, big (↑(q + 1 + 1 : ℕ) + 1),
    big (2 ^ σ),
    big ((↑(q + 1 : ℕ) + 1) ^ |σ|), big (2 ^ (q + 1))]
    with K two deg half order loss κ P A M hκ kp wa m band power Λ l hc hl f d mixed hf hd hm hs
  have ge : 1 ≤ max (q + 1) c := le_trans (Nat.succ_pos q) (le_max_left ..)
  have one : 1 ≤ K := by pay [two]
  have kk := (pow_le_pow_right₀ one ge).trans band
  rw [pow_one] at kk
  have lo := (pow_le_pow_right₀ (by pay [one, kk, hκ, kp]) ge).trans power
  have ord : Ordered K κ P M := ⟨two, hκ, kk, kp, m, by pay [one, kk, hκ, kp, m, lo]⟩
  have mono : M ^ (0.001 : ℝ) ≤ M ^ (0.1 : ℝ) := by unfold Ordered at ord; pay [ord]
  have hd1 : d ≤ 1 := by pay [hd, hm, wa, hs]
  have b := wrap crit hσ ord order (power.trans mono)
    ((pow_le_pow_right₀ one (le_max_right ..)).trans band) hd hd1
  obtain ⟨df, dt⟩ := discount hσ ord wa deg half hc hf hd hm hs
  exact deliver b ord wa (by rwa [abs_of_pos hd]) hc hl
    (fun a ha => (hf.mixed a ha).contDiff.differentiable (by simp)) loss df dt

end Envelope
end VorticityPreparation.VortexLayer

end

end OAI.MathematicalPhysics.NavierStokes
