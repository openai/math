module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Trace
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Stable
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Calculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integration from Scri infinity

We will need pair bounds on the asymptotics of the past Scri trace.
Use `y = 1/v` (`v + 4A` in the chest's time coordinate). Instead of
estimates with weights or Taylor conditions at infinity, factor
out powers explicitly and bound the remaining coefficients, including
through y=0.

Here we set up a primitive in terms of these coefficients, and compute
the shear under a news tail hypothesis. The last lemma is also used in
matching charges.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial

set_option autoImplicit false

@[expose] public section
noncomputable section

open AP AP.Scri SmoothBranching.Ultra Filter Set
open scoped Topology ComplexConjugate ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

namespace Attach

def punctured : Set Q := {q | q ≠ 0}
def blue : Set Sky := Ici 0 ×ˢ punctured
def blueTail : Set Sky := Icc 0 1 ×ˢ punctured

/-- For primitives of `y^n * f`, integrating from zero and dividing by
`y^(n+1)`. -/
def avg (n : ℕ) (f : Beam) (p : Sky) : ℂ :=
  ∫ t in (0 : ℝ)..1, (t : ℂ) ^ n * f (t * p.1, p.2)

/-- Integral from 0 up to the cut `y = A⁻¹`. -/
def atCut (A : ℝ) (n : ℕ) (f : Beam) (q : Q) : ℂ :=
  ((A⁻¹ : ℝ) : ℂ) ^ (n + 1) * avg n f (A⁻¹, q)

def time (A y : ℝ) : ℝ := y⁻¹ + 4 * A

variable {A y : ℝ} {q : Q} {f : ℝ → ℂ}

theorem time_cut : time A A⁻¹ = 5 * A := by rw [time, inv_inv]; ring

theorem time_wide (ha : 3 ≤ A) (hy : 0 < y) : 1 ≤ time A y := by
  rw [time]
  linarith [inv_pos.mpr hy]

theorem pull_deriv {b : ℂ} (hy : 0 < y) (hd : HasDerivAt f b (time A y)) :
    HasDerivAt (fun z => f (time A z)) (-((y : ℂ) ^ 2)⁻¹ * b) y := by
  refine (hd.scomp y (h := time A) ((hasDerivAt_inv hy.ne').add_const (4 * A))).congr_deriv ?_
  rw [Complex.real_smul]
  push_cast
  ring

/-- Integrate in advanced time, with constant limiting slope `b`. -/
theorem primitive {n : ℕ} {g : Beam} {b : ℂ}
    (hc : ∀ z : ℝ, 0 ≤ z → ContinuousAt g (z, q))
    (hd : ∀ z : ℝ, 0 < z → HasDerivAt f (b - (z : ℂ) ^ (n + 2) * g (z, q)) (time A z))
    (hA : 0 < A) (hy : 0 < y) :
    f (time A y) = f (5 * A) - atCut A n g q + (y : ℂ) ^ (n + 1) * avg n g (y, q)
      + (((y⁻¹ : ℝ) : ℂ) - A) * b := by
  have ha := inv_pos.mpr hA
  have hd (z : ℝ) (hz : 0 < z) :
      HasDerivAt (fun t => f (time A t) - ((t⁻¹ : ℝ) : ℂ) * b) ((z : ℂ) ^ n * g (z, q)) z := by
    refine ((pull_deriv hz (hd z hz)).sub
      ((hasDerivAt_inv hz.ne').ofReal_comp.mul_const b)).congr_deriv ?_
    push_cast
    rw [mul_sub, pow_add]
    have : (z : ℂ) ≠ 0 := by exact_mod_cast hz.ne'
    field_simp
    ring
  let G (z : ℝ) := (z : ℂ) ^ n * g (z, q)
  have eq {z : ℝ} (hz : 0 < z) :
      (z : ℂ) ^ (n + 1) * avg n g (z, q) = ∫ t in (0 : ℝ)..z, G t := by
    have e := intervalIntegral.integral_comp_mul_right (a := 0) (b := 1) G hz.ne'
    rw [zero_mul, one_mul] at e
    rw [← smul_inv_smul₀ hz.ne' (∫ t in (0 : ℝ)..z, G t), ← e,
      Complex.real_smul, avg, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    dsimp only [G]
    rw [Complex.ofReal_mul, mul_pow]
    ring
  rw [atCut, eq ha, eq hy]
  have hi {x z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) :
      IntervalIntegrable G MeasureTheory.volume x z :=
    ContinuousOn.intervalIntegrable fun t ht =>
      ((Complex.continuous_ofReal.pow n).continuousAt.mul
        ((hc t ((le_min hx hz).trans ht.1)).comp (f := fun t => (t, q))
          (continuousAt_id.prodMk continuousAt_const))).continuousWithinAt
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi le_rfl ha.le) (hi ha.le hy.le),
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hd t ((lt_min ha hy).trans_le ht.1)) (hi ha.le hy.le)]
  rw [time_cut, inv_inv, sub_mul]
  abel

theorem limit_pull {g : ℝ → ℂ} {G : Beam} (A : ℝ)
    (hc : ContinuousAt G (0, q)) (he : ∀ y, 0 < y → g (time A y) = G (y, q)) :
    Tendsto g atTop (𝓝 (G (0, q))) := by
  have hy : Tendsto (fun v => (v + -(4 * A))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_id)
  refine (hc.tendsto.comp (hy.prodMk_nhds tendsto_const_nhds)).congr' ?_
  filter_upwards [eventually_gt_atTop (4 * A)] with v hv
  rw [Function.comp_apply, ← sub_eq_add_neg, ← he _ (inv_pos.mpr (sub_pos.mpr hv)), time,
    inv_inv, sub_add_cancel]

end Attach

/-! ### Stability rules -/

namespace Stable
open Attach

variable {d α : Hy ℝ} {k : ℕ}
  {f g : Hy (Bool → Beam)} {s : Set Sky}

protected theorem cconj (hf : Stable d k α s f) :
    Stable d k α s (fun i p => conj (f i p)) :=
  hf.map Complex.conjCLE.toContinuousLinearMap

theorem cd_std {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set E} {f : E → F} (hf : Stable d k α s (fun _ => f))
    {p : E} (hp : p ∈ s) : ContDiffAt ℝ ∞ f p := by
  obtain ⟨_, h⟩ := hf.cd.exists
  exact h false p hp

protected theorem dvS (hf : Stable d (k + 1) α s f) :
    Stable d k α s (fun i => dvS (f i)) := by
  apply (hf.fderiv.apply_smooth (fun _ => (1, 0)) (fun _ _ => contDiffAt_const)).congr
  filter_upwards [hf.diff] with _ h i p hp
  exact (h i p hp).mono fun _ => dvS_eq

theorem mul_const_left (hf : Stable d k α s f) (z : ℂ) :
    Stable d k α s (fun i p => z * f i p) :=
  hf.mul_smooth _ (fun _ _ => contDiffAt_const)

private theorem div_const (hf : Stable d k α s f) (z : ℂ) :
    Stable d k α s (fun i p => f i p / z) := by
  simp_rw [div_eq_inv_mul]
  exact hf.mul_const_left z⁻¹

private theorem angle' (hf : Stable d (k + 1) α s f) :
    Stable d k α s (fun i p => Complex.I *
      _root_.fderiv ℝ (fun q => f i (p.1, q)) p.2 (Complex.I • horiz p.2)) :=
  (hf.partialRight (contDiff_horiz.const_smul Complex.I)).mul_const_left Complex.I

protected theorem dz (hf : Stable d (k + 1) α s f) :
    Stable d k α s (fun i => dz (f i)) :=
  ((hf.partialRight contDiff_horiz).sub hf.angle').div_const (Real.sqrt 2)

protected theorem dzBar (hf : Stable d (k + 1) α s f) :
    Stable d k α s (fun i => dzBar (f i)) :=
  ((hf.partialRight contDiff_horiz).add hf.angle').div_const (Real.sqrt 2)

theorem mul_bound (hf : Stable d k α s f) (hg : Stable d k α s g)
    (hα : α ≲ 1) :
    Stable d k α s (fun i p => f i p * g i p) := by
  simpa only [mul_one] using hf.mul (hg.mono hα)

theorem times (hf : Stable d k α s f) :
    Stable d k α s (fun i p => p.1 * f i p) :=
  hf.mul_smooth _ (fun _ _ => (Complex.ofRealCLM.contDiff.comp contDiff_fst).contDiffAt)

protected theorem avg (hf : Stable d k α blue f) (n : ℕ) :
    Stable d k α blue (fun i => avg n (f i)) :=
  ((hf.precomp (fun p : Sky × ℝ => (p.2 * p.1.1, p.1.2))
    (fun _ _ => (contDiffAt_snd.mul contDiffAt_fst.fst).prodMk contDiffAt_fst.snd)
    (fun _ hp => ⟨mul_nonneg hp.2.1 hp.1.1, hp.1.2⟩)).mul_smooth _
      (fun _ _ => ((Complex.ofRealCLM.contDiff.comp contDiff_snd).pow n).contDiffAt)
  ).intervalIntegral

theorem sky {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Hy (Bool → Q → F)}
    (hf : Stable d k α punctured f) :
    Stable d k α blue (fun i p => f i p.2) :=
  hf.precomp Prod.snd (fun _ _ => contDiffAt_snd) (fun _ hp => hp.2)

protected theorem atCut {A : ℝ} (hf : Stable d k α blue f) (hA : 0 < A) (n : ℕ) :
    Stable d k α punctured (fun i => atCut A n (f i)) :=
  ((hf.avg n).mul_const_left _).precomp (fun q => (A⁻¹, q))
    (fun _ _ => contDiffAt_const.prodMk contDiffAt_id)
    (fun _ hq => ⟨(inv_pos.mpr hA).le, hq⟩)

end Stable

namespace Attach

/-! ### Shear -/

section
variable (A : ℝ) (S : Beam)

/-- The news is `y^3 * wind`. -/
def wind (p : Sky) : ℂ :=
  let y := p.1
  ((y ^ 5 / (1 + 4 * A * y) ^ 8 : ℝ) : ℂ) * tail S (y / (1 + 4 * A * y), p.2)

/-- Shear remainder (after extracting y²). -/
def sw : Beam := avg 1 (-wind A S)

def finalS (q : Q) : ℂ :=
  S (5 * A, q) - atCut A 1 (-wind A S) q

def smoothS (p : Sky) : ℂ :=
  finalS A S p.2 + (p.1 : ℂ) ^ 2 * sw A S p

end

variable {A : ℝ}

/-- Pair control of the shear at the cut and of the news tail. -/
structure Store (A : ℝ) (d : Hy ℝ) (k : ℕ) (α : Hy ℝ) (S : Hy (Bool → Beam)) : Prop where
  large : 3 ≤ A
  tail : Stable d k α blueTail (fun i => tail (S i))
  shear : Stable d k α punctured (fun i q => (S i) (5 * A, q))

namespace Store

variable {d α : Hy ℝ} {k : ℕ} {S : Hy (Bool → Beam)} (h : Store A d k α S)
include h

theorem pos : 0 < A := lt_of_lt_of_le (by norm_num) h.large

protected theorem wind : Stable d k α blue (fun i => wind A (S i)) := by
  have hp {p : Sky} (h' : p ∈ blue) : 0 < 1 + 4 * A * p.1 :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (by have := h.pos; positivity) h'.1)
  have hc : ContDiff ℝ ∞ (fun p : Sky => 1 + 4 * A * p.1) := by fun_prop
  refine (h.tail.precomp (fun p => (p.1 / (1 + 4 * A * p.1), p.2))
    (fun _ h => (contDiffAt_fst.div hc.contDiffAt (hp h).ne').prodMk contDiffAt_snd)
    ?_).mul_smooth (fun p => Complex.ofReal _) ?_
  · intro p hp'
    refine ⟨⟨div_nonneg hp'.1 (hp hp').le, (div_le_one (hp hp')).mpr ?_⟩, hp'.2⟩
    exact le_add_of_nonneg_of_le zero_le_one (le_mul_of_one_le_left hp'.1 (by linarith [h.large]))
  · intro p h
    apply Complex.ofRealCLM.contDiff.contDiffAt.comp p
    change ContDiffAt ℝ ∞ (fun p : Sky => p.1 ^ 5 / (1 + 4 * A * p.1) ^ 8) p
    fun_prop (disch := exact pow_ne_zero _ (hp h).ne')

protected theorem sw : Stable d k α blue (fun i => sw A (S i)) :=
  h.wind.neg.avg 1

protected theorem finalS : Stable d k α punctured (fun i => finalS A (S i)) :=
  h.shear.sub (h.wind.neg.atCut h.pos 1)

protected theorem smoothS : Stable d k α blue (fun i => smoothS A (S i)) :=
  h.finalS.sky.add (h.sw.mul_smooth _ (fun _ _ =>
    ((Complex.ofRealCLM.contDiff.comp contDiff_fst).pow 2).contDiffAt))

end Store

variable {S : Beam} {q : Q} {y : ℝ}

theorem wind_eq (ha : 3 ≤ A) (hy : 0 < y) :
    dvS S (time A y, q) = (y : ℂ) ^ 3 * wind A S (y, q) := by
  have hp : 0 < 1 + 4 * A * y := by have : 0 < A := (by linarith); positivity
  have e : (y / (1 + 4 * A * y))⁻¹ = time A y := by rw [time, inv_div]; field_simp
  rw [wind, tail, ite_eq_left (div_pos hy hp), e]
  generalize 1 + 4 * A * y = d at *
  push_cast
  have yh : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have dh : (d : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  field_simp

section

variable {k : ℕ} (h : Store A 1 k 1 (fun _ => S))
  (hs : ∀ v ≥ 1, ∀ q : Q, q ≠ 0 → ContDiffAt ℝ ∞ S (v, q))
include h hs

theorem Store.eq (hy : 0 < y) (hq : q ≠ 0) : S (time A y, q) = smoothS A S (y, q) := by
  have e := primitive (n := 1) (f := fun v => S (v, q)) (g := -wind A S) (q := q) (b := 0)
    (fun z hz => (h.wind.cd_std (p := (z, q)) ⟨hz, hq⟩).continuousAt.neg)
    ?_ h.pos hy
  · rw [mul_zero, add_zero] at e
    exact e
  · intro z hz
    rw [Pi.neg_apply, mul_neg, zero_sub, neg_neg, ← wind_eq h.large hz]
    exact hd_dvS ((hs _ (time_wide h.large hz) q hq).differentiableAt (by decide))

theorem Store.tendsto (hq : q ≠ 0) :
    Tendsto (fun v => S (v, q)) atTop (𝓝 (smoothS A S (0, q))) :=
  limit_pull A (h.smoothS.cd_std (p := (0, q)) ⟨le_refl (0 : ℝ), hq⟩).continuousAt
    (fun _ hy => h.eq hs hy hq)

end

theorem eth_eth_congr {f g : Q → ℂ} (h : f =ᶠ[𝓝 q] g) : eth (eth f) q = eth (eth g) q :=
  eth_congr (h.eventuallyEq_nhds.mono fun _ => eth_congr)

theorem pass_tail {f : Q → ℂ}
    (hs : ∀ v ≥ 1, ∀ q : Q, q ≠ 0 → ContDiffAt ℝ ∞ S (v, q))
    (ht : ∀ v ∈ Icc 0 1, ∀ q : Q, q ≠ 0 → ContDiffAt ℝ ∞ (tail S) (v, q))
    (hf : ∀ q : Q, q ≠ 0 → Tendsto (fun v => S (v, q)) atTop (𝓝 (f q)))
    (hq : q ≠ 0) :
    Tendsto (fun v => dot level S (v, q)) atTop (𝓝 0) ∧
    Tendsto (fun v => dz (dz S) (v, q)) atTop (𝓝 (eth (eth f) q)) := by
  have h : Store 3 1 2 1 (fun _ => S) :=
    ⟨le_rfl, .of_smooth (fun _ h => ht _ h.1 _ h.2), .of_smooth fun q hq =>
      (hs _ (by norm_num) q hq).comp q (contDiffAt_const.prodMk contDiffAt_id)⟩
  have h₀ : ((0 : ℝ), q) ∈ blue := ⟨le_refl (0 : ℝ), hq⟩
  constructor
  · simpa using limit_pull (G := fun p => (p.1 : ℂ) ^ 3 * wind 3 S p)
      (g := fun v => dot level S (v, q)) 3
      (((continuousAt_fst.ofReal).pow 3).mul (h.wind.cd_std h₀).continuousAt)
      (fun y hy => by rw [dot_level, wind_eq le_rfl hy])
  · rw [eth_eth_congr (g := fun r => smoothS 3 S (0, r)) ((eventually_ne_nhds hq).mono
      fun r hr => tendsto_nhds_unique (hf r hr) (h.tendsto hs hr))]
    exact limit_pull 3 (h.smoothS.dz.dz.cd_std h₀).continuousAt
      fun y hy => eth_eth_congr (f := fun r => S (time 3 y, r))
        (g := fun r => smoothS 3 S (y, r)) ((eventually_ne_nhds hq).mono fun _ => h.eq hs hy)

end Attach

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial
