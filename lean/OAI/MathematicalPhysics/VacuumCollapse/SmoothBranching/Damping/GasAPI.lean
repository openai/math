module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping.TransferAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.Brightness
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Gas flow API and estimates

As in V.C1; here we give an API for the paced flow underlying the gas
transport equation, before considering any field solutions. We reparametrize
the rays by a positive factor `pace` to get direct growth comparisons with
chamber-time damping. On a launch collar there is a smooth coordinate `w`
whose derivative is then exactly 1.

`Driver.Sound` specifies the results:
* global flow `flow` and multiplier `J`; the rate uses the convention of
  `Render.Gas.transport`. Work off zero momentum; keep `rad p` constant.
* first-derivative and `J` estimates for long times in the gentle setting.
* tame jet estimates on bounded time intervals.

The uniformity criterion is convergence at all dyadic windows (`Modeled`).
It covers, in particular, a single periodic metric.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping

set_option autoImplicit false

open Cyl Render Ultra Set Real

namespace Driver

abbrev Pt := V 4 × V 3

def domain : Set Pt := X ×ˢ {0}ᶜ

def shell : Set Pt := X ×ˢ {p | rad p ∈ Icc (1/4) 2}

/-- Scaling of the position variable only. -/
def scale (r : ℝ) : Pt →L[ℝ] Pt :=
  (r • (ContinuousLinearMap.fst ℝ _ _)).prod (ContinuousLinearMap.snd ℝ _ _)

theorem scale_apply (r : ℝ) (z : Pt) : scale r z = (r • z.1, z.2) := rfl

def atUnit (z : Pt) : Pt :=
  scale (rad z.1)⁻¹ z

def scaleP (r : ℝ) (z : Pt) : Pt := (z.1, r • z.2)

def raw (g : Fabric) (z : Pt) : Pt :=
  (rad z.1 • Bichar.tang (met g z.1) z.2, Gas.turn (met g z.1) (Gas.jet (met g) z.1) z.2)

def rate (g : Fabric) (z : Pt) : ℝ :=
  Gas.rate (met g z.1) (Gas.jet (met g) z.1) (dir z.1) z.2

end Driver

open Driver in
structure Driver where
  w : V 4 → ℝ
  band : ℝ
  pace : Fabric → Pt → ℝ
  flow : Fabric → ℝ → Pt → Pt
  J : Fabric → ℝ → Pt → ℝ
deriving Inhabited

namespace Driver

variable (d : Driver)

def field (g : Fabric) (z : Pt) : Pt :=
  d.pace g z • raw g z

structure Ready (g : Fabric) : Prop where
  base : Base g
  cd : ∀ x ∈ X, ContDiffAt ℝ 2 g x

  pace_pos ⦃z⦄ : z ∈ domain → 0 < d.pace g z
  cd_pace {k : ℕ} :
    (∀ x ∈ X, ContDiffAt ℝ k g x) → ∀ z ∈ domain, ContDiffAt ℝ k (d.pace g) z
  w_nonneg_deriv ⦃z⦄ : z ∈ domain → 0 ≤ fderiv ℝ d.w z.1 (d.field g z).1
  w_unit_deriv ⦃z⦄ : z ∈ domain → |d.w z.1| ≤ d.band →
    fderiv ℝ d.w z.1 (d.field g z).1 = 1

  flow_mem ⦃z⦄ : z ∈ domain → ∀ t, d.flow g t z ∈ domain
  flow_rad ⦃z⦄ : z ∈ domain → ∀ t, rad (d.flow g t z).2 = rad z.2
  J_pos ⦃z⦄ : z ∈ domain → ∀ t, 0 < d.J g t z
  flow_zero ⦃z⦄ : z ∈ domain → d.flow g 0 z = z
  J_zero ⦃z⦄ : z ∈ domain → d.J g 0 z = 1
  flow_add ⦃z⦄ : z ∈ domain → ∀ t s, d.flow g (t+s) z = d.flow g t (d.flow g s z)
  J_add ⦃z⦄ : z ∈ domain → ∀ t s, d.J g (t+s) z = d.J g t (d.flow g s z) * d.J g s z
  flow_deriv ⦃z⦄ : z ∈ domain → ∀ t,
    HasDerivAt (fun u => d.flow g u z) (d.field g (d.flow g t z)) t
  J_deriv ⦃z⦄ : z ∈ domain → ∀ t,
    HasDerivAt (fun u => d.J g u z)
      (d.pace g (d.flow g t z) * rate g (d.flow g t z) * d.J g t z) t
  cd_flow {k : ℕ} :
    (∀ x ∈ X, ContDiffAt ℝ (k+1) g x) → ∀ z ∈ domain, ∀ t,
      ContDiffAt ℝ k (Function.uncurry (d.flow g)) (t,z)
  cd_J {k : ℕ} :
    (∀ x ∈ X, ContDiffAt ℝ (k+1) g x) → ∀ z ∈ domain, ∀ t,
      ContDiffAt ℝ k (Function.uncurry (d.J g)) (t,z)

  pace_scaleP ⦃z⦄ : z ∈ domain → ∀ ⦃r⦄, 0 < r → d.pace g (scaleP r z) = d.pace g z
  flow_scaleP ⦃z⦄ : z ∈ domain → ∀ ⦃r⦄, 0 < r →
    ∀ t, d.flow g t (scaleP r z) = scaleP r (d.flow g t z)
  J_scaleP ⦃z⦄ : z ∈ domain → ∀ ⦃r⦄, 0 < r → ∀ t, d.J g t (scaleP r z) = d.J g t z

def radialChange (g : Fabric) (t : ℝ) (z : Pt) : ℝ :=
  ell (d.flow g t z).1 - ell z.1

def cylD (g : Fabric) (t : ℝ) (z : Pt) : Pt →L[ℝ] Pt :=
  scale (rad (d.flow g t z).1)⁻¹ ∘L fderiv ℝ (d.flow g t) z ∘L scale (rad z.1)

structure Control (g : Fabric) (C : ℝ) : Prop where
  pace ⦃z⦄ : z ∈ domain → d.pace g z ∈ Icc C⁻¹ C
  radial ⦃z⦄ : z ∈ domain → ∀ t, |d.radialChange g t z| ≤ C * |t|
  outward ⦃z⦄ : z ∈ domain → ∀ t, 0 ≤ t * z.1 0 →
    |d.radialChange g t z - abs t| ≤ C
  J ⦃z⦄ : z ∈ domain → ∀ t, |log (d.J g t z)| ≤ C * |t|

structure Slow (g : Fabric) (k : ℕ) (C : ℝ) : Prop where
  flow ⦃z⦄ : z ∈ shell → ∀ t, ‖d.cylD g t z‖ ≤ exp (C + |t| / (k + 5 : ℝ))
  J ⦃z⦄ : z ∈ shell → ∀ t,
    |log (d.J g t z) + 2 * d.radialChange g t z| ≤ C + 4 * |t| / (k + 5 : ℝ)

/-- Hypothesis for the bounded-time tame estimates. -/
def TameData (g : Fabric) (k : ℕ) (B C : ℝ) : Prop :=
  (∀ x ∈ X, ContDiffAt ℝ (k+1) g x) ∧
  ∀ i : ℕ, i ≤ k + 1 → ∀ x ∈ X, cnorm i g x ≤ C * B ^ (i - 2)

def paceScaled (g : Fabric) (r : ℝ) (z : Pt) : ℝ :=
  d.pace g (scale r z)

def flowScaled (g : Fabric) (r : ℝ) (p : ℝ × Pt) : Pt :=
  scale r⁻¹ (d.flow g p.1 (scale r p.2))

def JScaled (g : Fabric) (a r : ℝ) (p : ℝ × Pt) : ℝ :=
  d.J g p.1 (scale r p.2) ^ a

structure Tame (g : Fabric) (k : ℕ) (B T a C : ℝ) : Prop where
  pace : ∀ i, i ≤ k → ∀ z ∈ shell,
    jnorm i (d.paceScaled g (rad z.1)) (atUnit z) ≤ C * B ^ (i - 1)
  flow : ∀ i, i ≤ k → ∀ z ∈ shell, ∀ t : ℝ, |t| ≤ T →
    jnorm i (d.flowScaled g (rad z.1)) (t, atUnit z) ≤ C * B ^ (i - 1)
  J : ∀ i, i ≤ k → ∀ z ∈ shell, ∀ t : ℝ, |t| ≤ T →
    jnorm i (d.JScaled g a (rad z.1)) (t, atUnit z) ≤ C * B ^ (i - 1)

open scoped ContDiff in
structure Sound : Prop where
  band_pos : 0 < d.band
  cd_w : ∀ x ∈ X, ContDiffAt ℝ ∞ d.w x
  scale_w (x : V 4) {r : ℝ} : 0 < r → d.w (r • x) = d.w x
  w_pos ⦃x⦄ : x ∈ X → (0 < d.w x ↔ 0 < x 0)
  w_zero ⦃x⦄ : x ∈ X → (d.w x = 0 ↔ x 0 = 0)

  ready {g : Hy Fabric} : Modeled Base g → Ev (d.Ready g)
  control {g : Hy Fabric} : Modeled Base g → ∃ C > 0, Ev (d.Control g C)
  slow {g : Hy Fabric} {k : ℕ} :
    Modeled (Gentle k) g → ∃ C > 0, Ev (d.Slow g k C)
  tame {g : Hy Fabric} {k : ℕ} {B : Hy ℝ} {C : ℝ} :
    Modeled Base g → Ev (1 ≤ B) → Ev (TameData g k B C) →
    ∀ T a : ℝ, ∃ C' > 0, Ev (d.Tame g k B T a C')

private theorem collar {f : ℝ → ℝ} {t b : ℝ} (hc : Continuous f)
    (hm : Monotone f) (hd : ∀ x, |f x| ≤ b → HasDerivAt f 1 x)
    (h : |f 0| ≤ b) (ht : |f 0 + t| ≤ b) : f t = f 0 + t := by
  have key (u : ℝ) (hu : |f u| ≤ b) : f u = f 0 + u := by
    have e : (∫ _ in (0 : ℝ)..u, (1 : ℝ)) = f u - f 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => hd x
        (abs_le.mpr <| uIcc_subset_Icc (abs_le.mp h) (abs_le.mp hu) <|
          hm.mapsTo_uIcc hx)) intervalIntegrable_const
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at e
    linarith only [e]
  by_cases hb : |f t| ≤ b
  · exact key t hb
  rw [abs_le] at hb
  have ht' := abs_le.mp ht
  have ht'' := abs_le.mp h
  have hy : f 0 + t ∈ uIcc (f 0) (f t) := by
    rw [mem_uIcc]
    rcases le_total 0 t with ht0|ht0
    · exact .inl ⟨le_add_of_nonneg_right ht0, le_of_not_ge fun he =>
        hb ⟨ht''.1.trans (hm ht0), he.trans ht'.2⟩⟩
    · exact .inr ⟨le_of_not_ge (fun he =>
        hb ⟨ht'.1.trans he, (hm ht0).trans ht''.2⟩), add_le_of_nonpos_right ht0⟩
  obtain ⟨u,-,hu⟩ := intermediate_value_uIcc hc.continuousOn hy
  have eu := key u (hu.symm ▸ ht)
  have : u = t := add_left_cancel (eu.symm.trans hu)
  rwa [this] at hu

namespace Sound

variable {d} (h : d.Sound) {g : Fabric} {z : Pt}
include h

private theorem hasDerivAt_w (hg : d.Ready g) (hz : z ∈ domain) (t : ℝ) :
    HasDerivAt (fun s => d.w (d.flow g s z).1)
      (fderiv ℝ d.w (d.flow g t z).1 (d.field g (d.flow g t z)).1) t :=
  ((h.cd_w _ (hg.flow_mem hz t).1).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
    (by
      have e := hasFDerivAt_fst.comp_hasDerivAt t (hg.flow_deriv hz t)
      exact e)

theorem mono_w (hg : d.Ready g) (hz : z ∈ domain) :
    Monotone (fun t => d.w (d.flow g t z).1) :=
  monotone_of_hasDerivAt_nonneg (h.hasDerivAt_w hg hz) (fun t =>
    hg.w_nonneg_deriv (hg.flow_mem hz t))

theorem collar_w (hg : d.Ready g) (hz : z ∈ domain) {t : ℝ}
    (h₀ : |d.w z.1| ≤ d.band) (ht : |d.w z.1 + t| ≤ d.band) :
    d.w (d.flow g t z).1 = d.w z.1 + t := by
  have hder := h.hasDerivAt_w hg hz
  conv_rhs => rw [← hg.flow_zero hz]
  refine collar (continuous_iff_continuousAt.mpr fun s => (hder s).continuousAt)
    (h.mono_w hg hz) (fun s hs => ?_) (by simpa [hg.flow_zero hz] using h₀)
    (by simpa [hg.flow_zero hz] using ht)
  rw [← hg.w_unit_deriv (hg.flow_mem hz s) hs]
  exact hder s

theorem launch (hg : d.Ready g) (hz : z ∈ domain) (h₀ : |d.w z.1| ≤ d.band) :
    (d.flow g (- d.w z.1) z).1 0 = 0 := by
  apply (h.w_zero (hg.flow_mem hz _).1).mp
  rw [h.collar_w hg hz h₀ (by simpa using h.band_pos.le), add_neg_cancel]

end Sound
end Driver

def driver : Driver :=
  Classical.epsilon Driver.Sound

class GasAPI : Prop where
  driver_sound : driver.Sound

export GasAPI (driver_sound)

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping
