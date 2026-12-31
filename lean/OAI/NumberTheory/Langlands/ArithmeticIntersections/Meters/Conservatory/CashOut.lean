module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Conservatory.Dividend
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Conservatory.PitchLaw
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Conversion to real observations
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Arith Measurements Entropy.Comparison Filter
open scoped PF.PrimeCentral _root_.Topology

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]

namespace Conservatory
open _root_.MeasureTheory

variable {c : Conservatory B} {p : Nat.Primes}

variable {a : c.Fee p} {d : c.Sky p → ℝ} {h : ℝ}

structure Cash (a : c.Fee p) (h : ℝ) (d : c.Sky p → ℝ) (l : ℝ → c.Sky p → ℝ) : Prop where
  obs {J : ℝ} : 0 < J →
    haze.ObsLim (fun s i => J / scale s * (a J s i).toReal) (l J)
  finite {J : ℝ} : 0 < J → ∀ᶠ s in haze.f,
    HasBound (fun i => (a J s i).toReal) ∧
    ∀ i, ((a J s i).toReal : EReal) = a J s i
  lim (i) : Tendsto (fun J => l J i) atTop (𝓝 (1 / (2*h) * d i))
  bound : ∃ C : ℝ, ∀ᶠ J in atTop, ∀ i, |l J i| ≤ C

lemma Deposit.cash (ha : c.Deposit p h a d) : ∃ l, Cash a h d l := by
  obtain ⟨l,conv,lim,bound⟩ := ha
  have obs {J} (hJ : 0 < J) :
      haze.ObsLim (fun s i => J / scale s * (a J s i).toReal) (l J) :=
    c.obs_rep fun i => by
      simpa only [Function.comp_def, EReal.toReal_mul,EReal.toReal_coe] using
        (EReal.tendsto_toReal (by simp) (by simp)).comp (conv J hJ i)
  refine ⟨l,obs,fun {J} hJ => ?_,lim,bound⟩
  apply Eventually.and
  · filter_upwards [(c.bounded (obs hJ)).2] with s hs
    have hsj := (div_pos hJ (scale_pos s)).ne'
    simpa only [inv_mul_cancel_left₀ hsj] using hs.const_mul (J/scale s)⁻¹
  · have he : ∀ s, Nonempty (c.space p s) := fun s => (c.means p s).nonempty
    apply haze.eventually_forall.mpr
    intro i
    have lim' := c.obs_rep (g := fun s i => ((J/scale s : ℝ) : EReal) * a J s i) (G := fun i => (l J i : EReal)) (conv J hJ) i
    filter_upwards [lim'.eventually_ne (show _ ≠ ⊤ by simp),
      lim'.eventually_ne (show _ ≠ ⊥ by simp)] with s ht hb
    have hu : 0 < ((J/scale s : ℝ) : EReal) := by exact_mod_cast div_pos hJ (scale_pos s)
    exact EReal.coe_toReal (fun h => ht (by rw [h, EReal.mul_top_of_pos hu]))
      (fun h => hb (by rw [h, EReal.mul_bot_of_pos hu]))

variable {l : ℝ → c.Sky p → ℝ}

lemma Cash.mean_lim (H : Cash a h d l) :
    Tendsto (fun J => c.mean p (l J)) atTop (𝓝 (1/(2*h) * c.mean p d)) := by
  obtain ⟨C,b⟩ := H.bound
  let r := fun i => 1/(2*h) * d i
  have bm : HasBound r :=
    .of_abs_le fun i => le_of_tendsto (H.lim i).abs (b.mono fun _ j => j i)
  have seq : Tendsto (fun j : ℝ => max j 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_max_left ..) tendsto_id
  have ms : Measurable r :=
    measurable_of_tendsto_metrizable' (f := fun j => l (max j 1)) atTop
      (fun j => (H.obs (by positivity)).measurable)
      (tendsto_pi_nhds.mpr fun i => (H.lim i).comp seq)
  rw [← Mean.const_mul, c.extends_law p r bm ms.aemeasurable]
  have lim : Tendsto (fun J => ∫ i, l J i ∂c.law p) atTop (𝓝 (∫ i, r i ∂c.law p)) :=
    tendsto_integral_filter_of_dominated_convergence (fun _ => C)
      ((eventually_gt_atTop 0).mono fun _ hj => (H.obs hj).measurable.aestronglyMeasurable)
      (b.mono fun _ hj => .of_forall fun i => by simpa using hj i)
      (integrable_const _) (.of_forall H.lim)
  apply lim.congr'
  filter_upwards [eventually_gt_atTop 0] with J hj
  exact (c.extends_law p _ (c.bounded (H.obs hj)).1
    (H.obs hj).measurable.aemeasurable).symm

lemma lift_ae {P : ∀ s, c.space p s → Prop}
    (hp : ∀ᶠ s in haze.f, ∀ᶠ i in (c.means p s).ae, P s i) :
    ∀ᵐ i ∂c.law p, ∀ᶠ s in haze.f, P s (i.rep s) :=
  ((haze.ae_loeb_iff _ (fun s => {i | P s i})).mpr
    (tendsto_const_nhds.congr' (hp.mono fun _ h => (Mean.ae_iff _ |>.mp h).symm))
    ).mono fun i hi => (haze.cls_mem_internalSet i.rep _).mp (by simpa using! hi)

lemma to_mean {P : c.Sky p → Prop} (hp : ∀ᵐ i ∂c.law p, P i) :
    ∀ᶠ i in (c.mean p).ae, P i := by
  let f := {i | P i}.indicator (fun _ => (1 : ℝ))
  have eq : (fun _ => (1 : ℝ)) =ᵐ[c.law p] f :=
    hp.mono fun _ hi => (Set.indicator_of_mem hi (fun _ => (1 : ℝ))).symm
  change c.mean p f = 1
  rw [c.extends_law p f (HasBound.indicator (.const _) _)
    (aemeasurable_const.congr eq), ← integral_congr_ae eq]
  simp

end Conservatory
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
