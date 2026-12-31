module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Engine.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.CircleOp
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Score
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Perform
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior

/-!
# Exterior WKB residual calculation

We first work locally in finite-dimensional variables.
We isolate the remainder quadratic in the oscillatory amplitude. In
a band chart the phase jets can be large. The amplitude jets more than
pay for both that growth and a high order of vanishing. All statements
include the first variation and arbitrary derivatives via `TJetAt`.

Then we compute the residuals of actual profiles.
Here an input consists of the inverse frequency, background scroll and
setting, and first variation including a right-hand side request. We always
carry real/imaginary pairs for variations, even at real Floquet multiplier.
We use a Boolean to select the nonlinear or linear problem.

Read out three parts: eikonal, mean and wave. These are the raw residuals
to which the power series engine will be applied. We connect this readout
to the local model (`Spin`), establishing in particular the decomposition
of the mean into the slow residual plus an averaged quadratic remainder.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open Filter Topology SmoothBranching.Ultra
open scoped ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

section Local
open scoped SmoothBranching.Ultra.Grow

open Branching.WJ SmoothBranching.WJ Branching.Wedge SmoothBranching.Wedge

namespace Quads

variable {X E H : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup H] [NormedSpace ℝ H]

variable {w a : Hy ℝ} {x : Hy X}

/-- Smoothness at any standard part. -/
def Hits (G : E → H) (y : Hy E) : Prop := ∀ z, Near (𝓝 z) y → ContDiffAt ℝ ∞ G z

lemma Hits.tjet [ProperSpace E] {G : E → H} {f : Hy (ℝ → X → E)}
    (h : Hits G (f 0 x)) (hf : TJetAt .base w 1 f x) :
    TJetAt .base w 1 (fun t y => G (f t y)) x := by
  obtain ⟨z, hz⟩ := hf.exists_near
  exact hf.smooth (h z hz) hz

lemma Hits.congr {G : E → H} {y z : Hy E} (h : Hits G y) (e : Ev (z = y)) : Hits G z :=
  fun _ hn => h _ (hn.congr e)

def shift (G : E → H) (z : E × ℝ × E) := stepDiff G z.1 z.2.1 z.2.2

lemma hits_shift [FiniteDimensional ℝ E] [CompleteSpace H] {G : E → H}
    {z : Hy (E × ℝ × E)}
    (h0 : Hits G z.1) (h1 : Hits G (z.1 + z.2.1 • z.2.2)) :
    Hits (shift G) z :=
  fun _ hn => cd_stepDiff contDiffAt_fst contDiffAt_snd.fst contDiffAt_snd.snd
    (h0 _ hn.fst) (h1 _ (hn.fst.add (hn.snd.fst.smul hn.snd.snd)))

lemma cost_const (b : Hy ℝ) : TJetAt .base w b (fun _ _ => b) x :=
  .const (by simp only [Real.norm_eq_abs]; ugrow [])

lemma pay {f : Hy (ℝ → X → E)} (b : Hy ℝ) (hf : TJetAt .base w a f x) :
    TJetAt .base w (b * a) (fun t y => b • f t y) x := (cost_const b).smul hf

lemma normalize {f : Hy (ℝ → X → E)} (hf : TJetAt .base w a f x) :
    TJetAt .base w 1 (fun t y => a⁻¹ • f t y) x := (pay _ hf).mono (by ugrow [])

section Step
variable [FiniteDimensional ℝ E] [CompleteSpace H]
variable {G : E → H} {f v : Hy (ℝ → X → E)}

lemma step_est {p : Hy (ℝ → X → ℝ)}
    (na : Ev (a ≠ 0)) (ha : a ≲ 1)
    (hf : TJetAt .base w 1 f x)
    (hp : TJetAt .base w 1 p x)
    (hv : TJetAt .base w a v x)
    (h0 : Hits G (f 0 x)) (h1 : Hits G (f 0 x + p 0 x • v 0 x)) :
    TJetAt .base w a (fun t y => stepDiff G (f t y) (p t y) (v t y)) x := by
  have hq : TJetAt .base w 1 (fun t y => a * p t y) x :=
    (pay a hp).mono (by ugrow [ha])
  have hj := hf.prodMk (hq.prodMk (normalize hv))
  have hk := pay a ((hits_shift h0 (h1.congr ?_)).tjet hj)
  · simp only [mul_one] at hk
    apply hk.congr
    filter_upwards [na] with _ h
    filter_upwards with z
    dsimp only [shift, Function.uncurry]
    rw [← stepDiff_smul, smul_inv_smul₀ h]
  · filter_upwards [na] with _ h
    rw [mul_comm, mul_smul, smul_inv_smul₀ h]

lemma diff_est (na : Ev (a ≠ 0)) (ha : a ≲ 1)
    (hf : TJetAt .base w 1 f x)
    (hv : TJetAt .base w a v x)
    (h0 : Hits G (f 0 x)) (h1 : Hits G (f 0 x + v 0 x)) :
    TJetAt .base w a (fun t y => G (f t y + v t y) - G (f t y)) x := by
  simpa [stepDiff] using step_est na ha hf (cost_const 1) hv h0 (by simpa)

lemma remainder_est (na : Ev (a ≠ 0)) (ha : a ≲ 1)
    (hf : TJetAt .base w 1 f x)
    (hv : TJetAt .base w a v x)
    (h0 : Hits G (f 0 x)) (h1 : Hits G (f 0 x + v 0 x)) :
    TJetAt .base w (a * a)
      (fun t y => G (f t y + v t y) - G (f t y) - fderiv ℝ G (f t y) (v t y)) x := by
  have hg := hf.prodMk ((TJetAt.zero (E := ℝ)).prodMk (normalize hv))
  have hk : TJetAt .base w a (fun _ _ => ((0, a, 0) : E × ℝ × E)) x :=
    TJetAt.zero.prodMk ((cost_const a).prodMk .zero)
  refine (pay a (diff_est (G := shift G) na ha hg hk
    (hits_shift h0 (by simpa)) ?_)).congr ?_
  · simp only [Prod.mk_add_mk, zero_add, add_zero]
    exact hits_shift h0 (h1.congr (na.mono fun h => by dsimp; rw [smul_inv_smul₀ h]))
  · filter_upwards [na] with _ h
    filter_upwards with z
    simp only [Function.uncurry, Prod.mk_add_mk, zero_add, add_zero, shift, stepDiff_zero]
    rw [stepDiff, ite_eq_right h, smul_sub, smul_inv_smul₀ h,
      smul_inv_smul₀ h, ← map_smul, smul_inv_smul₀ h]
end Step

variable {b : Hy ℝ}

lemma symb_est {f : Hy (ℝ → X → Mat 4 4)} {g : Hy (ℝ → X → V 4)}
    (hf : TJetAt .base w a f x) (hg : TJetAt .base w b g x) :
    TJetAt .base w (a * (b * b)) (fun t y => symb (f t y) (g t y)) x := by
  simp only [symb, ← boxJetL_apply]
  exact hf.bilinear _ (.pi fun i => .pi fun j => (hg.apply i).mul (hg.apply j))

def bump (p : ℝ) (ξ : Cov) (v : Fast E) : Jet2 E :=
  p • v.1 + crossJet ξ v.2.1

lemma bump_est [FiniteDimensional ℝ E] {p : Hy (ℝ → X → ℝ)}
    {ξ : Hy (ℝ → X → Cov)} {v : Hy (ℝ → X → Fast E)}
    (hp : TJetAt .base w b p x)
    (hξ : TJetAt .base w b ξ x)
    (hv : TJetAt .base w a v x) :
    TJetAt .base w (b * a) (fun t y => bump (p t y) (ξ t y) (v t y)) x := by
  simp only [bump, ← crossJetL_apply]
  exact (hp.smul hv.fst).add (hξ.bilinear _ hv.snd.fst)

section Formula
variable {P I : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype I]
variable (F : QForm P I)

def single (p : ℝ) (g : P × Jet2 (I → ℝ)) (ξ : Cov) (v : Fast (I → ℝ)) : (I → ℝ) :=
  fderiv ℝ (F.form 1).resid g (0, bump p ξ v)

def quad (p : ℝ) (g : P × Jet2 (I → ℝ)) (ξ : Cov) (v : Fast (I → ℝ)) : (I → ℝ) :=
  F.Del ((p, g), ξ, v) - (F.form 1).resid g - single F p g ξ v

def mainStep (p : ℝ) (g : P × Jet2 (I → ℝ)) (v : Fast (I → ℝ)) :=
  stepDiff F.a (g.1, g.2.1.1) p (0, v.1.1.1)

lemma quad_eq (p : ℝ) (g : P × Jet2 (I → ℝ)) (ξ : Cov) (v : Fast (I → ℝ)) :
    quad F p g ξ v =
      (F.form 1).resid (g + (0, bump p ξ v)) - (F.form 1).resid g -
        single F p g ξ v - symb (mainStep F p g v) ξ.1 • v.2.2 := by
  unfold quad QForm.Del QForm.del
  dsimp only
  have e : g + (0, bump p ξ v) = (g.1, beat p g.2 ξ v) :=
    Prod.ext (add_zero _) (add_assoc ..).symm
  rw [e, sub_right_comm _ _ ((F.form 1).resid g), sub_right_comm]
  rfl

variable {F}

lemma single_eq {g : P × Jet2 (I → ℝ)} (h : F.Smooth (g.1, g.2.1.1)) (p : ℝ) (ξ : Cov) (v : Fast (I → ℝ)) :
    single F p g ξ v =
      p • ((F.form 1).lin g).resid v.1 + ((F.form 1).lin g).transport ξ v.2.1 := by
  rw [single, ← (h.form 1).lin_resid, bump, ← LC.residL_apply, map_add, map_smul]
  rfl

def Bright (F : QForm P I) (z : Hy (P × (I → ℝ))) : Prop :=
  ∀ q, Near (𝓝 q) z → F.Smooth q

lemma Bright.resid {y : Hy (P × Jet2 (I → ℝ))} (h : Bright F (y.1, y.2.1.1)) :
    Hits (F.form 1).resid y :=
  fun _ hn => ((h _ (hn.fst.prodMk hn.snd.fst.fst)).form 1).resid

lemma Bright.resid_l {y : Hy (P × Jet2 (I → ℝ))} (h : Bright F (y.1, y.2.1.1)) :
    Hits (fderiv ℝ (F.form 1).resid) y :=
  fun _ hn => (h.resid _ hn).fderiv_right (by decide)

variable [FiniteDimensional ℝ P]
variable {p : Hy (ℝ → X → ℝ)} {g : Hy (ℝ → X → P × Jet2 (I → ℝ))}
  {v : Hy (ℝ → X → Fast (I → ℝ))} {ξ : Hy (ℝ → X → Cov)}

lemma single_est (hp : TJetAt .base w b p x)
    (hg : TJetAt .base w 1 g x)
    (hξ : TJetAt .base w b ξ x)
    (hv : TJetAt .base w a v x)
    (h : Bright F ((g 0 x).1, (g 0 x).2.1.1)) :
    TJetAt .base w (b * a) (fun t y => single F (p t y) (g t y) (ξ t y) (v t y)) x := by
  simpa only [single, one_mul] using
    (h.resid_l.tjet hg).clm_apply (TJetAt.zero.prodMk (bump_est hp hξ hv))

lemma mainStep_est (na : Ev (a ≠ 0)) (ha : a ≲ 1)
    (hp : TJetAt .base w 1 p x)
    (hg : TJetAt .base w 1 g x)
    (hv : TJetAt .base w a v x)
    (h : Bright F ((g 0 x).1, (g 0 x).2.1.1))
    (h' : Bright F ((g 0 x).1, (g 0 x).2.1.1 + p 0 x • (v 0 x).1.1.1)) :
    TJetAt .base w a (fun t y => mainStep F (p t y) (g t y) (v t y)) x := by
  refine step_est na ha (hg.fst.prodMk hg.snd.fst.fst) hp (.prodMk .zero hv.fst.fst.fst)
    (fun z hz => (h z hz).1) ?_
  simp only [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero]
  exact fun z hz => (h' z hz).1

lemma quad_est (na : Ev (a ≠ 0)) (hb : 1 ≲ b) (hba : b * a ≲ 1)
    (hp : TJetAt .base w 1 p x)
    (hg : TJetAt .base w 1 g x)
    (hξ : TJetAt .base w b ξ x)
    (hv : TJetAt .base w a v x)
    (h : Bright F ((g 0 x).1, (g 0 x).2.1.1))
    (h' : Bright F ((g 0 x).1, (g 0 x).2.1.1 + p 0 x • (v 0 x).1.1.1)) :
    TJetAt .base w ((b * a) * (b * a))
      (fun t y => quad F (p t y) (g t y) (ξ t y) (v t y)) x := by
  have k := mainStep_est na (by ugrow [hb, hba]) hp hg hv h h'
  have u := (symb_est k hξ.fst).smul hv.snd.snd
  have v' := bump_est (hp.mono (Budget.bound_base.mpr hb)) hξ hv
  simp only [quad_eq, single]
  refine TJetAt.sub (remainder_est (by ugrow [na, hb]) hba hg
    (TJetAt.zero.prodMk v') h.resid ?_) (u.mono (by ugrow []))
  apply Bright.resid
  simp only [Prod.fst_add, add_zero, Prod.snd_add]
  simpa only [bump, crossJet, Prod.fst_add, Prod.smul_fst, add_zero] using h'

end Formula

/-! ## Angular cancellation -/

open scoped Real

structure Round (k : Option ℕ) (f : ℝ → E) : Prop where
  cont : Continuous f
  per : Function.Periodic f (2 * π)
  mean : circleMean f = 0
  trig : ∀ n ∈ k, Trig n f

variable {k : Option ℕ}

namespace Round

variable {f : ℝ → E}

lemma twist (hf : Round k f) (s : ℝ) : Round k (fun t => f (t + s)) where
  cont := hf.cont.comp (continuous_id.add continuous_const)
  per t := by dsimp; rw [add_right_comm]; exact hf.per _
  mean := (circleMean_add_right hf.per s).trans hf.mean
  trig n hn := (hf.trig n hn).shift _

section
variable [CompleteSpace E] [CompleteSpace H]

lemma map (hf : Round k f) (L : E →L[ℝ] H) : Round k (fun t => L (f t)) where
  cont := L.continuous.comp hf.cont
  per t := congrArg L (hf.per t)
  mean := by rw [circleMean_clm L hf.cont, hf.mean, map_zero]
  trig n hn := (hf.trig n hn).clm _

lemma prodMk {g : ℝ → H} (hf : Round k f) (hg : Round k g) :
    Round k (fun t => (f t, g t)) where
  cont := hf.cont.prodMk hg.cont
  per t := Prod.ext (hf.per t) (hg.per t)
  mean := by
    have hc := hf.cont.prodMk hg.cont
    exact Prod.ext ((circleMean_clm (.fst ..) hc).symm.trans hf.mean)
      ((circleMean_clm (.snd ..) hc).symm.trans hg.mean)
  trig n hn := (hf.trig n hn).prodMk (hg.trig n hn)

lemma pi {ι : Type} [Fintype ι] {f : ℝ → ι → E} (h : ∀ i, Round k (fun t => f t i)) :
    Round k f := by
  have hc : Continuous f := continuous_pi fun i => (h i).cont
  exact ⟨hc, fun t => funext fun i => (h i).per t, funext fun i =>
    (circleMean_clm (.proj i) hc).symm.trans (h i).mean, fun n hn =>
    .pi fun i => (h i).trig n hn⟩

end

end Round

section
variable {z : X} {f : X → ℝ → E}
variable (h : ∀ t, ContDiffAt ℝ 1 (Function.uncurry f) (z, t))

include h in
lemma angle_diff (v : X) :
    circleMean (fun t => fderiv ℝ (Function.uncurry f) (z, t) (v, 0)) =
      fderiv ℝ (fun y => circleMean (f y)) z v := by
  rw [fderiv_circleMean_apply h]
  refine circleMean_congr fun t => ?_
  have k := (h t).differentiableAt (by decide)
  have r := k.hasFDerivAt.comp (f := fun y => (y, t)) z
    ((hasFDerivAt_id z).prodMk (hasFDerivAt_const t z))
  exact (congrArg (· v) r.fderiv).symm

lemma Round.partial (h' : ∀ t, ContDiffAt ℝ 1 (Function.uncurry f) (z, t))
    (hf : ∀ᶠ y in 𝓝 z, Round k (f y)) (v : X) :
    Round k (fun t => fderiv ℝ (fun y => f y t) z v) where
  mean := by
    rw [← fderiv_circleMean_apply h']
    have he : (fun y => circleMean (f y)) =ᶠ[𝓝 z] fun _ => 0 :=
      hf.mono fun _ h => h.mean
    rw [he.fderiv_eq, fderiv_const_apply]
    rfl
  per t := by
    have he : (fun y => f y (t + 2 * π)) =ᶠ[𝓝 z] fun y => f y t :=
      hf.mono fun _ h => h.per t
    exact congrArg (fun L : X →L[ℝ] E => L v) he.fderiv_eq
  cont := by
    rw [continuous_iff_continuousAt]
    intro t
    have k : ContDiffAt ℝ 0 (fun t => fderiv ℝ (fun y => f y t) z) t :=
      ContDiffAt.fderiv ((h' t).comp (t, z) (contDiffAt_snd.prodMk contDiffAt_fst))
        contDiffAt_const (by decide)
    exact (k.clm_apply contDiffAt_const).continuousAt
  trig n hn := by
    have ht : Trig n (fun t => fderiv ℝ (fun y => f y t) z) := by
      refine Trig.of_hasFDerivAt (hf.mono fun _ h => h.trig n hn) ?_
      intro t
      have hk := (h' t).comp z (contDiffAt_id.prodMk (contDiffAt_const (c := t)))
      exact (hk.differentiableAt (by decide)).hasFDerivAt
    exact ht.clm (ContinuousLinearMap.apply ℝ E v)

end

lemma Round.direction {z : X} {f : X × ℝ → E}
    (h : ∀ t, ContDiffAt ℝ 1 f (z, t))
    (hf : ∀ᶠ y in 𝓝 z, Round k (fun t => f (y, t))) (v : X × ℝ) :
    Round k (fun t => fderiv ℝ f (z, t) v) := by
  let g (w : X × ℝ) (t : ℝ) := f (w + (0, t))
  have hg : ∀ᶠ w in 𝓝 (z, (0 : ℝ)), Round k (g w) := by
    filter_upwards [(continuousAt_fst (p := (z, (0 : ℝ)))).eventually hf] with ⟨y, s⟩ hf
    simpa only [g, Prod.mk_add_mk, add_zero, add_comm s] using hf.twist s
  have hc (t : ℝ) : ContDiffAt ℝ 1 (Function.uncurry g) ((z, 0), t) := by
    have kd : ContDiffAt ℝ 1 f ((z, 0) + (0, t)) := by simpa using h t
    exact kd.comp (f := fun w : (X × ℝ) × ℝ => w.1 + (0, w.2)) ((z, 0), t)
      (contDiffAt_fst.add (contDiffAt_const.prodMk contDiffAt_snd))
  simpa only [g, fderiv_comp_add_right, Prod.mk_add_mk, zero_add, add_zero]
    using Round.partial hc hg v

lemma Round.jet [CompleteSpace E] {f : V 4 × ℝ → E} {z : V 4}
    (h : ∀ᶠ y in 𝓝 z, ∀ t, ContDiffAt ℝ ∞ f (y, t))
    (hf : ∀ᶠ y in 𝓝 z, Round k (fun t => f (y, t))) :
    Round k (fun t => jFast f (z, t)) := by
  let d (u : V 4 × ℝ) (p : V 4 × ℝ) := fderiv ℝ f p u
  have hd (u) : ∀ᶠ y in 𝓝 z, Round k (fun t => d u (y, t)) := by
    filter_upwards [h, eventually_eventually_nhds.mpr hf] with y hy hf
    exact Round.direction (fun t => (hy t).of_le (by decide)) hf u
  have hu (u) := (hd u).self_of_nhds
  have hv (u v) : Round k (fun t => fderiv ℝ (d u) (z, t) v) :=
    Round.direction
      (fun t => ((h.self_of_nhds t).fderiv_right (by decide)).clm_apply contDiffAt_const)
      (hd u) v
  let s (i) : V 4 × ℝ := (Pi.single i 1, 0)
  let a : V 4 × ℝ := (0, 1)
  unfold jFast dSpace dTheta
  refine .prodMk (.prodMk (.prodMk hf.self_of_nhds (.pi fun i => hu (s i)))
    (.pi fun i => .pi fun j => hv (s j) (s i))) ?_
  exact .prodMk (.prodMk (hu a) (.pi fun i => hv a (s i))) (hv a a)

def bumpL [FiniteDimensional ℝ E] (p : ℝ) (ξ : Cov) : Fast E →L[ℝ] Jet2 E :=
  let f : Fast E →L[ℝ] Jet2 E := .fst ..
  let s : Fast E →L[ℝ] Jet1 E × E := .snd ..
  let g := (ContinuousLinearMap.fst ..).comp s
  let h := (crossJetL E ξ).comp g
  p • f + h

lemma Round.first {P I : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype I]
    {v : ℝ → Fast (I → ℝ)} (hv : Round k v)
    (F : QForm P I) (p : ℝ) (g : P × Jet2 (I → ℝ)) (ξ : Cov) :
    Round k (fun t => single F p g ξ (v t)) :=
  hv.map ((fderiv ℝ (F.form 1).resid g).comp ((ContinuousLinearMap.inr ..).comp (bumpL p ξ)))

end Quads

/-! ## Two kinds of roles

Both roles use paths in a first variation parameter. We compute with
deleted residuals etc on those paths and take either the value or the
derivative at zero. -/

variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

def tap (tangent : Bool) (f : ℝ → E) : E :=
  if tangent then deriv f 0 else f 0

section Tap
variable {τ : Bool} {f g : ℝ → E}

lemma tap_sub (hf : DifferentiableAt ℝ f 0) (hg : DifferentiableAt ℝ g 0) :
    tap τ (fun s => f s - g s) = tap τ f - tap τ g := by
  cases τ
  · rfl
  · exact deriv_fun_sub hf hg

lemma tap_germ (h : f =ᶠ[𝓝 0] g) : tap τ f = tap τ g := by
  cases τ
  · exact h.self_of_nhds
  · exact h.deriv_eq

lemma tap_contDiff {x : X} {f : ℝ → X → E}
    (h : ContDiffAt ℝ ∞ (Function.uncurry f) (0, x)) :
    ContDiffAt ℝ ∞ (fun y => tap τ (fun s => f s y)) x := by
  cases τ
  · exact h.comp x (contDiffAt_const.prodMk contDiffAt_id)
  · show ContDiffAt ℝ ∞ (fun y => deriv (fun s => f s y) 0) x
    have k : ContDiffAt ℝ ∞ (fun y => fderiv ℝ (fun s => f s y) 0) x :=
      ContDiffAt.fderiv
        (h.comp (x, 0) (contDiffAt_snd.prodMk contDiffAt_fst))
        contDiffAt_const (by decide)
    exact k.clm_apply contDiffAt_const

variable {x : Hy X} {u : Hy (ℝ → X → E)} {w a : Hy ℝ}

lemma tap_jet (hf : TJetAt .base w a u x) (hw : τ = false → Ev (w = 1)) :
    AllJetAt .base (w * a) (fun y => tap τ (fun t => u t y)) x := by
  cases τ
  · refine hf.base.mono (.of_abs_le ((hw rfl).mono ?_))
    intro _ hw
    rw [hw, one_mul]
  · exact hf.tan

end Tap

/-! ## Spinning the deleted residual

We consider the input jets at one point, tracking the angular
variable (`t`) as well as the variation parameter (`s`). `q` is
for the requested force term.
-/

open Branching.EAlg SmoothBranching.EAlg

structure Spin where
  p : ℝ → ℝ
  j : ℝ → Reduced.Param × Jet2 (Ten ℝ)
  ξ : ℝ → Cov
  v : ℝ → ℝ → Fast (Ten ℝ)
  q : ℝ → Ten ℝ

namespace Spin

abbrev JJ := Reduced.Param × Jet2 (Ten ℝ)
abbrev Args := QForm.Args Reduced.Param SymIx

variable (c : Spin)

def args (s t : ℝ) : Args := ((c.p s, c.j s), c.ξ s, c.v s t)
def ray (s : ℝ) := ((c.j s).2.1.1, (c.ξ s).1)

def rayPath (s : ℝ) := GlobalK.eik (c.ray s)
def allPath (s t : ℝ) := Reduced.qform.Del (c.args s t) - c.q s
def slowPath (s : ℝ) := (Reduced.qform.form 1).resid (c.j s) - c.q s

def singlePath (s t : ℝ) :=
  Quads.single Reduced.qform (c.p s) (c.j s) (c.ξ s) (c.v s t)

def quadPath (s t : ℝ) :=
  Quads.quad Reduced.qform (c.p s) (c.j s) (c.ξ s) (c.v s t)

def phase (τ : Bool) := tap τ c.rayPath
def pulse (τ : Bool) (t : ℝ) := tap τ (fun s => c.allPath s t)
def slow (τ : Bool) := tap τ c.slowPath
def single (τ : Bool) (t : ℝ) := tap τ (fun s => c.singlePath s t)
def higher (τ : Bool) (t : ℝ) := tap τ (fun s => c.quadPath s t)

def mean (τ : Bool) := circleMean (c.pulse τ)

def wave (τ : Bool) (t : ℝ) := c.pulse τ t - c.mean τ

lemma quadPath_eq (s t) :
    c.quadPath s t = c.allPath s t - c.slowPath s - c.singlePath s t := by
  rw [allPath, slowPath, sub_sub_sub_cancel_right]
  rfl

structure Proper (k : Option ℕ) : Prop where
  pc : ContDiffAt ℝ ∞ c.p 0
  jc : ContDiffAt ℝ ∞ c.j 0
  xc : ContDiffAt ℝ ∞ c.ξ 0
  vc (t : ℝ) : ContDiffAt ℝ ∞ (Function.uncurry c.v) (0, t)
  qc : ContDiffAt ℝ ∞ c.q 0
  good : Reduced.Good (c.j 0).2.1.1
  good' (t : ℝ) : Reduced.Good ((c.j 0).2.1.1 + c.p 0 • (c.v 0 t).1.1.1)
  round : ∀ᶠ s in 𝓝 0, Quads.Round k (c.v s)

lemma smooth {u : Reduced.Param} {g : Ten ℝ} (h : Reduced.Good g) :
    Reduced.qform.Smooth (u, g) :=
  Reduced.qform_smooth (z := (u, g)) h

namespace Proper

variable {c} {k : Option ℕ} (h : c.Proper k)
include h

lemma ray : ContDiffAt ℝ ∞ c.ray 0 :=
  h.jc.snd.fst.fst.prodMk h.xc.fst

lemma rayPath : ContDiffAt ℝ ∞ c.rayPath 0 :=
  (GlobalK.eik_cd (x := c.ray 0) h.good).comp 0 h.ray

lemma args (t) : ContDiffAt ℝ ∞ (Function.uncurry c.args) (0, t) :=
  ((h.pc.prodMk h.jc).comp (f := Prod.fst) (0, t) contDiffAt_fst).prodMk
    ((h.xc.comp (f := Prod.fst) (0, t) contDiffAt_fst).prodMk (h.vc t))

lemma residue : ContDiffAt ℝ ∞ (Reduced.qform.form 1).resid (c.j 0) :=
  ((smooth h.good).form 1).resid (z := c.j 0)

lemma slowPath : ContDiffAt ℝ ∞ c.slowPath 0 :=
  (h.residue.comp 0 h.jc).sub h.qc

lemma del (t) : ContDiffAt ℝ ∞ Reduced.qform.Del (c.args 0 t) :=
  Reduced.qform.cd_Del _ _ _ _ (smooth h.good) (smooth (h.good' t))

lemma allPath (t) : ContDiffAt ℝ ∞ (Function.uncurry c.allPath) (0, t) :=
  ((h.del t).comp (f := Function.uncurry c.args) (0, t) (h.args t)).sub
    (h.qc.comp (f := Prod.fst) (0, t) contDiffAt_fst)

lemma singlePath (t) : ContDiffAt ℝ ∞ (Function.uncurry c.singlePath) (0, t) := by
  have pa := h.pc.comp (f := Prod.fst) (0, t) contDiffAt_fst
  have ja := h.jc.comp (f := Prod.fst) (0, t) contDiffAt_fst
  have xa := h.xc.comp (f := Prod.fst) (0, t) contDiffAt_fst
  have va := h.vc t
  have f1 := pa.smul va.fst
  have f2 := ((crossJetL (Ten ℝ)).contDiff.contDiffAt.comp (0, t) xa).clm_apply va.snd.fst
  have f3 := (contDiffAt_const (c := (0 : Reduced.Param))).prodMk (f1.add f2)
  have rd := (h.residue.fderiv_right (m := ∞) (by decide))
  have f4 := rd.comp (f := c.j ∘ Prod.fst) (0, t) ja
  exact f4.clm_apply f3

lemma pulse (τ) : Continuous (c.pulse τ) :=
  continuous_iff_continuousAt.mpr fun t => (tap_contDiff (h.allPath t)).continuousAt

lemma single (τ) : Quads.Round k (c.single τ) := by
  have hk : ∀ᶠ s in 𝓝 0, Quads.Round k (fun t => c.singlePath s t) :=
    h.round.mono fun _ h => h.first ..
  cases τ
  · exact hk.self_of_nhds
  · exact Quads.Round.partial (f := c.singlePath)
      (fun t => (h.singlePath t).of_le (by decide)) hk 1

omit h in
lemma diff_left {t} {f : ℝ → ℝ → E}
    (hf : ContDiffAt ℝ ∞ (Function.uncurry f) (0, t)) :
    DifferentiableAt ℝ (fun s => f s t) 0 :=
  (hf.comp 0 (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by decide)

lemma higher_eq (τ t) :
    c.higher τ t = c.pulse τ t - c.slow τ - c.single τ t := by
  simp only [higher, quadPath_eq]
  have kd := diff_left (h.allPath t)
  have ks := h.slowPath.differentiableAt (by decide)
  rw [tap_sub (kd.fun_sub ks) (diff_left (h.singlePath t)), tap_sub kd ks]
  rfl

lemma mean_eq (τ) : c.mean τ - c.slow τ = circleMean (c.higher τ) := by
  rw [funext (h.higher_eq τ),
    circleMean_sub (f := fun t => c.pulse τ t - c.slow τ) ((h.pulse τ).sub continuous_const) (h.single τ).cont,
    circleMean_sub (h.pulse τ) continuous_const,
    (h.single τ).mean, circleMean_const, sub_zero]
  rfl

lemma wave_eq (τ t) :
    c.wave τ t =
      c.higher τ t + c.single τ t - circleMean (c.higher τ) := by
  rw [h.higher_eq, ← h.mean_eq, sub_add_cancel, sub_sub_sub_cancel_right]
  rfl

lemma mean_wave (τ) : circleMean (c.wave τ) = 0 := by
  unfold wave
  rw [circleMean_sub (h.pulse τ) continuous_const, circleMean_const, Spin.mean, sub_self]

open scoped Real

lemma periodic (τ) : Function.Periodic (c.pulse τ) (2 * π) := by
  intro t
  apply tap_germ
  filter_upwards [h.round] with s hs
  dsimp only [Spin.allPath, Spin.args]
  rw [hs.per t]

end Proper

variable {c}

def dargs (c : Spin) (t : ℝ) := deriv (fun s => c.args s t) 0

lemma Proper.args_trig {n : ℕ} (h : c.Proper (some n)) :
    Trig n (c.args 0) ∧ Trig n c.dargs := by
  have hk : ∀ᶠ s in 𝓝 0, Trig n (c.args s) :=
    h.round.mono fun _ h => .prodMk (.const ..) (.prodMk (.const ..) (h.trig n rfl))
  exact ⟨hk.self_of_nhds, .of_hasDerivAt hk
    (fun t => (Proper.diff_left (h.args t)).hasDerivAt)⟩

lemma Proper.pulse_true {k} (h : c.Proper k) (t) :
    c.pulse true t = Reduced.qform.dDel (c.args 0 t) (c.dargs t) - deriv c.q 0 := by
  have da := (Proper.diff_left (h.args t)).hasDerivAt
  have hf := ((h.del t).differentiableAt (by decide)).hasFDerivAt
  have hd := HasFDerivAt.comp_hasDerivAt 0 hf da
  exact (hd.sub ((h.qc.differentiableAt (by decide)).hasDerivAt)).deriv

lemma quiet (hv : ∀ t, (fun s => c.v s t) =ᶠ[𝓝 0] fun _ => 0) (τ) :
    c.mean τ = c.slow τ ∧ ∀ t, c.wave τ t = 0 := by
  have h (t : ℝ) : c.pulse τ t = c.slow τ := by
    apply tap_germ
    filter_upwards [hv t] with s hs
    dsimp only [allPath, args, slowPath]
    rw [hs, Reduced.qform.Del_no_amp]
  have hm : c.mean τ = c.slow τ := by rw [Spin.mean, funext h, circleMean_const]
  exact ⟨hm, fun t => by rw [wave, h, hm, sub_self]⟩

/-! ## Estimates seen in a chart

Here `b` pays for two phase derivatives; `a` is the bound on
oscillatory jets after paying for their two derivatives. Thus `b * a`
is a crude bound on the part linear in the wave; the square of
this already beats both the target wave and mean decay thresholds.
`w` is charged on top for the variation. -/

def Safe (z : Hy (Ten ℝ)) : Prop :=
  ∀ y, Near (𝓝 y) z → Reduced.Good y

structure Gauge (w a b : Hy ℝ) (f : Hy (X → Spin)) (x : Hy X) : Prop where
  na : Ev (a ≠ 0)
  hb : 1 ≲ b
  hba : b * a ≲ 1
  p : TJetAt .base w 1 (fun s y => (f y).p s) x
  j : TJetAt .base w 1 (fun s y => (f y).j s) x
  ξ : TJetAt .base w b (fun s y => (f y).ξ s) x
  v (t : Hy ℝ) : TJetAt .base w a (fun s (y : X × ℝ) => (f y.1).v s y.2) (x, t)
  q : TJetAt .base w 1 (fun s y => (f y).q s) x
  safe : Safe ((f x).j 0).2.1.1
  safe' (t : Hy ℝ) : Safe (((f x).j 0).2.1.1 + (f x).p 0 • ((f x).v 0 t).1.1.1)
  proper : Ev (∀ᶠ y in 𝓝 x, (f y).Proper none)

variable {w a b : Hy ℝ} {f : Hy (X → Spin)} {x : Hy X}

lemma lift_tjet {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : Hy (ℝ → X → E)} (h : TJetAt .base w a g x) (y : Hy Y) :
    TJetAt .base w a (fun s u => g s u.1) (x, y) :=
  h.comp_centered (x := (x, y)) (f := fun _ u => u.1)
    (.stationary (jet_center (p := (x, y))).fst)

lemma Safe.bright {y : Hy Reduced.Param} {z : Hy (Ten ℝ)} (h : Safe z) :
    Quads.Bright Reduced.qform (y, z) :=
  fun _ hn => Reduced.qform_smooth (h _ hn.snd)

namespace Gauge

variable (h : Gauge w a b f x)
include h

lemma quadPath (t : Hy ℝ) :
    TJetAt .base w ((b * a) * (b * a)) (fun s y => (f y.1).quadPath s y.2) (x, t) :=
  Quads.quad_est h.na h.hb h.hba
    (lift_tjet h.p t) (lift_tjet h.j t) (lift_tjet h.ξ t) (h.v t)
    h.safe.bright (h.safe' t).bright

lemma singlePath (t : Hy ℝ) :
    TJetAt .base w (b * a) (fun s y => (f y.1).singlePath s y.2) (x, t) :=
  Quads.single_est (lift_tjet (h.p.mono (Budget.bound_base.mpr h.hb)) t)
    (lift_tjet h.j t) (lift_tjet h.ξ t) (h.v t) h.safe.bright

lemma slowPath : TJetAt .base w 1 (fun s y => (f y).slowPath s) x :=
  (h.safe.bright.resid.tjet h.j).sub h.q

lemma rayPath (hb : b ≲ 1) : TJetAt .base w 1 (fun s y => (f y).rayPath s) x := by
  have hk := h.j.snd.fst.fst.prodMk ((h.ξ.mono (Budget.bound_base.mpr hb)).fst)
  exact Quads.Hits.tjet (G := GlobalK.eik)
    (fun _ hn => GlobalK.eik_cd (h.safe _ hn.fst)) hk

variable {τ : Bool} (hw : τ = false → Ev (w = 1))
include hw

lemma avg :
    AllJetAt .base (w * ((b * a) * (b * a))) (fun y => circleMean ((f y).higher τ)) x :=
  allJetAt_circleMean (fun t => tap_jet (h.quadPath t) hw)

lemma mean_slow :
    AllJetAt .base (w * ((b * a) * (b * a))) (fun y => (f y).mean τ - (f y).slow τ) x :=
  (h.avg hw).congr (h.proper.mono fun hp => hp.mono fun _ h => h.mean_eq τ)

lemma mean : AllJetAt .base (w * 1) (fun y => (f y).mean τ) x := by
  have hu : AllJetAt .base (w * 1) (fun y => (f y).slow τ) x := tap_jet h.slowPath hw
  have hm := h.mean_slow hw
  simpa only [sub_add_cancel] using (hm.mono (by ugrow [h.hba])).add hu

lemma wave {d : Hy ℝ} (hd : b * a * (b * a) ≲ d) (t : Hy ℝ)
    (hs : TJetAt .base w d (fun s y => (f y.1).singlePath s y.2) (x, t)) :
    AllJetAt .base (w * d) (fun y => (f y.1).wave τ y.2) (x, t) := by
  have k : w * (b * a * (b * a)) ≲[Budget.base] w * d := by ugrow [hd]
  have hq := (tap_jet (h.quadPath t) hw).mono k
  have ha := jet_fst ((h.avg hw).mono k) t
  apply ((hq.add (tap_jet hs hw)).sub ha).congr
  filter_upwards [h.proper] with _ hp
  filter_upwards [(continuousAt_fst (p := (x, t))).eventually hp] with z hp
  exact hp.wave_eq τ _

end Gauge

/-! ## Angular gate for both roles -/

def grain (c : Spin) (t : ℝ) := (c.args 0 t, c.dargs t)

def sound (τ : Bool) (g : Args × Args) :=
  if τ then Reduced.qform.dDel g.1 g.2 else Reduced.qform.Del g.1

lemma Proper.response {k} (h : c.Proper k) (τ t) :
    c.pulse τ t = sound τ (c.grain t) - tap τ c.q := by
  cases τ
  · rfl
  · exact h.pulse_true t

set_option synthInstance.maxSize 2048

lemma Proper.sound {k} (h : c.Proper k) (τ t) :
    ContDiffAt ℝ ∞ (sound τ) (c.grain t) := by
  have hd : ContDiffAt ℝ ∞ Reduced.qform.Del (c.grain t).1 := h.del t
  cases τ
  · exact hd.comp _ contDiffAt_fst
  · have hj := hd.fderiv_right (m := ∞) (by decide)
    have hf := hj.comp _ contDiffAt_fst
    exact hf.clm_apply contDiffAt_snd

lemma gated {n : ℕ} {g : ℝ → Spin}
    (hp : ∀ᶠ y in 𝓝 0, (g y).Proper (some n))
    (hv : ∀ t, (fun s => (g 0).v s t) =ᶠ[𝓝 0] fun _ => 0)
    (hc : ∀ t, ContDiffAt ℝ ∞ (fun y => (g y).grain t) 0)
    (τ : Bool) :
    Engine.Rig.Gated n (fun y => (g y).wave τ) := by
  let m y := -tap τ (g y).q - (g y).mean τ
  refine ⟨Args × Args, inferInstance, inferInstance, inferInstance, fun y => (g y).grain,
    sound τ, m, (g 0).grain 0, hp.self_of_nhds.sound _ _, fun t => ⟨?_, hc t⟩, ?_⟩
  · have he : (fun s => (g 0).args s t) =ᶠ[𝓝 0] fun s => (g 0).args s 0 := by
      filter_upwards [hv t, hv 0] with s ht h0
      simp only [args, ht, h0]
    exact Prod.ext he.self_of_nhds he.deriv_eq
  · filter_upwards [hp] with y h
    refine ⟨h.args_trig.1.prodMk h.args_trig.2, fun t => ?_⟩
    rw [wave, h.response τ t]
    simp only [m, sub_eq_add_neg, add_assoc]

lemma tjet_cd {z : X} {g : ℝ → X → E} (h : TJetAt .base w a g z) :
    ContDiffAt ℝ ∞ (Function.uncurry g) (0, z) :=
  contDiffAt_infty.mpr fun k => ev_const.mp (h.cd k)

lemma Gauge.grain_cd {g : X → Spin} {z : X}
    (h : Gauge w a b g z) (t : ℝ) :
    ContDiffAt ℝ ∞ (fun y => (g y).grain t) z := by
  have hv := tjet_cd (h.v t)
  have v := hv.comp (0, z) (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk contDiffAt_const))
  have args : ContDiffAt ℝ ∞ (Function.uncurry (fun s y => (g y).args s t)) (0, z) :=
    ((tjet_cd h.p).prodMk (tjet_cd h.j)).prodMk ((tjet_cd h.ξ).prodMk v)
  exact (tap_contDiff (τ := false) args).prodMk (tap_contDiff (τ := true) args)

lemma Gauge.gate {g : X → Spin} {p : ℝ → X}
    (h : Gauge w a b g (p 0))
    (hc : ContDiffAt ℝ ∞ p 0)
    {n : ℕ} (hp : ∀ᶠ y in 𝓝 0, (g (p y)).Proper (some n))
    (hv : ∀ t, (fun s => (g (p 0)).v s t) =ᶠ[𝓝 0] fun _ => 0)
    (τ : Bool) :
    Engine.Rig.Gated n (fun y => (g (p y)).wave τ) :=
  gated (g := fun y => g (p y)) hp hv (fun t => (h.grain_cd t).comp _ hc) τ

end Spin
end Local

/-! ## Sheets of profile data -/

open Branching.WJ SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg SmoothBranching.Stab.Laser.Next

variable {θ : Turf}

structure Folio (θ : Turf) where
  p : ℝ
  m : EnvFn
  dm : Duo EnvFn
  q : Duo TenField
  r : Scroll θ
  dr : Duo (Scroll θ)

namespace Folio

variable (S : Folio θ) (τ i : Bool)

def front : Defect :=
  if τ then S.r.dink (S.dr i) S.p S.m (S.dm i) (S.q i) else S.r.ink S.p S.m

def phase := (S.front τ i).2

def mean : TenField := fun x => circleMean (fun t => (S.front τ i).1 (x, t))

def wave : Carrier := (S.front τ i).1 - S.mean τ i ∘ Prod.fst

def body (u du : TenField) : TenField :=
  if τ then S.r.l.follow (S.dr i).l (ress S.m u) (dRess S.m (S.dm i) u du - S.q i)
  else ress S.m u ∘ S.r.l.Y

def slow := S.body τ i S.r.l.g (S.dr i).l.g
def shadow := S.body τ i S.r.l.under (S.dr i).l.under

/-! ## An affine path representing the variation -/

def M (s : ℝ) : EnvFn := S.m + s • S.dm i
def R (s : ℝ) : Rep := S.r.rep + s • (S.dr i).rep
def Y (x : Sp) (s : ℝ) : Sp := S.r.l.Y x + s • (S.dr i).l.ξ x

def YA (y : Pad) (s : ℝ) : Pad := (S.Y i y.1 s, y.2)

@[simp] lemma M_zero : S.M i 0 = S.m := by simp [M]

@[simp] lemma R_zero : S.R i 0 = S.r.rep := by simp [R]

@[simp] lemma Y_zero (x) : S.Y i x 0 = S.r.l.Y x := by simp [Y]

@[simp] lemma YA_zero (y) : S.YA i y 0 = S.r.l.YA y := by
  rw [YA, Y_zero]; rfl

def spin (x : Sp) : Spin where
  p _ := S.p
  j s := (S.M i s (S.Y i x s), j2 (S.R i s).g (S.Y i x s))
  ξ s := jCov (S.R i s).φ (S.Y i x s)
  v s t := jFast (S.R i s).amp (S.Y i x s, t)
  q s := s • S.q i (S.Y i x s)

lemma Y_cd (x) : ContDiffAt ℝ ∞ (S.Y i x) 0 :=
  contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)

lemma Y_deriv (x) : HasDerivAt (S.Y i x) ((S.dr i).l.ξ x) 0 := by
  apply HasDerivAt.const_add
  simpa using (hasDerivAt_id' (0:ℝ)).smul_const ((S.dr i).l.ξ x)

lemma YA_deriv (y) : HasDerivAt (S.YA i y) ((S.dr i).l.ξA y) 0 :=
  (S.Y_deriv ..).prodMk (hasDerivAt_const ..)

/-- Regularity at a physical point, in every angle. -/
structure Clear (k : Option ℕ) (y : Sp) : Prop where
  q : ContDiffAt ℝ ∞ (S.q i) y
  g : Reduced.Good (S.r.l.g y)
  beat (t) : Reduced.Good (S.r.l.g y + S.p • S.r.w.amp (y, t))
  performs (t) : Performs (y, t) (S.M i) (S.dm i) (S.R i) (S.dr i).rep
  amp (s t) : ContDiffAt ℝ ∞ (S.R i s).amp (y, t)
  round (s) : Quads.Round k (fun t => (S.R i s).amp (y, t))

/-- Criterion at a reference point. -/
def Lit (k : Option ℕ) (x : Sp) : Prop :=
  ∀ᶠ y in 𝓝 (S.r.l.Y x), S.Clear i k y

variable {S i} {k : Option ℕ} {x : Sp}

namespace Lit

variable (h : S.Lit i k x)
include h

lemma clear : S.Clear i k (S.Y i x 0) := by
  rw [Y_zero]
  exact h.self_of_nhds

lemma good : Reduced.Good ((S.R i 0).g (S.Y i x 0)) := by
  rw [R_zero]
  exact h.clear.g

lemma beat (t) :
    Reduced.Good ((S.R i 0).g (S.Y i x 0) + S.p • (S.R i 0).amp (S.Y i x 0, t)) := by
  rw [R_zero]; exact h.clear.beat t

lemma proper : (S.spin i x).Proper k := by
  have hd := S.Y_cd i x
  have P := h.clear.performs 0
  have hd' := (contDiffAt_id.prodMk hd)
  refine ⟨contDiffAt_const, ?_, ?_, fun t => ?_, ?_, h.good, h.beat, ?_⟩
  · have H := P.settings.prodMk (P.field.jet reads_j2)
    exact H.cd.comp _ (f := fun s => (s, S.Y i x s)) hd'
  · exact (P.phase.jet reads_jCov).cd.comp _ (f := fun s => (s, S.Y i x s)) hd'
  · have a := (h.clear.performs t).amp.jet reads_jFast
    exact a.cd.comp (0, t) (f := fun u => (u.1, S.Y i x u.1, u.2)) (contDiffAt_fst.prodMk
      ((hd.comp (0, t) (f := Prod.fst) contDiffAt_fst).prodMk contDiffAt_snd))
  · exact contDiffAt_id.smul (h.clear.q.comp _ hd)
  · have H : ∀ᶠ y in 𝓝 (S.Y i x 0), S.Clear i k y := by rw [Y_zero]; exact h
    filter_upwards [hd.continuousAt.tendsto.eventually (eventually_eventually_nhds.2 H)]
      with s hs
    exact Quads.Round.jet (f := (S.R i s).amp)
      (hs.mono fun _ hz => hz.amp s) (hs.mono fun _ hz => hz.round s)

lemma phase : S.phase τ i x = (S.spin i x).phase τ := by
  suffices tap τ (fun s => eik (S.R i s) (S.Y i x s)) = S.phase τ i x from this.symm
  cases τ
  · rw [tap, ite_eq_right (by decide), R_zero, Y_zero]
    rfl
  · have d := ((h.clear.performs 0).eik h.good).walk (y := S.Y i x) (S.Y_deriv i x)
    rw [R_zero, Y_zero] at d
    exact d.deriv

lemma front (t) : (S.front τ i).1 (x,t) = (S.spin i x).pulse τ t := by
  symm
  change tap τ (fun s => del S.p (S.M i s) (S.R i s) (S.YA i (x,t) s) -
    s • (S.q i ∘ Prod.fst) (S.YA i (x,t) s)) = _
  cases τ
  · rw [tap, ite_eq_right (by decide), R_zero, M_zero, YA_zero, zero_smul, sub_zero]
    rfl
  · have v := (h.clear.performs t).del S.p h.good (h.beat t)
    have d := v.walk_sub (y := S.YA i (x,t)) (S.YA_deriv ..)
      (h.clear.q.comp (S.YA i (x,t) 0) (f := Prod.fst) contDiffAt_fst)
    rw [R_zero, M_zero, YA_zero] at d
    exact d.deriv

lemma mean : S.mean τ i x = (S.spin i x).mean τ :=
  congrArg circleMean (funext (h.front τ))

lemma wave (t) : S.wave τ i (x,t) = (S.spin i x).wave τ t :=
  congrArg₂ (· - ·) (h.front τ t) (h.mean τ)

lemma slow [Reduced.ReducedAPI] : S.slow τ i x = (S.spin i x).slow τ := by
  symm
  unfold Spin.slow Spin.slowPath
  rw [Reduced.qform_one]
  change tap τ (fun s => ress (S.M i s) (S.R i s).g (S.Y i x s) - s • S.q i (S.Y i x s)) = _
  cases τ
  · rw [tap, ite_eq_right (by decide), R_zero, M_zero, Y_zero, zero_smul, sub_zero]
    rfl
  · have P := h.clear.performs 0
    have d := (P.settings.ress P.field h.good).walk_sub (y := S.Y i x) (S.Y_deriv ..) h.clear.q
    rw [R_zero, M_zero, Y_zero] at d
    exact d.deriv

end Lit

/-- Neither the background nor the variation oscillates in this germ. -/
def Quiet (S : Folio θ) (i : Bool) (x : Sp) : Prop :=
  ∀ᶠ y in 𝓝 (S.r.l.Y x), ∀ t, S.r.w.amp (y, t) = 0 ∧ (S.dr i).w.amp (y, t) = 0

lemma quiet_amp {s : ℝ} (h : ∀ᶠ y in 𝓝 (S.Y i x s),
    ∀ t, S.r.w.amp (y, t) = 0 ∧ (S.dr i).w.amp (y, t) = 0)
    (t) : (S.spin i x).v s t = 0 := by
  have hd : (S.R i s).amp =ᶠ[𝓝 (S.Y i x s, t)] 0 := by
    filter_upwards [continuousAt_fst.tendsto.eventually h] with z hz
    change S.r.w.amp (z.1,z.2) + s • (S.dr i).w.amp (z.1,z.2) = 0
    rw [(hz z.2).1, (hz z.2).2, smul_zero, add_zero]
  exact (jFast_congr hd).trans (jFast_zero _)

lemma Quiet.v (h : S.Quiet i x) (t) :
    (fun s => (S.spin i x).v s t) =ᶠ[𝓝 0] fun _ => 0 := by
  have hy := (S.Y_cd i x).continuousAt.tendsto
  rw [Y_zero] at hy
  exact (hy.eventually (eventually_eventually_nhds.2 h)).mono fun _ hz => quiet_amp hz t

lemma Lit.wave_quiet (h : S.Lit i k x) (hv : S.Quiet i x) (t) :
    S.wave τ i (x,t) = 0 :=
  (h.wave τ t).trans ((Spin.quiet hv.v τ).2 t)

lemma Lit.mean_quiet [Reduced.ReducedAPI] (h : S.Lit i k x) (hv : S.Quiet i x) :
    S.mean τ i x = S.slow τ i x := by
  rw [h.mean, h.slow]
  exact (Spin.quiet hv.v τ).1

variable (S)

structure Legal (B : Board θ) (z : ℂ) : Prop where
  scroll : B.ScrollProper S.r
  pair : B.ScrollPair S.r.l z S.dr
  now : IsOpen (B.now S.r.l)
  g : ∀ y ∈ B.now S.r.l, Reduced.Good (S.r.l.g y)
  beat : ∀ y ∈ B.now S.r.l, ∀ t, Reduced.Good (S.r.l.g y + S.p • S.r.w.amp (y, t))
  m : ContDiff ℝ ∞ S.m
  dm (i : Bool) : ContDiff ℝ ∞ (S.dm i)
  q (i : Bool) : ContDiff ℝ ∞ (S.q i)
  echo : Function.Periodic S.m (tx B.P 0)
  echo_d : Repeats z (tx B.P 0) Set.univ S.dm
  echo_q : Repeats z (tx B.P 0) Set.univ S.q

def Degree (B : Board θ) (k : Option ℕ) : Prop :=
  ∀ y ∈ B.now S.r.l, ∀ n ∈ k, Trig n (fun t => S.r.w.amp (y,t)) ∧
    ∀ i, Trig n (fun t => (S.dr i).w.amp (y,t))

variable {S} {B : Board θ} {z : ℂ}

private lemma round_of_flash {l} {w} (h : B.Flash l w) {y} (hy : y ∈ B.now l)
    (hk : ∀ n ∈ k, Trig n (fun t => w.amp (y,t))) :
    Quads.Round k (fun t => w.amp (y,t)) :=
  ⟨continuous_iff_continuousAt.2 fun t =>
    (h.amp _ hy t).continuousAt.comp (f := fun s => (y,s))
      (continuousAt_const.prodMk continuousAt_id),
    (h.circular _ hy).1, (h.circular _ hy).2, hk⟩

private lemma round_combine {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f g : ℝ → E} (h : Quads.Round k f) (j : Quads.Round k g) (s : ℝ) :
    Quads.Round k (fun t => f t + s • g t) :=
  (h.prodMk j).map ((ContinuousLinearMap.fst ..) + s • (ContinuousLinearMap.snd ..))

lemma Legal.clear (h : S.Legal B z) (hk : S.Degree B k) (i) {y} (hy : y ∈ B.now S.r.l) :
    S.Clear i k y where
  q := (h.q i).contDiffAt
  g := h.g _ hy
  beat := h.beat _ hy
  performs t := {
    settings := .affine h.m.contDiffAt (h.dm i).contDiffAt
    field := .affine (h.scroll.lilt.lit.g _ hy) ((h.pair.lilt.lit i).g _ hy)
    amp := .affine (h.scroll.flash.amp _ hy t) ((h.pair.flash i).amp _ hy t)
    phase := .affine (h.scroll.flash.φ _ hy) ((h.pair.flash i).φ _ hy)
  }
  amp s t := (h.scroll.flash.amp _ hy t).add (((h.pair.flash i).amp _ hy t).const_smul s)
  round s := round_combine
    (round_of_flash h.scroll.flash hy fun _ hn => (hk _ hy _ hn).1)
    (round_of_flash (h.pair.flash i) hy fun _ hn => (hk _ hy _ hn).2 _) s

lemma Legal.lit_degree (h : S.Legal B z) (hk : S.Degree B k) (i) (hx : x ∈ B.E) :
    S.Lit i k x :=
  (h.now.eventually_mem ⟨_, hx, rfl⟩).mono fun _ => h.clear hk i

lemma Legal.lit (h : S.Legal B z) (i) (hx : x ∈ B.E) : S.Lit i none x :=
  h.lit_degree (by simp [Degree]) i hx

end Folio

/-! ## Covariance

The same calculation handles Floquet translation and reflection
(i.e., testing with an angular shift of π).
-/

section

variable {X E F : Type} [NormedAddCommGroup X] [NormedAddCommGroup E] [NormedAddCommGroup F]
variable [NormedSpace ℝ E] [NormedSpace ℝ F]

structure Slides (z : ℂ) (x v : X) (f g : X → E) (df dg : Duo (X → E)) : Prop where
  eq : (fun y => g (y+v)) =ᶠ[𝓝 x] f
  turn : ∀ᶠ y in 𝓝 x, Turns z (fun i => df i y) (fun i => dg i (y+v))

namespace Slides

variable {z : ℂ} {x v : X} {f g : X → E} {df dg : Duo (X → E)}

lemma const {a b : E} (h : b = a) : Slides z x v (fun _ => a) (fun _ => b) 0 0 :=
  ⟨.of_forall fun _ => h, .of_forall fun _ => .zero⟩

lemma prodMk {f' g' : X → F} {df' dg' : Duo (X → F)} (h : Slides z x v f g df dg)
    (k : Slides z x v f' g' df' dg') :
    Slides z x v (fun y => (f y, f' y)) (fun y => (g y, g' y))
      (fun i y => (df i y, df' i y)) (fun i y => (dg i y, dg' i y)) :=
  ⟨(h.eq.and k.eq).mono fun _ H => Prod.ext H.1 H.2,
    (h.turn.and k.turn).mono fun _ H => H.1.prodMk H.2⟩

lemma map (h : Slides z x v f g df dg) (u : E → F) :
    Slides z x v (u ∘ f) (u ∘ g)
      (fun i y => fderiv ℝ u (f y) (df i y))
      (fun i y => fderiv ℝ u (g y) (dg i y)) where
  eq := h.eq.mono fun _ => congrArg u
  turn := by
    filter_upwards [h.eq, h.turn] with y e hy
    rw [e]
    exact hy.clm _

lemma amend (h : Slides z x v f g df dg) {u w : Duo (X → E)}
    (hu : ∀ᶠ y in 𝓝 x, Turns z (fun i => u i y) (fun i => w i (y+v))) :
    Slides z x v f g (df - u) (dg - w) :=
  ⟨h.eq, (h.turn.and hu).mono fun _ H => H.1.sub H.2⟩

lemma wider (h : Slides z x v f g df dg) (t a : ℝ) :
    Slides z (x,t) (v,a) (f ∘ Prod.fst) (g ∘ Prod.fst)
      (fun i => df i ∘ Prod.fst) (fun i => dg i ∘ Prod.fst) :=
  have he : Tendsto Prod.fst (𝓝 (x,t)) (𝓝 x) := continuousAt_fst.tendsto
  ⟨he.eventually h.eq, he.eventually h.turn⟩

variable [NormedSpace ℝ X]
variable {op : (X → E) → X → F}

lemma jet_step (hr : ReadsJet op) (hf : ContDiffAt ℝ 2 f x)
    (h : (fun y => g (y+v)) =ᶠ[𝓝 x] f) :
    op g (x+v) = op f x := by
  have hg' := hf.congr_of_eventuallyEq h
  have hg : ContDiffAt ℝ 2 g (x+v) := by
    have hd : ContDiffAt ℝ 2 (fun y => y - v) (x+v) := contDiffAt_id.sub contDiffAt_const
    have he : ContDiffAt ℝ 2 (fun y => g (y+v)) (x + v - v) := by simpa
    simpa only [Function.comp_def, sub_add_cancel] using
      he.comp _ (f := fun y => y - v) hd
  obtain ⟨L, hL⟩ := hr
  rw [hL hg, hL hf, ← fullJet_congr h]
  unfold fullJet
  rw [show fderiv ℝ (fun y => g (y+v)) = fun y => fderiv ℝ g (y+v) from
    funext fun _ => fderiv_comp_add_right _, fderiv_comp_add_right]

lemma jet (h : Slides z x v f g df dg) (hr : ReadsJet op)
    (hf : ContDiffAt ℝ ∞ f x) (hd : ∀ i, ContDiffAt ℝ ∞ (df i) x) :
    Slides z x v (op f) (op g) (fun i => op (df i)) (fun i => op (dg i)) := by
  have evt {u : X → E} (hu : ContDiffAt ℝ ∞ u x) :
      ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 u y :=
    (hu.of_le (by decide)).eventually (by decide)
  constructor
  · filter_upwards [evt hf, eventually_eventually_nhds.2 h.eq] with y u e
    exact jet_step hr u e
  · filter_upwards [evt (hd false), evt (hd true), eventually_eventually_nhds.2 h.turn]
      with y u w e
    intro i
    set a := (Duo.key i * z).re
    set b := (Duo.key i * z).im
    have eg : (fun y => dg i (y+v)) =ᶠ[𝓝 y] a • df false - b • df true :=
      e.mono fun _ k => (k i).trans (zMix_def ..)
    have ha : ContDiffAt ℝ 2 (a • df false) y := u.const_smul a
    have hb : ContDiffAt ℝ 2 (b • df true) y := w.const_smul b
    rw [zMix_def]
    refine (jet_step hr (ha.sub hb) eg).trans ?_
    exact (hr.sub ha hb).trans (congrArg₂ (· - ·) (hr.smul u _) (hr.smul w _))

lemma arrive {τ : Bool} (hz : τ = false → z = 1)
    (h : Slides z x v f g df dg)
    {y : X} (hy : y = x + v) {dx dy : Duo X} (hd : Turns z dx dy) :
    Turns z
      (fun i => if τ then df i x + fderiv ℝ f x (dx i) else f x)
      (fun i => if τ then dg i y + fderiv ℝ g y (dy i) else g y) := by
  subst y
  cases τ
  · rw [hz rfl, turns_one]
    exact fun _ => h.eq.self_of_nhds
  · have e : fderiv ℝ g (x+v) = fderiv ℝ f x :=
      (fderiv_comp_add_right v).symm.trans h.eq.fderiv_eq
    rw [e]
    exact h.turn.self_of_nhds.add (hd.clm _)

end Slides
end

namespace Folio

def ug (S : Folio θ) (i) := (S.dr i).l.g
def ux (S : Folio θ) (x) (i) := (S.dr i).l.ξ x
def up (S : Folio θ) (i) := (S.dr i).w.φ
def ua (S : Folio θ) (i) := (S.dr i).w.amp

variable (S T : Folio θ) (z : ℂ) (x y v : Sp) (a : ℝ)

structure Change : Prop where
  p : T.p = S.p
  step : T.r.l.Y y = S.r.l.Y x + v
  motion : Turns z (S.ux x) (T.ux y)
  settings : Slides z (S.r.l.Y x) v S.m T.m S.dm T.dm
  q : ∀ᶠ u in 𝓝 (S.r.l.Y x), Turns z (fun i => S.q i u) (fun i => T.q i (u+v))
  field : Slides z (S.r.l.Y x) v S.r.l.g T.r.l.g S.ug T.ug
  phaseDiff : Slides z (S.r.l.Y x) v S.r.w.φ T.r.w.φ S.up T.up
  amp (t) : Slides z (S.r.l.Y x, t) (v, a) S.r.w.amp T.r.w.amp S.ua T.ua

variable {S T z x y v a}

namespace Change

variable {B : Board θ} {w : ℂ}
variable (h : S.Change T z x y v a)
variable (hs : S.Legal B w) (hx : x ∈ B.E) {τ : Bool} (hz : τ = false → z = 1)

include h hs hx hz

lemma phase : Turns z (fun i => S.phase τ i x) (fun i => T.phase τ i y) := by
  have hm : S.r.l.Y x ∈ B.now S.r.l := ⟨_, hx, rfl⟩
  have r : ReadsJet (grad (n := 4) (E := ℝ)) :=
    ReadsJet.pi fun i => ReadsJet.first (Pi.single i 1)
  have hp := h.phaseDiff.jet r (hs.scroll.flash.φ _ hm)
    (fun i => (hs.pair.flash i).φ _ hm)
  have e := ((h.field.prodMk hp).map GlobalK.eik).arrive hz h.step h.motion
  cases τ <;> exact e

omit hz in
private lemma args (t) : Slides z (S.r.l.Y x, t) (v, a)
    (delArgs S.p S.m S.r.rep) (delArgs T.p T.m T.r.rep)
    (fun i => delArgs 0 (S.dm i) (S.dr i).rep) (fun i => delArgs 0 (T.dm i) (T.dr i).rep) := by
  have hm : S.r.l.Y x ∈ B.now S.r.l := ⟨_, hx, rfl⟩
  have hg := h.field.jet reads_j2 (hs.scroll.lilt.lit.g _ hm)
    (fun i => (hs.pair.lilt.lit i).g _ hm)
  have hp := h.phaseDiff.jet reads_jCov (hs.scroll.flash.φ _ hm)
    (fun i => (hs.pair.flash i).φ _ hm)
  have hu := (h.amp t).jet reads_jFast (hs.scroll.flash.amp _ hm t)
    (fun i => (hs.pair.flash i).amp _ hm t)
  have hj := (Slides.const h.p).prodMk (h.settings.prodMk hg)
  exact (hj.wider t a).prodMk ((hp.wider t a).prodMk hu)

lemma front (t) : Turns z (fun i => (S.front τ i).1 (x,t))
    (fun i => (T.front τ i).1 (y,t+a)) := by
  have hs' := (h.args hs hx t).map Reduced.qform.Del
  have hd : Tendsto Prod.fst (𝓝 (S.r.l.Y x, t)) (𝓝 (S.r.l.Y x)) :=
    continuousAt_fst.tendsto
  have hs'' := hs'.amend (u := fun i => S.q i ∘ Prod.fst) (w := fun i => T.q i ∘ Prod.fst)
    (hd.eventually h.q)
  have he : (T.r.l.Y y,t+a) = (S.r.l.Y x,t) + (v,a) := Prod.ext h.step rfl
  have e := hs''.arrive hz he (h.motion.prodMk Turns.zero)
  cases τ <;> exact e

lemma mean : Turns z (fun i => S.mean τ i x) (fun i => T.mean τ i y) := by
  let f i t := (S.spin i x).pulse τ (t + -a)
  let g i t := (T.front τ i).1 (y,t)
  have hs' : Turns z f g := Turns.pi fun t =>
    (h.front hs hx hz (t + -a)).congr (fun i => (hs.lit i hx).front τ _)
      (fun i => by rw [neg_add_cancel_right])
  have hv (i) : Continuous (f i) :=
    ((hs.lit i hx).proper.pulse τ).comp (continuous_id.add continuous_const)
  have k := hs'.via (p := Continuous) (f := circleMean) hv
    (fun _ _ hf hg => circleMean_sub hf hg)
    (fun _ _ hf => ⟨continuous_const.smul hf, circleMean_smul ..⟩)
  refine k.congr (fun i => ?_) (fun _ => rfl)
  rw [(hs.lit i hx).mean]
  exact circleMean_add_right ((hs.lit i hx).proper.periodic τ) _

lemma wave (t) : Turns z (fun i => S.wave τ i (x,t))
    (fun i => T.wave τ i (y,t+a)) :=
  (h.front hs hx hz t).sub (h.mean hs hx hz)

end Change

private lemma from_echo {X F : Type} [NormedAddCommGroup X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x v : X} {U : Set X} {f : X → F} {df : Duo (X → F)}
    (hx : U ∈ 𝓝 x) (hf : Repeats 1 v U (fun _ => f)) (hd : Repeats z v U df) :
    Slides z x v f f df df :=
  ⟨mem_of_superset hx (fun _ hy => turns_one.mp (hf _ hy) false),
    mem_of_superset hx fun _ => hd _⟩

namespace Legal

variable {B : Board θ}
variable (h : S.Legal B z)
include h

private lemma step (x) : S.r.l.Y (x + tx B.P 0) = S.r.l.Y x + tx B.P 0 := by
  change _ + S.r.l.ξ _ = (_ + S.r.l.ξ _) + _
  rw [show S.r.l.ξ (x+tx B.P 0) = _ from turns_one.mp (h.scroll.lilt.echo.ξ x trivial) false]
  dsimp only [id]
  exact add_right_comm ..

private lemma m_slides (x) : Slides z x (tx B.P 0) S.m S.m S.dm S.dm :=
  ⟨.of_forall h.echo, .of_forall fun _ => h.echo_d _ trivial⟩

lemma change (hx : x ∈ B.E) : S.Change S z x (x + tx B.P 0) (tx B.P 0) 0 := by
  have hn := h.now.mem_nhds (x := S.r.l.Y x) ⟨_, hx, rfl⟩
  exact {
    p := rfl
    step := h.step x
    motion := h.pair.lilt.echo.ξ x trivial
    settings := h.m_slides _
    q := .of_forall fun _ => h.echo_q _ trivial
    field := from_echo hn h.scroll.lilt.echo.g h.pair.lilt.echo.g
    phaseDiff := from_echo hn h.scroll.wave_echo.φ h.pair.wave_echo.φ
    amp t := from_echo (continuousAt_fst.preimage_mem_nhds hn) h.scroll.wave_echo.amp
      h.pair.wave_echo.amp
  }

variable {τ : Bool} (hz : τ = false → z = 1)
include hz

lemma phase : Repeats z (tx B.P 0) B.E (S.phase τ) :=
  fun _ hx => (h.change hx).phase h hx hz

lemma mean : Repeats z (tx B.P 0) B.E (S.mean τ) :=
  fun _ hx => (h.change hx).mean h hx hz

lemma wave : Repeats z (tx B.P 0, 0) (padded B.E) (S.wave τ) :=
  fun y hy => (h.change (x := y.1) hy).wave h hy hz _

lemma shadow : Repeats z (tx B.P 0) Set.univ (S.shadow τ) := by
  intro x _
  have hu := from_echo (x := S.r.l.Y x) univ_mem h.scroll.lilt.echo.under h.pair.lilt.echo.under
  have hg := hu.jet reads_j2 h.scroll.lilt.lit.under.contDiffAt
    (fun i => (h.pair.lilt.lit i).under.contDiffAt)
  have hf := ((h.m_slides _).prodMk hg).map Reduced.form.resid
  have hd := hf.amend (u := S.q) (w := S.q) (.of_forall fun _ => h.echo_q _ trivial)
  have e := hd.arrive hz (h.step x) (h.pair.lilt.echo.ξ x trivial)
  cases τ <;> exact e

end Legal
end Folio

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior
