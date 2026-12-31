module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SphereAdiaFrozen
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Constraint propagation for radial solutions

`Constraint.propagate` turns the three leftover constraints (Balances)
at a point into the full radial system on a connected interval.
We derive a moment identity from the Vlasov equation and use this to
compute a closed linear ODE for three constraint errors.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Adia.Constraint

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Topology ContDiff FastInstances

/-! ## Constraint propagation -/

open SmoothBranching.Extensions
open scoped RealArith

private lemma swap {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x e d : E} {s a : ℝ} {γ η v : ℝ → E}
    (hf : ContDiffAt ℝ 2 f x)
    (hγ : HasDerivAt γ e s) (hv : HasDerivAt v d s)
    (hη : HasDerivAt η (v s) 0) (hx : γ s = x) (hy : η 0 = x)
    (ha : HasDerivAt (fun t => fderiv ℝ f (η t) e) a 0) :
    HasDerivAt (fun t => fderiv ℝ f (γ t) (v t)) (a + fderiv ℝ f x d) s := by
  have h := ((hf.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero).hasFDerivAt
  have eq := ha.unique (((show HasFDerivAt _ (fderiv ℝ (fderiv ℝ f) x) (η 0) from
    hy.symm ▸ h).comp_hasDerivAt 0 hη).clm_apply (hasDerivAt_const 0 e))
  simp only [map_zero, add_zero] at eq
  subst x
  rw [eq, hf.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]) (v s) e]
  exact (h.comp_hasDerivAt s hγ).clm_apply hv

private def prim (p : Pulse) (n : ℕ) (w : ((ℝ × ℝ) × ℝ)) : ℝ :=
  (∫ u in (0:ℝ)..w.2, u^n * p.gas (w.1,u)^2) / 2

variable {p : Pulse} {t : ℝ × ℝ}

private lemma two : (↑(2:ℕ) : ℕ∞ω) ≠ 0 := by decide

private lemma cd_prim (h : p.Regular 2 t) (n : ℕ) (u : ℝ) :
    ContDiffAt ℝ 2 (prim p n) (t,u) := by
  let f (x : ((ℝ × ℝ) × ℝ) × ℝ) := x.2^n * p.gas (x.1.1,x.2)^2
  refine (ContDiffAt.integral (r₀ := f) contDiffAt_const contDiffAt_snd
    (fun v _ => ?_) (by decide)).div_const _
  have cg : ContDiffAt ℝ 2 p.gas (t,v) := h.cd_gas v
  exact (contDiffAt_snd.pow _).mul ((cg.comp ((t,u),v) (contDiffAt_fst.fst.prodMk contDiffAt_snd)).pow _)

private lemma du_prim (h : p.Regular 2 t) (n : ℕ) (u : ℝ) :
    HasDerivAt (fun v => prim p n (t,v)) (u^n * p.gas (t,u)^2 / 2) u := by
  have c : Continuous (fun v => v^n * p.gas (t,v)^2) :=
    continuous_iff_continuousAt.mpr fun v =>
      (continuousAt_id.pow _).mul (((h.cd_gas v).continuousAt.comp
        (f := fun v => (t,v)) (continuousAt_const.prodMk continuousAt_id)).pow _)
  exact (intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 u)
    (c.stronglyMeasurableAtFilter ..) c.continuousAt).div_const _

private def T (p : Pulse) (t w : ℝ × ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  fderiv ℝ (prim p n) (t,u) (w,0)

private def beam (t w : ℝ × ℝ) (r : ℝ) := t + r • w

private lemma beam_zero (t w) : beam t w 0 = t := by simp [beam]

private lemma dbeam (t w) : HasDerivAt (beam t w) w 0 :=
  (((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add t).congr_deriv (one_smul ℝ w)

private lemma ev_beam (t w) : Tendsto (beam t w) (𝓝 0) (𝓝 t) := by
  simpa only [beam_zero] using (dbeam t w).continuousAt.tendsto

private lemma diff_beam {f : Data} (hf : DifferentiableAt ℝ f t) (w) :
    HasDerivAt (fun r => f (beam t w r)) (fderiv ℝ f t w) 0 :=
  HasFDerivAt.comp_hasDerivAt _ (by rw [beam_zero]; exact hf.hasFDerivAt) (dbeam t w)

private lemma diff_plane {f : Gas} {u : ℝ} (hf : DifferentiableAt ℝ f (t,u)) (w) :
    HasDerivAt (fun r => f (beam t w r,u)) (fderiv ℝ f (t,u) (w,0)) 0 :=
  HasFDerivAt.comp_hasDerivAt _ (by rw [beam_zero]; exact hf.hasFDerivAt)
    ((dbeam t w).prodMk (hasDerivAt_const 0 u))

private lemma dT (h : ∀ᶠ s in 𝓝 t, p.Regular 2 s) (w) (n : ℕ) (u : ℝ) :
    HasDerivAt (T p t w n) (u^n * p.gas (t,u) * fderiv ℝ p.gas (t,u) (w,0)) u := by
  have hd := (((diff_plane ((h.self_of_nhds.cd_gas u).differentiableAt two) w).pow 2).const_mul
    (u^n)).div_const 2
  refine (swap (cd_prim h.self_of_nhds n u)
    ((hasDerivAt_const u t).prodMk (hasDerivAt_id' u)) (hasDerivAt_const u (w,(0:ℝ)))
    ((dbeam t w).prodMk (hasDerivAt_const 0 u)) rfl (by rw [beam_zero])
    (hd.congr_of_eventuallyEq ?_)).congr_deriv ?_
  · filter_upwards [(ev_beam t w).eventually h] with r hr
    exact (((cd_prim hr n u).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt u
      ((hasDerivAt_const u _).prodMk (hasDerivAt_id' u))).unique (du_prim hr n u)
  · simp only [beam_zero, map_zero, Nat.cast_ofNat, Nat.reduceSub]
    rarith

private lemma T_zero (h : p.Regular 2 t) (w) (n : ℕ) : T p t w n 0 = 0 :=
  (diff_plane ((cd_prim h n 0).differentiableAt (by decide)) w).unique
    (by simpa [prim] using hasDerivAt_const (0:ℝ) (0:ℝ))

variable {ν : ℝ}

private lemma transport (h : p.Along ν t) (u : ℝ) :
    fderiv ℝ p.gas (t,u) ((1,p.q t),0) + u/2 * fderiv ℝ p.gas (t,u) ((0,1),0) +
      (-2*p.k t*u) * fderiv ℝ p.gas (t,u) (0,1) = (ν + 2*p.k t)*p.gas (t,u) := by
  simpa only [map_add, map_smul, smul_eq_mul] using
    (congrArg (fderiv ℝ p.gas (t,u)) (show
      ((1,p.q t),0) + (u/2) • ((0,1),0) + (-2*p.k t*u) • (0,1) =
        ((1,p.q t + u/2), -2*p.k t*u) by ext <;> simp)).trans (h.transport u)

/-- Moment flux, by differentiating the identity on partial integrals. -/
private lemma flux (h : ∀ᶠ s in 𝓝 t, p.Regular 2 s) (ha : p.Along ν t) (n : ℕ) :
    p.K (p.μ n) t + Pulse.dy (p.μ (n+1)) t / 2 =
      (2*ν + 2*(1-n)*p.k t) * p.μ n t := by
  let B := 2*ν + 2*(1-n)*p.k t
  let res u := T p t (1,p.q t) n u + T p t (0,1) (n+1) u / 2 -
    B * prim p n (t,u) - p.k t * (u^(n+1) * p.gas (t,u)^2)
  have h0 := h.self_of_nhds
  have d (u) : HasDerivAt res 0 u := by
    have dg := ((h0.cd_gas u).differentiableAt two).hasFDerivAt.comp_hasDerivAt u
      ((hasDerivAt_const u t).prodMk (hasDerivAt_id' u))
    refine ((((dT h _ n u).add ((dT h _ (n+1) u).div_const 2)).sub
      ((du_prim h0 n u).const_mul B)).sub
        ((((hasDerivAt_id' u).pow (n+1)).mul (dg.pow 2)).const_mul _)).congr_deriv ?_
    simp only [B, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Pi.pow_apply,
      Nat.cast_ofNat, Nat.reduceSub, pow_succ, Function.comp_apply]
    rarith [transport ha u * (u^n * p.gas (t,u))]
  obtain ⟨Z',hz'⟩ := h0.support
  let Z := max 0 Z'
  have hz := hz'.mono fun _ hs => hs.mono (le_max_right 0 _)
  have eq i : p.μ i =ᶠ[𝓝 t] fun s => prim p i (s,Z) :=
    hz.mono fun _ hs => hs.μ_eq_interval (le_max_left ..) i
  have eT w i : fderiv ℝ (p.μ i) t w = T p t w i Z :=
    (diff_beam ((h0.cd_μ i).differentiableAt two) w).unique
      ((diff_plane ((cd_prim h0 i Z).differentiableAt (by decide)) w).congr_of_eventuallyEq
        ((eq i).comp_tendsto (ev_beam t w)))
  have g : p.gas (t,Z) = 0 := by
    by_contra hne
    exact lt_irrefl Z (hz.self_of_nhds Z hne).2
  obtain ⟨_,_,e⟩ := mvt res (fun _ => 0) 0 Z (fun u _ => d u)
  have e0 : res 0 = 0 := by simp [res, prim, T_zero h0]
  rw [Pulse.K, Pulse.dy, eT, eT, (eq n).eq_of_nhds]
  apply sub_eq_zero.mp
  rw [e0] at e
  simpa [res, B, g] using e

/-! Residual system. -/

private abbrev E := ℝ × ℝ × ℝ

private def pd (p : Pulse) (t : ℝ × ℝ) := (1 - 2*p.A t - p.C t)/2

private def defect (p : Pulse) (ν : ℝ) (t : ℝ × ℝ) : E :=
  (p.K p.R t - (p.P t - ν)*p.R t,
   p.K p.l t - p.k t*p.l t + pd p t,
   p.K p.P t + p.k t*p.P t + p.P t^2 - p.U t/4)

private def rhs (p : Pulse) (t : ℝ × ℝ) (z : E) : E :=
  (-p.l t*z.1 - p.R t*z.2.1,
   2*p.l t*z.2.1 - 2*p.R t*p.μ 0 t*z.1,
   -2*p.l t*z.2.2 - 2*p.P t*z.2.1 - p.R t*p.μ 1 t*z.1)

private lemma defect_zero :
    defect p ν t = 0 ↔ p.Balances ν t := by
  simp only [defect, pd, Prod.mk_eq_zero]
  constructor
  · intro h
    constructor <;> rarith [h]
  · rintro ⟨a,b,c⟩
    refine ⟨?_, ?_, ?_⟩ <;> rarith [a,b,c]

variable {s y : ℝ}

private def ray (p : Pulse) (t : ℝ × ℝ) := beam t (1,p.q t)

private lemma dK {f g : Data} {a : ℝ}
    (hq : HasDerivAt (fun r => p.q (s,r)) (-p.k (s,y)) y)
    (hf : ContDiffAt ℝ 2 f (s,y)) (he : Pulse.dy f =ᶠ[𝓝 (s,y)] g)
    (hd : HasDerivAt (fun r => g (ray p (s,y) r)) a 0) :
    HasDerivAt (fun r => p.K f (s,r)) (a - p.k (s,y)*g (s,y)) y := by
  apply (swap hf ((hasDerivAt_const y s).prodMk (hasDerivAt_id' y))
    ((hasDerivAt_const y 1).prodMk hq) (dbeam ..) rfl (beam_zero ..)
    (hd.congr_of_eventuallyEq (he.comp_tendsto (ev_beam ..)))).congr_deriv
  have e : ((0 : ℝ), -p.k (s,y)) = (-p.k (s,y)) • ((0,1) : ℝ × ℝ) := by simp
  rw [← he.eq_of_nhds, Pulse.dy, e, map_smul, smul_eq_mul]
  rarith

private lemma system
    (h : ∀ᶠ t in 𝓝 (s,y), p.Regular 2 t ∧ p.Along ν t) :
    HasDerivAt (fun r => defect p ν (s,r)) (rhs p (s,y) (defect p ν (s,y))) y := by
  obtain ⟨hc,ha⟩ := h.self_of_nhds
  have d {f : Data} (hf : ContDiffAt ℝ 2 f (s,y)) :
      HasDerivAt (fun r => f (s,r)) (Pulse.dy f (s,y)) y :=
    (hf.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt _
      ((hasDerivAt_const y s).prodMk (hasDerivAt_id' y))
  have dq := d hc.cd_q
  rw [ha.dy_q] at dq
  have dk := d hc.cd_k
  have dl := d hc.cd_l
  have dR := d hc.cd_R
  have dP := d hc.cd_P
  rw [ha.dy_k] at dk
  rw [ha.dy_l] at dl
  rw [ha.dy_R] at dR
  rw [ha.dy_P] at dP

  have dpd := (((((dl.const_mul 2).mul dP).const_mul 2).const_sub 1).sub
    ((dR.pow 2).mul (d (hc.cd_μ 1)))).div_const 2
  have dU := (dR.pow 2).mul (d (hc.cd_μ 2))

  have e {f : Data} (hf : ContDiffAt ℝ 2 f (s,y)) :
      HasDerivAt (fun r => f (ray p (s,y) r)) (p.K f (s,y)) 0 :=
    diff_beam (hf.differentiableAt (by decide)) _
  have el := e hc.cd_l
  have eR := e hc.cd_R
  have eP := e hc.cd_P
  have KR := dK (g := fun t => -p.l t * p.R t) dq hc.cd_R
    (h.mono fun _ ht => ht.2.dy_R) (el.neg.mul eR)
  have Kl := dK (g := fun t => p.l t^2 - p.D t) dq hc.cd_l
    (h.mono fun _ ht => ht.2.dy_l) ((el.pow 2).sub ((eR.pow 2).mul (e (hc.cd_μ 0))))
  have KP := dK (g := pd p) dq hc.cd_P (h.mono fun _ ht => ht.2.dy_P)
    ((((((el.const_mul 2).mul eP).const_mul 2).const_sub 1).sub
      ((eR.pow 2).mul (e (hc.cd_μ 1)))).div_const 2)
  have f0 := flux (h.mono fun _ ht => ht.1) ha 0
  have f1 := flux (h.mono fun _ ht => ht.1) ha 1
  rw [Nat.cast_zero, zero_add] at f0
  rw [Nat.cast_one, one_add_one_eq_two] at f1

  apply ((KR.sub ((dP.sub_const ν).mul dR)).prodMk
    (((Kl.sub (dk.mul dl)).add dpd).prodMk
      (((KP.add (dk.mul dP)).add (dP.pow 2)).sub (dU.div_const 4)))).congr_deriv
  simp only [rhs, defect, ray, beam_zero, pd, Pi.pow_apply, Pi.neg_apply,
    Nat.cast_ofNat, Nat.reduceSub, Pulse.A, Pulse.D, Pulse.C, Pulse.U, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · rarith
  · rarith [f0 * (p.R (s,y)^2)]
  · rarith [f1 * (p.R (s,y)^2)]

private lemma cd_rhs (h : p.Regular 2 (s,y)) (z : E) :
    ContDiffAt ℝ 1 (fun x : ℝ × E => rhs p (s,x.1) x.2) (y,z) := by
  have c {f : Data} (hf : ContDiffAt ℝ 2 f (s,y)) :
      ContDiffAt ℝ 1 (fun x : ℝ × E => f (s,x.1)) (y,z) :=
    (hf.of_le (by decide : (1 : ℕ∞ω) ≤ 2)).comp (f := fun x : ℝ × E => (s,x.1)) (y,z)
      (contDiffAt_const.prodMk contDiffAt_fst)
  have l := c h.cd_l
  have R := c h.cd_R
  have v := contDiffAt_snd (𝕜 := ℝ) (n := 1) (p := (y,z))
  exact (((l.neg.mul v.fst).sub (R.mul v.snd.fst))).prodMk
    ((((contDiffAt_const.mul l).mul v.snd.fst).sub
      (((contDiffAt_const.mul R).mul (c (h.cd_μ 0))).mul v.fst)).prodMk
        ((((contDiffAt_const.mul l).mul v.snd.snd).sub
          ((contDiffAt_const.mul (c h.cd_P)).mul v.snd.fst)).sub
            ((R.mul (c (h.cd_μ 1))).mul v.fst)))

public lemma propagate {I : Set ℝ} {a : ℝ} (hI : IsPreconnected I)
    (h : ∀ r ∈ I, ∀ᶠ t in 𝓝 (s,r), p.Regular 2 t ∧ p.Along ν t)
    (ha : a ∈ I) (hb : p.Balances ν (s,a)) (hy : y ∈ I) :
    p.Solves ν (s,y) := by
  let F (x : ℝ × E) := rhs p (s,x.1) x.2
  have zero : (odeC F).Sol (fun _ => 0) I := by
    refine fun r hr => ⟨cd_rhs (h r hr).self_of_nhds.1 _, ?_⟩
    have : F (r,0) = 0 := by ext <;> simp [F, rhs]
    rw [this]
    exact hasDerivWithinAt_const ..
  have sol : (odeC F).Sol (fun r => defect p ν (s,r)) I :=
    fun r hr => ⟨cd_rhs (h r hr).self_of_nhds.1 _, (system (h r hr)).hasDerivWithinAt⟩
  exact ⟨(h y hy).self_of_nhds.2, defect_zero.mp
    ((odeC_good F).unique hI sol zero ha (defect_zero.mpr hb) hy)⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Adia.Constraint
