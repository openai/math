module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectExteriorTNewtonAnsatz
import Mathlib.Analysis.Analytic.IsolatedZeros
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Pitch-area rank via tilt

Here we evaluate `test` (the pitch-area Wronskian test in the period variable).
On pure tilt the dependence on period is given simply by scaling. We use the
quartic ansatz and analyticity to conclude the Wronskian test is nonzero of
order six.

See `Thin.rank` for the application with small regular perturbations
(far-field terms little-oh of the sixth power of tilt).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace ADS.Ext.T.Newton
open Newton.Extensions
open scoped RealArith

open Filter Set Topology
open scoped ContDiff ComplexConjugate FastInstances FastInstances.Normed
open Complex (I)
open scoped Real

open Ultra

/-! ## Expansion with analytic remainders -/

private lemma analytic_error {t : Hy ℝ} (ht : Tiny t) (n : ℕ) {f : ℝ → ℝ}
    (hf : ContDiffAt ℝ ω f 0) (he : f t ≲ t^n) :
    ∃ h, ContDiffAt ℝ ω h 0 ∧ ∀ u, f u = u^n * h u := by
  induction n generalizing f with
  | zero => exact ⟨f,hf,fun u => by rw [pow_zero, one_mul]⟩
  | succ n ih =>
    have ht' := (ht.pow (n+1) (Nat.succ_ne_zero n)).tends
    have hz := (ht.tends.map_nhds hf.continuousAt).unique
      (he.trans_strict ht'.qsmall).qzero
    have hg : ContDiffAt ℝ ω (dslope f 0) 0 := by
      obtain ⟨_,hp⟩ := hf.analyticAt
      exact AnalyticAt.contDiffAt ⟨_,hp.has_fpower_series_dslope_fslope⟩
    have e (u : ℝ) : u * dslope f 0 u = f u := by
      simpa only [sub_zero, smul_eq_mul] using sub_smul_dslope_of_zero hz u
    have hge : dslope f 0 t ≲ t^n := by
      refine ((Bound.refl t⁻¹).mul he).congr (ht.ne.mono ?_) (ht.ne.mono ?_)
      · intro i hi; rw [← e, inv_mul_cancel_left₀ hi]
      · intro i hi; rw [pow_succ', inv_mul_cancel_left₀ hi]
    obtain ⟨h,hd,hk⟩ := ih hg hge
    exact ⟨h,hd,fun u => by rw [← e, hk, pow_succ', mul_assoc]⟩

def pfun (t : ℝ) := pitch (tilted t)
def afun (t : ℝ) := areaSlope (tiltPar t) (tilted t)
def c2 := √2 * (6/7)
def c4 := √2 * (-14331/5488)

lemma pfun_expansion : ∃ h, ContDiffAt ℝ ω h 0 ∧ h 0 = c4 ∧
    ∀ t, pfun t = √2 + c2*t^2 + t^4*h t := by
  obtain ⟨t,ht⟩ := tiny_exists
  have hf : ContDiffAt ℝ ω (fun t => pfun t - √2 * (1 + 6/7*t^2 - 14331/5488*t^4)) 0 :=
    (circle_safe.pitch_cd.ncomp tilted_cd tilted_zero).sub
      (contDiffAt_const.mul ((contDiffAt_const.add
        (contDiffAt_const.mul (contDiffAt_id.pow 2))).sub
        (contDiffAt_const.mul (contDiffAt_id.pow 4))))
  obtain ⟨h,hd,he⟩ := analytic_error ht 5 hf (Quartic.pitch_close ht.tends)
  refine ⟨fun t => c4 + t*h t, contDiffAt_const.add (contDiffAt_id.mul hd),
    by simp, fun u => ?_⟩
  unfold c2 c4
  rarith [he u]

private lemma afun_close {t : Hy ℝ} (ht : t ⇝₀ 0) :
    afun t - (1-12*t^2) ≲ t^4 := by
  have hp := ht.map tiltPar_tendsto
  let L : Hy ℝ := shear (tiltPar t) (tilted t)
  let V : Hy ℝ := vavgL (tilted t)
  have hL : L ⇝₀ 1 :=
    ((hp.prodMk (hp.map orbit_tendsto)).map_nhds circle_safe.shear_cd.continuousAt).qto
      circle_shear
  have h5 : t^5 ≲ t^4 := (ht.qfin.qml Bound.rfl).qto (.of_forall (pow_succ' ..).symm)
  have eL : L - (1+12*t^2) ≲ t^4 :=
    (((Quartic.shear_close ht).trans h5).add (Bound.rfl.const_mul (51/4))).qto
      (.of_forall <| by intro i; dsimp only [L]; rarith)
  have eV : V - 1 ≲ t^4 :=
    (((Quartic.vavg_close ht).trans h5).add (Bound.rfl.const_mul (93/8))).qto
      (.of_forall <| by intro i; dsimp only [V]; rarith)
  have hn := ((Near.const 1).sub ((Near.const 12).mul (ht.pow 2))).qfin
  have e : V - (1-12*t^2)*L ≲ t^4 :=
    ((eV.sub (hn.qml eL)).add (Bound.rfl.const_mul 144)).qto
      (.of_forall <| by intro i; rarith)
  refine (e.qmr (hL.inv one_ne_zero).qfin).qto
    ((hL.ev_ne (.const 0) one_ne_zero).mono ?_)
  intro i hi
  change _ = 1 * V / L - (1-12*t^2)
  rw [sub_mul, mul_assoc, mul_inv_cancel₀ hi, mul_one, one_mul, div_eq_mul_inv]

lemma afun_expansion : ∃ h, ContDiffAt ℝ ω h 0 ∧ h 0 = -12 ∧
    ∀ t, afun t = 1 + t^2*h t := by
  obtain ⟨t,ht⟩ := tiny_exists
  have hd : ContDiffAt ℝ ω afun 0 :=
    circle_good.toReady.area_cd.ncomp (tiltPar_cd.prodMk tilted_cd)
      (Prod.ext rfl tilted_zero)
  have hf : ContDiffAt ℝ ω (fun t => afun t - (1-12*t^2)) 0 :=
    hd.sub (contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_id.pow 2)))
  obtain ⟨h,hh,he⟩ := analytic_error ht 4 hf (afun_close ht.tends)
  exact ⟨fun t => -12 + t^2*h t, contDiffAt_const.add ((contDiffAt_id.pow 2).mul hh),
    by simp, fun u => by rarith [he u]⟩

/-! ## Period dependence by dilation

At tilt t and period parameter l, use the period-1 orbit for tilt l*t.
Multiply position and energy-width by l; velocity and Pinney-width
are unchanged.
-/

namespace Period

def factor (l : ℝ) : Fin 4 → ℝ := ![l, 1, 1, l]

def scale (l : ℝ) : Phase →L[ℝ] Phase :=
  ContinuousLinearMap.pi fun i => factor l i • Phase.slot i

def traceScale (l : ℝ) : Track →L[ℝ] Track :=
  along (scale l)

variable (l : ℝ) (x : Phase)

lemma slot (i : Fin 4) : scale l x i = factor l i • x i := rfl

lemma z : (scale l x).z = l * x.z := rfl

lemma n : (scale l x).n = x.n := one_smul ℝ _

lemma u : (scale l x).u = x.u :=
  congrArg Complex.re (one_smul ℝ (x 2))

lemma pu : (scale l x).pu = x.pu :=
  congrArg Complex.im (one_smul ℝ (x 2))

lemma v : (scale l x).v = l * x.v := Complex.smul_re ..

lemma pv : (scale l x).pv = l * x.pv := Complex.smul_im ..

lemma m : (scale l x).m = x.m := by unfold Phase.m; rw [n]

lemma freq : (scale l x).freq = x.freq := by unfold Phase.freq; rw [m,u]

lemma axis (h : x.Axis) : (scale l x).Axis := by
  intro i
  rw [slot, Complex.smul_im, h]
  exact mul_zero _

lemma scale_mk (p q : ℂ) (a b c d : ℝ) :
    scale l (Phase.mk p q a b c d) = Phase.mk (l*p) q a b (l*c) (l*d) :=
  Phase.ext (z ..) (n ..) (u ..) (pu ..) (v ..) (pv ..)

-- The infinitesimal dilation of states.

def gen : Phase →L[ℝ] Phase :=
  ContinuousLinearMap.id .. - scale 0

lemma linear : scale l x = x + (l-1) • gen x := by
  funext i
  change factor l i • x i = x i + (l-1) • (x i - factor 0 i • x i)
  rcases (show (factor l i = l ∧ factor 0 i = 0) ∨
    (factor l i = 1 ∧ factor 0 i = 1) from by
      fin_cases i
      · exact .inl ⟨rfl,rfl⟩
      · exact .inr ⟨rfl,rfl⟩
      · exact .inr ⟨rfl,rfl⟩
      · exact .inl ⟨rfl,rfl⟩) with h|h
  · rw [h.1, h.2, zero_smul, sub_zero, sub_smul, one_smul, add_sub_cancel]
  · rw [h.1, h.2, one_smul, sub_self, smul_zero, add_zero]

lemma trace_linear (y : Track) :
    traceScale l y = y + (l-1) • along gen y :=
  ContinuousMap.ext fun _ => linear ..

lemma trace_one (y : Track) : traceScale 1 y = y := by
  rw [trace_linear, sub_self, zero_smul, add_zero]

lemma gen_z : (gen x).z = x.z := by
  change x.z - (scale 0 x).z = _
  rw [z, Complex.ofReal_zero, zero_mul, sub_zero]

lemma dot_real_right (a b : ℂ) : dot a (l*b) = l * dot a b := by
  simp only [dot, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  rarith

lemma dot_real_left (a b : ℂ) : dot (l*a) b = l * dot a b := by
  rw [dot_comm, dot_real_right, dot_comm]

def par (t l : ℝ) := (pureBank t).par l

section
variable (t : ℝ) (hl : l ≠ 0)
include hl

lemma field : l * (par t l).g (scale l x) = (tiltPar (l*t)).g x := by
  unfold par tiltPar
  rw [pure_g, pure_g, z, map_mul, Complex.conj_ofReal, mul_inv,
    mul_sub, mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hl), Complex.ofReal_mul]

lemma rate : (par t l).r (scale l x) = (tiltPar (l*t)).r x := by
  unfold Param.r logRate
  rw [n, m, ← field l x t hl, dot_real_right]
  rw [show (tiltPar (l*t)).ell = 1 from rfl, one_mul]
  rfl

lemma bending : (par t l).b (scale l x) = (tiltPar (l*t)).b x := by
  unfold Param.b bend
  rw [n, m, ← field l x t hl, dot_real_right]
  rw [show (tiltPar (l*t)).ell = 1 from rfl, mul_one, mul_assoc]
  rfl

lemma stiffness : (par t l).q (scale l x) = (tiltPar (l*t)).q x := by
  unfold Param.q Newton.stiffness
  rw [m, ← field l x t hl, dot_real_right, dot_real_left]
  rw [show (tiltPar (l*t)).ell = 1 from rfl, show (par t l).ell = l from rfl]
  rarith

lemma slip : (par t l).slip (scale l x) = l * (tiltPar (l*t)).slip x := by
  unfold Param.slip
  rw [m, bending l x t hl, v, show (tiltPar (l*t)).ell = 1 from rfl,
    show (par t l).ell = l from rfl]
  rarith

lemma flow :
    scale l ((tiltPar (l*t)).flow x) = (par t l).flow (scale l x) := by
  have e : pin (scale l x) = pin x := by rw [pin, m, u]; rfl
  rw [Param.flow_mk, Param.flow_mk, scale_mk, u, pu, v, pv, n,
    e, rate l x t hl, stiffness l x t hl, bending l x t hl, ← field l x t hl,
    show (tiltPar (l*t)).ell = 1 from rfl, show (par t l).ell = l from rfl,
    Complex.ofReal_one, one_mul, one_mul, mul_left_comm I]
  congr 1
  rarith

lemma runs {y : Track} (h : Runs (tiltPar (l*t)) y) :
    Runs (par t l) (traceScale l y) :=
  let ⟨_, hf⟩ := h.motion
  ⟨⟨_, fun s => ((hf s).map (scale l)).change (flow l _ t hl)⟩,
    axis _ _ h.start_axis, axis _ _ h.finish_axis⟩

lemma shear_dilate {y : Track} (hy : Safe (tiltPar (l*t)) y)
    (hz : Safe (par t l) (traceScale l y)) :
    shear (par t l) (traceScale l y) = l * shear (tiltPar (l*t)) y := by
  rw [Quartic.shear_mean, Quartic.shear_mean, ← smul_eq_mul, ← map_smul]
  apply congrArg
  apply ContinuousMap.ext
  intro s
  rw [pack_eq hz.trSlip.cont.self_of_nhds, ContinuousMap.smul_apply,
    pack_eq hy.trSlip.cont.self_of_nhds]
  exact slip l (y s) t hl

lemma area_dilate {y : Track} (hy : Safe (tiltPar (l*t)) y)
    (hz : Safe (par t l) (traceScale l y)) :
    areaSlope (par t l) (traceScale l y) = l * areaSlope (tiltPar (l*t)) y := by
  have hv : vavgL (traceScale l y) = l * vavgL y := by
    change Quartic.mean (along Phase.vL (traceScale l y)) =
      l • Quartic.mean (along Phase.vL y)
    rw [← map_smul]
    exact congrArg _ (ContinuousMap.ext fun _ => v ..)
  unfold areaSlope
  rw [hv, shear_dilate l t hl hy hz, show (tiltPar (l*t)).ell = 1 from rfl,
    show (par t l).ell = l from rfl,
    mul_div_mul_left _ _ hl, one_mul, mul_div_assoc]

end

lemma pitch_dilate (y : Track) : pitch (traceScale l y) = pitch y :=
  have e : angle (traceScale l y) = angle y :=
    congrArg (fun f => prim (pack f)) (funext fun _ => freq ..)
  congrArg (fun a : Trail ℝ => a finish / π) e

def family (t l : ℝ) : Track :=
  traceScale l (tilted (l*t))

lemma family_one (t : ℝ) : family t 1 = tilted t := by
  rw [family, trace_one, one_mul]

lemma mul_limit (t : ℝ) : Tendsto (fun l => l*t) (𝓝 1) (𝓝 t) := by
  simpa only [id_eq, one_mul] using (tendsto_id (x := 𝓝 (1:ℝ))).mul
    (tendsto_const_nhds (x := t))

lemma family_limit {t : ℝ} (h : ContinuousAt tilted t) :
    Tendsto (family t) (𝓝 1) (𝓝 (tilted t)) := by
  have hy := h.tendsto.comp (mul_limit t)
  have hd := ((along gen).continuous.continuousAt.tendsto).comp hy
  have hs : Tendsto (fun l : ℝ => l-1) (𝓝 1) (𝓝 (1-1)) :=
    tendsto_id.sub tendsto_const_nhds
  have hc := hy.add (hs.smul hd)
  rw [sub_self, zero_smul, add_zero] at hc
  exact hc.congr (fun _ => (trace_linear ..).symm)

def P (t l : ℝ) := pfun (l*t)
def A (t l : ℝ) := l * afun (l*t)

lemma continues {t : ℝ} (h : ContinuousAt tilted t)
    (hg : ∀ᶠ v in 𝓝 t, Good (tiltPar v) (tilted v)) :
    ∀ᶠ l in 𝓝 1, Good (par t l) (family t l) ∧
      pitch (family t l) = P t l ∧ areaSlope (par t l) (family t l) = A t l := by
  have hp : Tendsto (par t) (𝓝 1) (𝓝 (tiltPar t)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [
    (hp.prodMk_nhds (family_limit h)).eventually hg.self_of_nhds.toReady.eventually,
    (mul_limit t).eventually hg,
    eventually_ne_nhds one_ne_zero
  ] with l hr hgood hl
  exact ⟨⟨hr, runs l t hl hgood.toRuns⟩,
    pitch_dilate .., area_dilate l t hl hgood.ok hr.ok⟩

lemma test_formula :
    ∀ᶠ t in 𝓝 (0:ℝ), test (tiltPar t, tilted t) = wr (P t) (A t) 1 := by
  filter_upwards [tilted_cd.eventually (by simp), tilted_good.eventually_nhds] with t hd hg
  exact hg.self_of_nhds.test_eq (family_limit hd.continuousAt)
    (continues hd.continuousAt hg)

/-- Also record the period direction at zero tilt. -/
lemma dilation :
    Tan 1 (fun l => orbit (par 0 l)) circle (along gen circle) := by
  have ht := family_limit tilted_cd.continuousAt
  rw [tilted_zero] at ht
  have hp : Tendsto (par 0) (𝓝 1) (𝓝 origin) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have he := ((hp.prodMk_nhds ht).prodMk_nhds tendsto_const_nhds).eventually circle_good.follow
  refine Tan.congr (f := fun l => circle + (l-1) • along gen circle) ?_ ?_
  · exact ⟨by simp, ((((hasDerivAt_id (1:ℝ)).sub_const 1).smul_const
      (along gen circle)).const_add circle).congr_deriv (one_smul ..)⟩
  · filter_upwards [he, continues tilted_cd.continuousAt tilted_good] with l h1 h2
    refine Eq.trans ?_ (h1 h2.1).symm
    rw [family, mul_zero, tilted_zero, trace_linear]

end Period

/-! ## Calculus up to third order -/

-- Store the derivatives at a point, with differentiability in a
-- neighborhood for the lower orders.

def Diff (s : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ᶠ t in 𝓝 s, DifferentiableAt ℝ f t

structure D2 (s : ℝ) (f : ℝ → ℝ) (a b c : ℝ) : Prop where
  value : f s = a
  diff : Diff s f
  next : Tan s (deriv f) b c

structure D3 (s : ℝ) (f : ℝ → ℝ) (a b c d : ℝ) : Prop where
  value : f s = a
  diff : Diff s f
  next : D2 s (deriv f) b c d

section
variable {s : ℝ} {f g : ℝ → ℝ} {a b c d x y z w : ℝ}

lemma Diff.mk {k : ℕ∞ω} (h : ContDiffAt ℝ k f s) (hk : 1 ≤ k) : Diff s f :=
  ((h.of_le hk).eventually (by simp)).mono fun _ ht => ht.differentiableAt one_ne_zero

lemma Diff.at_center (h : Diff s f) : DifferentiableAt ℝ f s :=
  (show ∀ᶠ t in 𝓝 s, DifferentiableAt ℝ f t from h).self_of_nhds

lemma Diff.congr (h : Diff s f) (he : f =ᶠ[𝓝 s] g) : Diff s g := by
  filter_upwards [h, he.symm.eventually_nhds] with _ h₁ h₂
  exact h₁.congr_of_eventuallyEq h₂

lemma Diff.eventually (h : Diff s f) : ∀ᶠ t in 𝓝 s, HasDerivAt f (deriv f t) t :=
  (show ∀ᶠ t in 𝓝 s, DifferentiableAt ℝ f t from h).mono fun _ h₁ => h₁.hasDerivAt

lemma D2.tan (h : D2 s f a b c) : Tan s f a b :=
  ⟨h.value,h.diff.at_center.hasDerivAt.congr_deriv h.next.value⟩

lemma D3.lower (h : D3 s f a b c d) : D2 s f a b c :=
  ⟨h.value,h.diff,h.next.tan⟩

namespace D2

lemma congr (h : D2 s f a b c) (he : f =ᶠ[𝓝 s] g) : D2 s g a b c :=
  ⟨he.symm.self_of_nhds.trans h.value, h.diff.congr he, h.next.congr he.deriv⟩

lemma as_eq (h : D2 s f a b c) (ha : a=x) (hb : b=y) (hc : c=z) :
    D2 s f x y z := by
  rw [← ha, ← hb, ← hc]
  exact h

lemma intro (he : f s = a) (hg : Tan s g b c)
    (hd : ∀ᶠ t in 𝓝 s, HasDerivAt f (g t) t) : D2 s f a b c :=
  ⟨he, hd.mono fun _ h => h.differentiableAt, hg.congr (hd.mono fun _ h => h.deriv.symm)⟩

lemma add (hf : D2 s f a b c) (hg : D2 s g x y z) :
    D2 s (fun t => f t + g t) (a+x) (b+y) (c+z) :=
  intro (congrArg₂ (· + ·) hf.value hg.value) (hf.next.add hg.next)
    ((hf.diff.eventually.and hg.diff.eventually).mono fun _ h => h.1.add h.2)

end D2

namespace D3

lemma congr (h : D3 s f a b c d) (he : f =ᶠ[𝓝 s] g) : D3 s g a b c d :=
  ⟨he.symm.self_of_nhds.trans h.value, h.diff.congr he, h.next.congr he.deriv⟩

lemma as_eq (h : D3 s f a b c d) (ha : a=x) (hb : b=y) (hc : c=z) (hd : d=w) :
    D3 s f x y z w := by
  rw [← ha, ← hb, ← hc, ← hd]
  exact h

lemma intro (he : f s = a) (hg : D2 s g b c d)
    (hd : ∀ᶠ t in 𝓝 s, HasDerivAt f (g t) t) : D3 s f a b c d :=
  ⟨he, hd.mono fun _ h => h.differentiableAt, hg.congr (hd.mono fun _ h => h.deriv.symm)⟩

lemma add (hf : D3 s f a b c d) (hg : D3 s g x y z w) :
    D3 s (fun t => f t + g t) (a+x) (b+y) (c+z) (d+w) :=
  intro (congrArg₂ (· + ·) hf.value hg.value) (hf.next.add hg.next)
    ((hf.diff.eventually.and hg.diff.eventually).mono fun _ h => h.1.add h.2)

end D3

lemma D2.mul (hf : D2 s f a b c) (hg : D2 s g x y z) :
    D2 s (fun t => f t * g t) (a*x) (b*x+a*y) (c*x+2*b*y+a*z) :=
  intro (congrArg₂ (· * ·) hf.value hg.value)
    (((hf.next.mul hg.tan).add (hf.tan.mul hg.next)).change (by rarith))
    ((hf.diff.eventually.and hg.diff.eventually).mono fun _ h => h.1.mul h.2)

lemma D3.mul (hf : D3 s f a b c d) (hg : D3 s g x y z w) :
    D3 s (fun t => f t * g t) (a*x) (b*x+a*y) (c*x+2*b*y+a*z) (d*x+3*c*y+3*b*z+a*w) :=
  intro (congrArg₂ (· * ·) hf.value hg.value)
    (((hf.next.mul hg.lower).add (hf.lower.mul hg.next)).as_eq rfl (by rarith) (by rarith))
    ((hf.diff.eventually.and hg.diff.eventually).mono fun _ h => h.1.mul h.2)

lemma D2.const (x : ℝ) : D2 s (fun _ => x) x 0 0 :=
  intro rfl (.const _) (Eventually.of_forall fun _ => hasDerivAt_const ..)

lemma D3.const (x : ℝ) : D3 s (fun _ => x) x 0 0 0 :=
  intro rfl (.const _) (Eventually.of_forall fun _ => hasDerivAt_const ..)

lemma D3.lmul (h : D3 s f a b c d) (x : ℝ) :
    D3 s (fun t => x * f t) (x*a) (x*b) (x*c) (x*d) :=
  ((const x).mul h).as_eq rfl (by rarith) (by rarith) (by rarith)

lemma D3.id : D3 s (fun t => t) s 1 0 0 :=
  intro rfl (.const _) (Eventually.of_forall fun _ => hasDerivAt_id ..)

lemma Tan.on (hf : Tan x f a b) (hg : Tan s g x y) :
    Tan s (fun t => f (g t)) a (b*y) := by
  obtain ⟨rfl,hg⟩ := hg
  exact ⟨hf.value,hf.deriv.comp _ hg⟩

lemma Diff.on (hf : Diff x f) (hg : Diff s g) (he : g s = x) :
    ∀ᶠ t in 𝓝 s, HasDerivAt (fun u => f (g u)) (deriv f (g t) * deriv g t) t := by
  subst x
  filter_upwards [hg.at_center.continuousAt.eventually hf.eventually, hg.eventually]
    with _ h₁ h₂
  exact h₁.comp _ h₂

lemma D2.on (hf : D2 x f a b c) (hg : D2 s g x y z) :
    D2 s (fun t => f (g t)) a (b*y) (c*y^2 + b*z) :=
  intro ((congrArg f hg.value).trans hf.value)
    (((hf.next.on hg.tan).mul hg.next).change (by rarith))
    (hf.diff.on hg.diff hg.value)

lemma D3.on (hf : D3 x f a b c d) (hg : D3 s g x y z w) :
    D3 s (fun t => f (g t)) a (b*y) (c*y^2 + b*z) (d*y^3 + 3*c*y*z + b*w) :=
  intro ((congrArg f hg.value).trans hf.value)
    (((hf.next.on hg.lower).mul hg.next).as_eq rfl (by rarith) (by rarith))
    (hf.diff.on hg.diff hg.value)

lemma deriv_cd (h : ContDiffAt ℝ ω f s) : ContDiffAt ℝ ω (deriv f) s :=
  (h.fderiv_right le_top).clm_apply (contDiffAt_const (c := 1))

lemma d2_cd (h : ContDiffAt ℝ ω f s) :
    D2 s f (f s) (deriv f s) (deriv (deriv f) s) :=
  ⟨rfl, .mk h le_top, ((deriv_cd h).differentiableAt (by simp)).hasDerivAt.ntan⟩

lemma d3_cd (h : ContDiffAt ℝ ω f s) :
    D3 s f (f s) (deriv f s) (deriv (deriv f) s) (deriv (deriv (deriv f)) s) :=
  ⟨rfl, .mk h le_top, d2_cd (deriv_cd h)⟩

lemma wr_eval (hf : D3 s f a b c d) (hg : D2 s g x y z) :
    wr f g s = b * (d*y - c*z) := by
  rw [wr, hf.next.value, hf.next.next.value, hf.next.next.deriv.deriv,
    hg.next.value, hg.next.deriv.deriv]

end

/-! ## The sixth-order test -/

namespace Period

def leading : ℝ :=
  (2*c2) * (24*c4 - (2*c2)*(-72))

lemma leading_pos : 0 < leading := by
  unfold leading c2 c4
  exact mul_pos (by rarith [one_lt_sqrt2]) (by rarith [one_lt_sqrt2])

-- Split off the terms through fourth order in pitch and through second
-- order in area slope. Higher derivatives in period are then tame.

structure Expansion (f g : ℝ → ℝ → ℝ) : Prop where
  pitch (t l : ℝ) :
    P t l = √2 + (t^2*c2)*l^2 + t^4*f t l
  area (t l : ℝ) :
    A t l = l + t^2*g t l
  p_zero (l : ℝ) : f 0 l = c4*l^4
  a_zero (l : ℝ) : g 0 l = -12*l^3
  p_reg : ContDiffAt ℝ ω (Function.uncurry f) (0,1)
  a_reg : ContDiffAt ℝ ω (Function.uncurry g) (0,1)

lemma expansion : ∃ f g, Expansion f g := by
  obtain ⟨f,hf,ef,p⟩ := pfun_expansion
  obtain ⟨g,hg,eg,a⟩ := afun_expansion
  refine ⟨fun t l => f (l*t) * l^4, fun t l => g (l*t) * l^3,
    ?_,?_,?_,?_,?_,?_⟩
  · intro t l; rw [P,p]; rarith
  · intro t l; rw [A,a]; rarith
  · intro l; simp [ef]
  · intro l; simp [eg]
  · exact (hf.ncomp (contDiffAt_snd.mul contDiffAt_fst) (mul_zero _)).mul (contDiffAt_snd.pow 4)
  · exact (hg.ncomp (contDiffAt_snd.mul contDiffAt_fst) (mul_zero _)).mul (contDiffAt_snd.pow 3)

def coeff (t p1 p2 p3 a1 a2 : ℝ) : ℝ :=
  (2*c2 + t^2*p1) * (p3*(1+t^2*a1) - (2*c2 + t^2*p2)*a2)

def coefAt (f g : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  coeff t (deriv (f t) 1) (deriv (deriv (f t)) 1) (deriv (deriv (deriv (f t))) 1)
    (deriv (g t) 1) (deriv (deriv (g t)) 1)

variable {f g : ℝ → ℝ → ℝ}

private lemma restrict_left {f : ℝ → ℝ → ℝ} {t : ℝ}
    (h : ContDiffAt ℝ ω (Function.uncurry f) (t,1)) :
    ContDiffAt ℝ ω (fun t => f t 1) t :=
  h.ncomp (f := fun t => (t,1)) (contDiffAt_id.prodMk contDiffAt_const) rfl

private lemma restrict_right {f : ℝ → ℝ → ℝ}
    (h : ContDiffAt ℝ ω (Function.uncurry f) (0,1)) :
    ∀ᶠ t in 𝓝 (0:ℝ), ContDiffAt ℝ ω (f t) 1 :=
  ((tendsto_id.prodMk_nhds tendsto_const_nhds).eventually (h.eventually (by simp))).mono
    fun t ht => ht.ncomp (f := fun l => (t,l)) (contDiffAt_const.prodMk contDiffAt_id) rfl

lemma Expansion.coef_cd (h : Expansion f g) : ContDiffAt ℝ ω (coefAt f g) 0 := by
  have f1 := cd_partial h.p_reg
  have f2 := cd_partial f1
  have g1 := cd_partial h.a_reg
  have t2 : ContDiffAt ℝ ω (fun t : ℝ => t^2) 0 := contDiffAt_id.pow 2
  exact (contDiffAt_const.add (t2.mul (restrict_left f1))).mul
    (((restrict_left (cd_partial f2)).mul
      (contDiffAt_const.add (t2.mul (restrict_left g1)))).sub
      ((contDiffAt_const.add (t2.mul (restrict_left f2))).mul
        (restrict_left (cd_partial g1))))

private lemma sq_d3 : D3 1 (fun l => l^2) 1 2 2 0 :=
  (((D3.id (s := 1)).mul D3.id).as_eq
    (by rarith) (by rarith) (by rarith) (by rarith)).congr
    (Eventually.of_forall fun _ => (sq _).symm)

lemma Expansion.coef_zero (h : Expansion f g) : coefAt f g 0 = leading := by
  have hf : D3 1 (f 0) c4 (4*c4) (12*c4) (24*c4) :=
    (((sq_d3.mul sq_d3).lmul c4).as_eq
      (by rarith) (by rarith) (by rarith) (by rarith)).congr
        (Eventually.of_forall fun l => by rw [h.p_zero]; rarith)
  have hg : D3 1 (g 0) (-12) (-36) (-72) (-72) :=
    (((sq_d3.mul D3.id).lmul (-12)).as_eq
      (by rarith) (by rarith) (by rarith) (by rarith)).congr
        (Eventually.of_forall fun l => by rw [h.a_zero]; rarith)
  unfold coefAt coeff leading
  rw [hf.next.next.deriv.deriv, hg.next.next.value]
  rarith

lemma Expansion.test_coef (h : Expansion f g) :
    ∀ᶠ t in 𝓝 (0:ℝ), test (tiltPar t, tilted t) = t^6 * coefAt f g t := by
  filter_upwards [test_formula, restrict_right h.p_reg, restrict_right h.a_reg]
    with t e hf hg
  have hp := (((D3.const √2).add (sq_d3.lmul (t^2*c2))).add
    ((d3_cd hf).lmul (t^4))).congr (Eventually.of_forall fun l => (h.pitch t l).symm)
  have ha := (D3.id.add ((d3_cd hg).lmul (t^2))).congr
    (Eventually.of_forall fun l => (h.area t l).symm)
  rw [e, wr_eval hp ha.lower]
  unfold coefAt coeff
  rarith

lemma test_limit {t : Hy ℝ} (ht : Tiny t) :
    test (tiltPar t, tilted t) / t^6 ⇝₀ leading := by
  obtain ⟨f,g,h⟩ := expansion
  refine ((ht.tends.map_nhds h.coef_cd.continuousAt).qto h.coef_zero).congr ?_
  exact ((ht.tends.ev h.test_coef).and ht.ne).mono fun e => by
    rw [e.1, mul_div_cancel_left₀ _ (pow_ne_zero _ e.2)]

end Period

/-! ## Invariance with the same field

E.g. the location of a source doesn't matter when its power is zero.
-/

lemma solve_congr {E F : Type} [NormedAddCommGroup F]
    {f g : E × F → F} {a b : E} (h : ∀ y, f (a,y) = g (b,y)) (c x : F) :
    solve f (a,c) x = solve g (b,c) x := by
  have he (y) : Nearest f (a,c) x y ↔ Nearest g (b,c) x y := by
    simp only [Nearest,h]
  by_cases hx : ∃ y, Nearest f (a,c) x y
  · obtain ⟨y,hy⟩ := hx
    exact hy.eq.trans ((he y).mp hy).eq.symm
  · have hx' : ¬∃ y, Nearest g (b,c) x y :=
      fun ⟨y,hy⟩ => hx ⟨y,(he y).mpr hy⟩
    rw [solve, solve, dite_eq_right hx, dite_eq_right hx']

section
variable {v w : World} (h : v.field = w.field) (l : ℝ) (x : Track)
include h

lemma dynamics_same : dynamics ((v,l),x) = dynamics ((w,l),x) := by
  simp only [dynamics, Param.flow, Param.g, Param.world, Param.ell, h]

lemma residual_same : residual ((v,l),x) = residual ((w,l),x) := by
  simp only [residual, dynamics_same h]

lemma branch_same : branch (v,l) x = branch (w,l) x :=
  solve_congr (residual_same h l) 0 x

lemma orbit_same : orbit (v,l) = orbit (w,l) :=
  branch_same h _ _

lemma lag_same : lag (v,l) x = lag (w,l) x := by
  simp only [lag, Param.slip, Param.b, Param.g, Param.world, Param.ell, h]

lemma shear_same : shear (v,l) x = shear (w,l) x := by
  simp only [shear, lag_same h]

lemma area_same : areaSlope (v,l) x = areaSlope (w,l) x := by
  simp only [areaSlope, shear_same h, Param.ell]

lemma test_same : test ((v,l),x) = test ((w,l),x) := by
  unfold test
  refine wr_congr (Eventually.of_forall ?_) (Eventually.of_forall ?_)
  · intro t
    exact congrArg pitch (branch_same h t x)
  · intro t
    change areaSlope (v,t) (branch (v,t) x) = areaSlope (w,t) (branch (w,t) x)
    rw [area_same h, branch_same h]

end

/-! ## Stability -/

/-- Regular regime: small parameters; far-field coefficients are even
little-oh of the sixth power of tilt. -/
structure Thin (b : Hy Bank) : Prop where
  tiny : Tiny b.tilt
  d : b.d ⇝₀ 0
  far : ‖b.a‖ ≺ b.tilt^6

def Bank.plain (b : Bank) : Bank := (b.tilt, b.d, 0)

lemma Bank.field_pure (b : Bank) : b.plain.world.field = (pureBank b.tilt).world.field :=
  funext fun _ =>
    ((World.field_blank ..).trans (Bank.field_plain ..)).trans
      ((World.field_blank ..).trans (Bank.field_plain ..)).symm

lemma orbit_plain (b : Bank) : orbit (b.plain.par 1) = tilted b.tilt :=
  orbit_same b.field_pure 1

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.StrictBound.qratio {x y : Hy ℝ} (h : x ≺ y) : x/y ⇝₀ 0 :=
  ((h.mul_bound (.refl y⁻¹) (h.nz.mono inv_ne_zero)).trans_bound
    (Bound.of_ev_eq (h.nz.mono fun h' => mul_inv_cancel₀ h'))).qzero.congr
      (.of_forall (div_eq_mul_inv ..).symm)

lemma Tiny.lower {x : Hy ℝ} (h : Tiny x) {m n : ℕ} (hm : m < n) : x^n ≺ x^m := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hm.le
  subst n
  have hk : k ≠ 0 := by omega
  have e := (Bound.refl (x^m)).mul_strict (h.pow k hk).tends.qsmall
    (h.ne.mono fun h' => pow_ne_zero _ h')
  exact (Bound.of_ev_eq (.of_forall (pow_add ..))).trans_strict
    (e.trans_bound (Bound.of_ev_eq (.of_forall (mul_one _))))

namespace Thin

variable {b : Hy Bank}

lemma far_tilt (h : Thin b) : ‖b.a‖ ≺ b.tilt :=
  (h.far.trans (h.tiny.lower (by decide : 1 < 6))).trans_bound
    (Bound.of_ev_eq (.of_forall (pow_one _)))

lemma far_small (h : Thin b) : ‖b.a‖ ≺ 1 :=
  h.far_tilt.trans h.tiny.tends.qsmall

lemma close (b : Hy Bank) : Close ‖b.a‖ b b.plain := by
  have ha : Close ‖b.a‖ b.a 0 := Bound.of_ev_eq (.of_forall (congrArg norm (sub_zero _)))
  exact (Close.refl _).pair ((Close.refl _).pair ha)

lemma plain (h : Thin b) : b.plain ⇝₀ (0:Bank) :=
  h.tiny.tends.prodMk (h.d.prodMk (.const _))

lemma tends (h : Thin b) : b ⇝₀ 0 :=
  (close b).near h.plain h.far_small

lemma par (h : Thin b) : b.par 1 ⇝₀ origin :=
  (h.tends.prodMk (.const _)).prodMk (.const _)

lemma regular (h : Thin b) : orbit (b.par 1) ⇝₀ circle :=
  h.par.map orbit_tendsto

lemma good (h : Thin b) : Ev (Good (b.par 1) (orbit (b.par 1))) :=
  h.par.ev orbit_good

lemma par_plain (h : Thin b) : b.plain.par 1 ⇝₀ origin :=
  (h.plain.prodMk (.const _)).prodMk (.const _)

lemma par_close (b : Hy Bank) : Close ‖b.a‖ (b.par 1) (b.plain.par 1) :=
  ((close b).pair (.refl _)).pair (.refl _)

lemma to_tilt (h : Thin b) : Close ‖b.a‖ (orbit (b.par 1)) (tilted b.tilt) :=
  ((par_close b).push h.par h.par_plain (orbit_cd.of_le le_top)).trans
    (.of_eq (.of_forall (orbit_plain _)))

lemma rank_limit (h : Thin b) :
    test (b.par 1, orbit (b.par 1)) / b.tilt^6 ⇝₀ Period.leading := by
  have ht : tilted b.tilt ⇝₀ circle :=
    (h.tiny.tends.map tiltPar_tendsto).map orbit_tendsto
  have hc := ((par_close b).pair h.to_tilt).push
    (h.par.prodMk h.regular) (h.par_plain.prodMk ht) (circle_good.test_cd.of_le le_top)
  have he : Close ‖b.a‖ (test (b.par 1, orbit (b.par 1)))
      (test (tiltPar b.tilt, tilted b.tilt)) :=
    hc.trans (.of_eq (.of_forall (test_same b.field_pure ..)))
  exact (Period.test_limit h.tiny).qshift
    ((he.scalar.trans_strict h.far).qratio.congr (.of_forall (sub_div ..))).qsmall

theorem rank (h : Thin b) : Ev (test (b.par 1, orbit (b.par 1)) ≠ 0) :=
  (h.rank_limit.ev_pos Period.leading_pos).mono fun h' e => by
    rw [e, zero_div] at h'
    exact (lt_irrefl _ h')

end Thin

end ADS.Ext.T.Newton

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
