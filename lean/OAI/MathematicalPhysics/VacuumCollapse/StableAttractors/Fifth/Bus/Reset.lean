module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Bus.ResetSelect
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.ScatterInsertion
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotIntegral
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sill.ThirdTuneNormalAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcChord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.FifthPullFormula
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorJacExtra

/-!
# Leg integrals for the matched probe response

In sill variables the probe variation has an
oscillating factor with linear phase. Its residual phase lag is stationary
at the center; on the small aperture the exponential has good lower cap.
We integrate this variation along each straight leg. This is the principal
increment computed in `InsertionLaw`; we exhibit it as a single oscillating
mode (realified) with amplitude slow enough for contour collapse, and
compute the central coefficient by oscillatory endpoint evaluation.
(`note_fx` does more, giving the endpoint evaluation at every
subpower point. But it suffices to use this asymptotic at a single
point thanks to needle moments.)

We use the opposite token carrier sign to the manuscript; the resonant
contribution here picks the conjugated LF amplitude (which will be
conjugated once more by the brush). Our real probe is a real part and so the
leg factor comes with 1/4 instead of 1/2.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Bus.Reset

set_option linter.unusedSectionVars false -- uniform standing hypotheses

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Accelerate FastAdditive
open Ep (K qbar)

variable [Epoch] [Ladder] [Standing]
open scoped Standing

open scoped Dominance Price

open ER Filter Topology
open Ep (H)
local notation "crop" => (0.88*qbar)
local notation "vest" => (0.8*qbar)
local notation "pband" => (qbar-Ep.a)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {a b d : ℝ} {x y : ℋ (X 4)}

/-! ### Passing to sill coordinates

In width labels the phase is the carrier plus a lag (`Test.offset`)
from nonlinear coordinates. On a small neighborhood that lag is slow.
We insert a second, larger cutoff besides the listening cutoff; thus we
may treat our leg amplitude (`Test.lag`) globally. -/

lemma lip {F : ℋ (X 4 → E)} (hy : K.Bd b (y - x))
    (hf : ∀ z : ℋ (X 4), K.Bd b (z - x) → K.Wander 0 0 F z) :
    K.Bd b (F y - F x) := by simpa using hy.wander_lip hf

namespace Test
def rest (t : Test) (z : X 4) := t.sill.inv z - t.sill.coframe.inv.mv z
end Test

variable {t : ℋ Test}

namespace Calibrated
variable (h : Calibrated t d)
include h

lemma inv (hb : b < 0) (hx : K.Bd b x) : K.Wander 0 0 t.sill.inv x := by
  simp only [Scale.Wander, Real.rpow_zero]
  exact (h.solid.inv.drift (by simpa using hx.cv_of_neg hb)).of_ordinary

lemma inv_center : Ev (t.sill.inv 0 = t.center) := by
  have e := h.solid.left (x := t.center) (by simp [Test.center])
  evt [e, h.solid.normal] with e n
  rwa [← n.center]

lemma frame : K.Bd 0 t.sill.coframe := by
  apply Scale.Bd.of_dom
  simp_rw [Real.rpow_zero]
  exact h.solid.coframe.of_ordinary

lemma frame_inv : K.Bd 0 t.sill.coframe.inv := by
  apply Scale.Bd.of_dom
  simp_rw [Real.rpow_zero]
  exact h.solid.coframe_inv.of_ordinary

lemma coords (hb : b < 0) (hx : K.Bd b (x - t.center)) :
    K.Sym 0 0 t.sill.coords x := by
  simp only [Scale.Sym, Real.rpow_zero]
  exact (h.solid.coords (hx.cv_of_neg hb)).of_ordinary

lemma jac_inv : Ev (jac t.sill.inv 0 = t.sill.coframe.inv) := by
  have hx : Cv (t.sill.x - t.sill.x) 0 := by simp
  have e : Ev (t.sill.inv ∘ t.sill.coords =ᶠ[𝓝 t.sill.x] id) :=
    h.solid.regular.left_germ hx
  evt [e, h.solid.normal, (h.solid.coords hx).uc.diff le_top,
    (h.solid.inv.drift (y := 0) (by simp)).uc.diff le_top] with e n f g
  rw [← n.center] at g ⊢
  exact (Mat.inv_eq_left_inv (jac_left_inv g f e)).symm

lemma rest (hb : b < 0) (hx : K.Bd b x) : K.Wander 0 0 t.rest x := by
  have idd : K.Wander 0 0 (fun y => y) x := by simpa using Gauge.Drift.kid (K := K) (d := 0) x
  exact (h.inv hb hx).sub (idd.kmv₀ h.frame_inv)

lemma station (i : Fin 4) : Ev (pd i t.rest 0 = 0) := by
  have k := h.inv (x := 0) (by norm_num : (-1 : ℝ) < 0) .zero
  evt [k.1.diff le_top, h.jac_inv] with k e
  unfold Test.rest
  rw [pd_sub i k (by exact t.sill.coframe.inv.clm.differentiableAt),
    pd, pd, ← jac_mv, ← jac_mv, jac_mat, e, sub_self]

lemma rest_small (hx : K.Bd (-vest) x) : K.Wander crop (-qbar) t.rest x := by
  have l := h.rest (by price) hx
  refine Gauge.Drift.kof_pd l.1 fun i => ?_
  have j (z : ℋ (X 4)) (hz : K.Bd (-vest) z) :
      K.Wander 0 0 (pd i t.rest) z := by
    simpa only [add_zero] using ((h.rest (by price) hz).kpd i).drift
  apply ((j x hx).kpay (by price) (by price)).ksym
  have k := lip (x := 0) (y := x) (by simpa using hx)
    (fun z hz => j z (by simpa using hz))
  refine (k.mono (by price)).congr ?_
  evt [h.station i] with e
  rw [e, sub_zero]

lemma xi : K.Bd qbar t.ξ := by
  have p : K.Bd 0 Soft.pole := by dominance
  apply ((h.freq.1.smul (h.frame.tp.mv p)).mono (by price)).congr
  evt [h.wave] with e
  rw [e]

lemma inv_size (hb : b < 0) (hx : K.Bd b x) :
    K.Bd b (t.sill.inv x - t.center) := by
  apply (lip (x := 0) (y := x) (by simpa using hx)
    (fun z hz => h.inv hb (by simpa using hz))).congr
  evt [h.inv_center] with e
  rw [e]

lemma coords_size (hb : b < 0) (hx : K.Bd b (x-t.center)) :
    K.Bd b (t.sill.coords x) := by
  apply (lip hx (fun z hz => (h.coords hb hz).drift)).congr
  evt [h.solid.normal] with n
  rw [Test.center, n.center, sub_zero]

lemma omega (hb : b < 0) (hx : K.Bd b (x-t.center)) :
    K.Sym 0 0 t.sill.omega x := by
  simp only [Scale.Sym, Real.rpow_zero]
  exact (h.solid.omega (hx.cv_of_neg hb)).of_ordinary

lemma conform (hb : b < 0) (hx : K.Bd b (x-t.center)) :
    K.Sym crop 0 (fun w => ((t.sill.omega w ^ 2)⁻¹ : ℝ)) x := by
  have l := h.omega hb hx
  have a : K.Bd b (t.sill.omega x - 1) := by
    apply (lip hx (fun z hz => (h.omega hb hz).drift)).congr
    evt [h.solid.normal] with n
    rw [Test.center, n.omega]
  have lo : K.Lo 0 (t.sill.omega x*t.sill.omega x) := by dominance only [a, hb]
  have j := l.kmul₀ l
  have k := j.inv lo.dom lo.ne_zero
  simp only [pow_two]
  refine Gauge.Sym.kcost (d := 0) ?_ (by price)
  simpa only [Scale.Sym, Real.rpow_zero, inv_one] using k

end Calibrated

open Imprint (cis)

namespace Test
variable [Cur] (t : Test)

/-- Carrier phase in width coordinates. -/
def hum (x : X 4) := dotProduct (carrier t.ω) x

/-- Probe metric envelope with the listening cutoff. -/
def shade (x : X 4) := curtain t.center x • t.h x

def lf := listen t.center t.metric

def offset (z : X 4) := dotProduct t.ξ (t.rest z - t.center)

def tangent (p z : X 4) := (jac t.sill.inv z).mv p

/-- Lagging amplitude at ordinary chart scale. The outer cutoff
is internal to the chart proof. -/
def skin (p z : X 4) : ℂ :=
  let x := t.sill.inv z
  K.window vest z * cis (t.offset z) * (((t.sill.omega x ^ 2)⁻¹ : ℝ) : ℂ) *
    Soft.stress (t.tangent p z) (t.shade x)

/-- The same amplitude on width labels. -/
def lag (p y : X 4) := t.skin p (H.val⁻¹ • y)

end Test

lemma sym_stress {v : ℋ (X 4 → X 4)} (hv : K.Sym a 0 v x)
    {T : ℋ (X 4 → Ten ℂ)} (ht : K.Sym a d T x) :
    K.Sym a d (fun z => Soft.stress (v z) (T z)) x := by
  unfold Soft.stress
  refine Gauge.Sym.sum _ fun i _ => Gauge.Sym.sum _ fun j _ => ?_
  have r (k) : K.Sym a 0 (fun z => (v z k : ℂ)) x :=
    (hv.apply k).clm Complex.ofRealCLM
  exact ((r i).kmul₀ (r j)).kmul₀ (ht.apply _)

variable {p : ℋ (X 4)}

namespace Calibrated
variable (h : Calibrated t d)
include h

lemma shade : World.Band 0 crop d t.shade :=
  curtain_lift le_rfl h.band

lemma offset (hx : K.Bd (-vest) x) :
    K.Sym crop 0 (fun z => cis (t.offset z)) x := by
  have e := ((h.rest_small hx).sub (Gauge.Drift.const t.center)).kdot h.xi
  have a : K.Wander crop 0 t.offset x := (Gauge.Drift.kmono e (by price))
  exact a.kcis

lemma tangent (hx : K.Bd (-vest) x) (hp : K.Bd 0 p) :
    K.Sym crop 0 (t.tangent p) x := by
  have e := h.inv (by price) hx
  have a (j) : K.Sym crop 0 (pd j t.sill.inv) x := by
    apply Gauge.Sym.kcost (d := 0) _ (by price)
    simpa only [add_zero] using e.kpd j
  unfold Test.tangent Mat.mv
  refine Gauge.Sym.pi fun i => Gauge.Sym.sum _ fun j _ => ?_
  exact Gauge.Sym.kmul₀ ((a j).apply i) (Gauge.Sym.kconst (hp.coord j))

lemma skin (hp : K.Bd 0 p) (x : ℋ (X 4)) : K.Sym crop d (t.skin p) x := by
  by_cases hx : K.Bd (-vest) x
  · have u := h.inv_size (by price) hx
    have v : K.Wander crop (-crop) t.sill.inv x :=
      (h.inv (by price) hx).kpay (by price) (by price)
    have w : K.Sym crop 0 (fun z => (K.window vest z : ℂ)) x :=
      ((K.sym_window vest x).kcost (by price)).clm Complex.ofRealCLM
    exact ((w.kmul₀ (h.offset hx)).kmul₀
      ((v.kthen (h.conform (by price) u)).clm Complex.ofRealCLM)).kmul₀
        (sym_stress (h.tangent hx hp) (v.kthen (h.shade.all_sym (by price) _)))
  · have hv : ¬Ev (‖x‖ ≤ K.val ^ (-vest)) := fun e => hx (.of_le e)
    apply Gauge.Sym.zero.congr
    evt [Ev.not_iff.mpr hv] with e
    filter_upwards [continuous_norm.continuousAt.eventually
      (lt_mem_nhds (not_le.mp e))] with z hz
    have a : K.window vest z = 0 :=
      not_ne_iff.mp (fun h => (K.window_supp h).not_ge hz.le)
    simp [Test.skin, a]

lemma lag (hp : K.Bd 0 p) (y : ℋ (X 4)) : K.Sym crop d (t.lag p) y := by
  have v : K.Wander crop (-crop) (fun x => H.val⁻¹ • x) y :=
    ((Gauge.Drift.kid y).ksmul (by dominance : K.Bd 0 H.val⁻¹)).kmono (by price)
  exact v.kthen (h.skin hp _)

end Calibrated

lemma stress_pull (p : X 4) (A : Mat 4) (v : Ten ℂ) :
    Soft.stress p (pullSymℂ A v) = Soft.stress (A.mv p) v := by
  unfold Soft.stress Mat.mv
  rw [← Fintype.sum_prod_type']
  push_cast
  simp only [unpack_pullSymℂ, Finset.sum_mul_sum]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Fintype.sum_prod_type']
  exact Finset.sum_congr rfl fun _ _ => by ring

namespace Calibrated
variable (h : Calibrated t d)
include h

lemma lag_center (p : ℋ (X 4)) :
    Ev (t.lag p 0 = Soft.stress p t.tensor) := by
  have e : Ev (curtain t.center t.center = 1) := by
    apply curtain_one
    simp only [sub_self]; exact .zero
  evt [h.inv_center, h.solid.normal, h.jac_inv, e] with a n b c
  have w : K.window vest (0 : X 4) = 1 := K.window_one (by simp)
  have o : t.sill.omega t.center = 1 := n.omega
  simp [Test.lag, Test.skin, Test.shade, Test.tangent, Test.offset, Test.rest,
    Test.tensor, a, c, w, o, b, cis, stress_pull]

lemma phase (y : ℋ (X 4)) :
    Ev (t.hum y + t.offset (H.val⁻¹ • y) = t.phase (t.sill.inv (H.val⁻¹ • y))) := by
  evt [h.wave, h.solid.normal] with a n
  have b : dotProduct t.ξ (t.sill.coframe.inv.mv (H.val⁻¹ • y)) = t.hum y := by
    rw [a, smul_dotProduct, dotProduct_comm, Mat.dot_tp_mv, Mat.mv_inv_mv n.frame.det_pos.ne',
      dotProduct_smul, Test.hum, carrier, smul_dotProduct]
    simp only [smul_eq_mul]
    ring
  simp only [Test.phase, Test.offset, Test.rest, dotProduct_sub, b]
  ring

lemma vest_one (hb : b < 0) (hx : K.Bd b x) :
    Ev (K.window vest x = 1 ∨ curtain t.center (t.sill.inv x) = 0) := by
  rw [Ev.or_iff]
  refine or_iff_not_imp_right.mpr fun he => ?_
  have a : K.Bd (-crop) (t.sill.inv x - t.center) := by
    apply Scale.Bd.of_le
    evt [Ev.not_iff.mpr he] with e
    exact (K.window_supp e).le
  have l : K.Bd (-crop) x := (h.coords_size (by price) a).congr (h.solid.right (hx.cv_of_neg hb))
  have r := ((by dominance : K.Bd vest (K.val ^ vest)).smul l).ev_lt
    (K.const_mag (by norm_num : (1/2 : ℝ) ≠ 0)).2 (by price)
  evt [r]
  exact K.window_one (by simpa using r.le)
end Calibrated

lemma cis_add (x y : ℝ) : cis (x+y) = cis x * cis y := by
  simp [cis, mul_add, Complex.exp_add]

lemma Test.quad [Cur] (t : Test) (x p : X 4) :
    Raw.quad (t.lf x).1 p =
    (cis (t.phase x) * Soft.stress p (t.shade x)).re := by
  change Raw.quad (curtain t.center x • t.metric x) p = _
  unfold Raw.quad Raw.bil Soft.stress
  simp only [Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [unpack, Test.metric, Test.shade, Complex.real_smul]
  ring

lemma Calibrated.test (h : Calibrated t d) (p : ℋ (X 4)) (hy : K.Bd (0.5*Ep.a) y) :
    Ev (Eikonal.test t.sill t.lf p y = (cis (t.hum y) * t.lag p y).re) := by
  have hy' : K.Bd (-0.5*Ep.a) (H.val⁻¹ • y) := by dominance only [hy]
  evt [h.vest_one (by price) hy', h.phase y] with a b
  simp only [Eikonal.test, Test.lag, Test.skin, Test.tangent]
  rw [Test.quad, ← b, cis_add, ← Complex.re_ofReal_mul]
  rcases a with a|a
  · rw [a, Complex.ofReal_one]
    congr 1
    ring
  · simp [Test.shade, a, Soft.stress, unpack]

/-! ### Leg integrals -/

open Complex (I)
open MeasureTheory

namespace Test
variable [Cur] (t : Test)

/-- Lagging leg integral, always based at zero. -/
def trail (p : X 4) (s : ℝ) (x : X 4) :=
  ∫ v in (0 : ℝ)..s, cis (t.hum p * v) * t.lag p (x + v • p)

/-- Sign and normalization to compare with a soft leg. -/
def note (p : X 4) (s : ℝ) (x : X 4) :=
  - I * ((t.ω / H.val : ℝ) : ℂ) * t.trail p s x

lemma hum_add (p x : X 4) (v : ℝ) :
    t.hum (x + v • p) = t.hum x + t.hum p * v := by
  simp [hum, dotProduct_add, dotProduct_smul, mul_comm v]

end Test

namespace Calibrated
variable (h : Calibrated t d) {s : ℋ ℝ}
include h

lemma lag_cont (hp : K.Bd 0 p) : Ev (Continuous (t.lag p)) := by
  simp_rw [continuous_iff_continuousAt]
  exact Ev.forall_iff.mpr fun x => (h.lag hp x).uc.continuous

lemma trail_integrable (hp : K.Bd 0 p) (s : ℋ ℝ) (x : ℋ (X 4)) :
    Ev (IntervalIntegrable
      (fun v : ℝ => cis (t.hum p * v) * t.lag p (x + v • p)) volume 0 s) := by
  evt [h.lag_cont hp] with hc
  apply Continuous.intervalIntegrable
  unfold cis
  fun_prop

lemma trail_plot (hp : K.Bd 0 p) (hs : K.Modt s) (x : ℋ (X 4)) (hy : K.Fine crop y) :
    K.Plot .arc (fun u => t.trail p s (x + u • y)) := by
  unfold Test.trail
  refine Scale.plot_intervalIntegral (by simpa) (fun _ _ => h.trail_integrable hp s _) ?_
  intro v _
  refine (Scale.Plot.const (cis_bd _).modt).mul ?_
  refine (Scale.plot_shift (x := x + v • p) (fun z _ => h.lag hp z) hy).congr ?_
  intro u _
  evt []; rw [add_right_comm]

lemma note_drizzle (hp : K.Bd 0 p) (hs : K.Modt s) (ha : crop < a) :
    K.Drizzle a (t.note p s) := by
  rintro _ ⟨x, v, _, hv, e⟩
  unfold Test.note
  refine (Scale.Plot.const (by dominance only [h.freq])).mul ?_
  refine (h.trail_plot hp hs x (y := v) (by dominance)).congr ?_
  intro u _
  evt [e]; rw [e]

end Calibrated

abbrev stride (p : X 4) := dotProduct Soft.pole p

lemma Test.hum_eq [Cur] (t : Test) (p : X 4) :
    t.hum p = t.ω/H.val * stride p := by
  rw [Test.hum, carrier, smul_dotProduct, smul_eq_mul]

open Scale.Endpoint (osc)

lemma Test.breath [Cur] (t : Test) (p x : X 4) (hne : t.hum p ≠ 0)
    (s u : ℝ) :
    osc (t.hum p * s)
      (fun v => t.lag p (x + v • ((t.hum p)⁻¹ • p))) u =
    (t.hum p : ℂ) * (I * t.trail p s (x + u • ((t.hum p)⁻¹ • p))) := by
  unfold osc Test.trail
  rw [← intervalIntegral.integral_const_mul]
  rw [← mul_zero (t.hum p), ← intervalIntegral.smul_integral_comp_mul_left]
  rw [mul_zero, Complex.real_smul]
  congr 1
  apply intervalIntegral.integral_congr
  intro v _
  have e : (t.hum p * v) • ((t.hum p)⁻¹ • p) = v • p := by
    rw [smul_smul, mul_right_comm, mul_inv_cancel₀ hne, one_mul]
  simp [add_smul, e, cis, add_assoc, mul_assoc]

local notation "reach" => (Ep.a * 0.0001)

namespace Calibrated
variable (h : Calibrated t d)
include h

lemma lag_support {y : ℋ (X 4)} (hy : ¬K.Bd 0 y) :
    Ev (t.lag p y = 0) := by
  have e : Ev (K.window vest (H.val⁻¹ • y) = 0) := by
    by_contra! w
    apply hy
    have b : K.Bd (-vest) (H.val⁻¹ • y) := by
      apply Scale.Bd.of_le
      evt [Ev.not_iff.mpr w] with w
      exact (K.window_supp w).le
    dominance
  evt [e]
  simp [Test.lag, Test.skin, e]

lemma tone (hp : K.Mag 0 (stride p)) :
    K.Mag pband (t.hum p) := by
  simp_rw [Test.hum_eq]
  dominance only [hp, h.freq]

lemma near_lag (hp : K.Bd 0 p) (x : ℋ (X 4))
    (hy : K.Bd (-pband) y) :
    K.Bd (d-0.09*qbar) (t.lag p (x+y) - t.lag p x) := by
  apply Scale.Bd.mono (Scale.Bd.wander_lip (by simpa using hy) (fun z _ => (h.lag hp z).drift))
  price

lemma far_zero (hk : K.Mag 0 (stride p))
    {s : ℋ ℝ} (hs : K.Mag reach s) (hx : K.Bd 0 x)
    {u : ℋ ℝ} (hu : K.Bd 0 u) :
    Ev (t.lag p (x + (t.hum p*s + u) • ((t.hum p)⁻¹ • p)) = 0) := by
  apply h.lag_support
  intro b
  have c := K.const_bd Soft.pole
  have r := c.dot (b.sub hx)
  simp only [add_sub_cancel_left, dotProduct_smul, smul_eq_mul] at r
  change K.Bd _ ((t.hum p*s + u) * ((t.hum p)⁻¹ * stride p)) at r
  have l : K.Lo reach ((t.hum p*s + u) * ((t.hum p)⁻¹ * stride p)) := by
    dominance only [h.tone hk, hk, hs, hu]
  price only [l.le r]

/-- Endpoint evaluation on each leg. After rescaling the ray to frequency
one (`breath`), we can apply the endpoint lemma: the amplitude is zero
at the far endpoint, slow near the initial endpoint, and shifts of the trail
integral give a plot. -/
lemma note_fx (hp : K.Bd 0 p) (hk : K.Mag 0 (stride p))
    {s : ℋ ℝ} (hs : K.Mag reach s) (hx : K.Bd 0 x) :
    K.Fx (d-0.09*qbar) (t.note p s x) (t.lag p x / stride p) := by
  let v : ℋ (X 4) := (t.hum p)⁻¹ • p
  let F : ℋ (ℝ → ℂ) := fun u => t.lag p (x + u • v)
  let B : ℋ ℝ := t.hum p*s
  have hv : K.Bd (-pband) v := ((h.tone hk).inv.1.smul hp).mono (by price)
  have hn := (h.tone hk).2.ne_zero
  have l : K.Bd (d-0.09*qbar) (osc B F 0 + t.lag p x) := by
    apply Scale.Endpoint.endpoint
    · evt [h.lag_cont hp] with a
      unfold F
      fun_prop
    · have r := h.trail_plot hp hs.1.modt x (y := v) (by dominance)
      have m : K.Modt (Complex.ofReal (t.hum p)) := by dominance only [h.tone hk]
      apply ((Scale.Plot.const m).mul ((Scale.Plot.const (K.const_bd I).modt).mul r)).congr
      intro u _
      evt [hn]; exact (t.breath p x hn s u).symm
    · exact fun _ hu => h.far_zero hk hs hx hu
    · exact fun _ hu => h.near_lag hp x ((hu.smul hv).mono (by price))
  have z : K.Bd 0 (-(stride p : ℂ)⁻¹) := by dominance only [hk]
  refine ((z.mul l).mono (by price)).congr ?_
  evt [hn, hk.2.ne_zero] with a b
  unfold B F v Test.note
  rw [t.breath p x a, zero_smul, add_zero, Test.hum_eq, Complex.ofReal_mul]
  have c := Complex.ofReal_ne_zero.mpr b
  field_simp
  ring

lemma note_center (hp : K.Bd 0 p) (hk : K.Mag 0 (stride p))
    {s : ℋ ℝ} (hs : K.Mag reach s) :
    K.Fx (d-0.09*qbar) (t.note p s 0) (Soft.leg Soft.pole p t.tensor) := by
  apply (h.note_fx hp hk hs .zero).trans
  apply Scale.Fx.eq
  evt [h.lag_center p] with e
  rw [e]; rfl

lemma test_integral (hp : K.Bd 0 p)
    {s : ℋ ℝ} (hs : K.Mag reach s) (hx : K.Bd 0 x) :
    Ev ((∫ v in (0 : ℝ)..s, Eikonal.test t.sill t.lf p (x + v • p)) =
      (cis (t.hum x) * t.trail p s x).re) := by
  have a : Ev (∀ v ∈ Set.uIcc 0 s,
      Eikonal.test t.sill t.lf p (x + v • p) =
        (cis (t.hum (x + v • p)) * t.lag p (x + v • p)).re) := by
    refine Ev.forall_iff.mpr fun v => Ev.imp_iff.mpr fun hv => ?_
    have b : K.Bd reach v := by
      apply hs.1.mono_left
      evt [hv]; rw [Real.norm_eq_abs, Real.norm_eq_abs]
      rcases Set.mem_uIcc.mp hv with hv|hv
      · rw [abs_of_nonneg hv.1]
        exact hv.2.trans (le_abs_self _)
      · rw [abs_of_nonpos hv.2]
        exact (neg_le_neg hv.1).trans (neg_le_abs _)
    exact h.test p (by dominance)
  evt [a, h.trail_integrable hp s x] with a i
  unfold Test.trail
  rw [← intervalIntegral.integral_const_mul]
  rw [← Complex.reCLM_apply]
  rw [← Complex.reCLM.intervalIntegral_comp_comm (i.const_mul _)]
  apply intervalIntegral.integral_congr
  intro v hv
  dsimp only
  rw [a v hv, Test.hum_add, cis_add, mul_assoc]
  rfl

end Calibrated

/-! ### Combining legs -/

def reachVal [Cur] := H.val ^ (0.0001 : ℝ)

lemma reach_mag : K.Mag reach reachVal := by unfold reachVal; dominance

abbrev legRay (g : Beat) (j : Option (Fin 3)) := (g.collision.atLeg j).ray

namespace Test
variable [Cur] (t : Test)

/-- Combined lagging amplitude. -/
def audio (g : Beat) (x : X 4) :=
  t.note (legRay g (some 0)) (-reachVal) x +
  t.note (legRay g (some 1)) (-reachVal) x -
  t.note (legRay g (some 2)) (-reachVal) x -
  t.note (legRay g none) reachVal x

end Test

/-- Needs be accurate only at zero; also slow enough for contour collapse. -/
structure Sound (d : ℝ) (u : ℋ (X 4 → ℂ)) (v : ℋ ℂ) : Prop where
  drizzle {a : ℝ} : crop < a → K.Drizzle a u
  center : K.Fx (d-0.09*qbar) (u 0) v

namespace Sound
variable {u v : ℋ (X 4 → ℂ)} {z w : ℋ ℂ}

lemma add (h : Sound d u z) (k : Sound d v w) :
    Sound d (fun x => u x + v x) (z+w) :=
  ⟨fun ha _ hp => (h.drizzle ha hp).add (k.drizzle ha hp), h.center.add k.center⟩

lemma neg (h : Sound d u z) : Sound d (fun x => -u x) (-z) := by
  refine ⟨fun ha _ hp => (h.drizzle ha hp).neg, ?_⟩
  apply h.center.bd.neg.congr
  evt []; ring

lemma sub (h : Sound d u z) (k : Sound d v w) :
    Sound d (fun x => u x - v x) (z-w) := by
  simp only [sub_eq_add_neg]
  exact h.add k.neg

end Sound

variable {r : ℋ Reset}

namespace Calibrated
variable (h : Calibrated t d) (l : Listening r t.ω)
include h l

lemma audio : Sound d (t.audio r.first) (t.row r.first) := by
  have a (j : Option (Fin 3)) (s : ℋ ℝ) (hs : K.Mag reach s) :
      Sound d (t.note (legRay r.first j) s)
        (Soft.leg Soft.pole (legRay r.first j) t.tensor) := by
    have hp := (l.collision.atLeg j).ray.1
    have hk := l.gap j
    exact ⟨h.note_drizzle hp hs.1.modt, h.note_center hp hk hs⟩
  exact (((a (some 0) _ reach_mag.neg).add (a (some 1) _ reach_mag.neg)).sub
    (a (some 2) _ reach_mag.neg)).sub (a none _ reach_mag)

end Calibrated

namespace Test
variable [Cur] (t : Test)

/-- Before normalization. -/
def mix (g : Beat) (x : X 4) :=
  t.trail (legRay g (some 0)) (-reachVal) x +
  t.trail (legRay g (some 1)) (-reachVal) x -
  t.trail (legRay g (some 2)) (-reachVal) x -
  t.trail (legRay g none) reachVal x

lemma audio_eq (g : Beat) (x : X 4) :
    t.audio g x = -I * ((t.ω / H.val : ℝ) : ℂ) * t.mix g x := by
  unfold mix audio note
  ring
end Test

/-- Here is where the leg signs enter: the conjugated leaf gives
a minus, and the output ray traverses the other endpoint. -/
lemma Calibrated.mix (h : Calibrated t d) (l : Listening r t.ω) {n : ℋ ℤ}
    (e : Here r n t) (hx : K.Bd 0 x) :
    Ev (Eikonal.increment r.first.gate r.first.key n t.lf x =
      K.val / (2*H.val) * (-(cis (t.hum x) * t.mix r.first x).re)) := by
  have a (j : Option (Fin 3)) := (l.collision.atLeg j).ray.1
  have f (j : Fin 3) := h.test_integral (a (some j)) reach_mag.neg hx
  evt [e, f 0, f 1, f 2, h.test_integral (a none) reach_mag hx] with e v w y z
  dsimp only [Eikonal.increment]
  rw [e]
  congr 1
  change (∑ i : Fin 3, (Far.sign i : ℝ) * ∫ v in -reachVal..(0 : ℝ),
    Eikonal.test t.sill t.lf (legRay r.first (some i)) (x+v • legRay r.first (some i))) +
    (∫ v in (0 : ℝ)..reachVal,
      Eikonal.test t.sill t.lf (legRay r.first none) (x+v • legRay r.first none)) = _
  rw [Fin.sum_univ_three]
  simp only [Test.mix, mul_sub, mul_add, Complex.add_re, Complex.sub_re, legRay,
    ← v, ← w, ← y, ← z]
  simp only [intervalIntegral.integral_symm (-_) 0]
  simp [Far.sign]
  ring

lemma combine [Cur] (u : ℝ) (v : ℂ) {ω : ℝ} (hw : ω ≠ 0) :
    I * ((K.val / (2*H.val) * (-(cis u * v).re) : ℝ) : ℂ) * cis u =
    let z := -I * ((ω / H.val : ℝ) : ℂ) * v
    legFactor ω * (star z - cis (u+u)*z) := by
  have one : star (cis u) * cis u = 1 := by
    simp [cis, ← Complex.exp_conj, ← Complex.exp_add]
  have r : (((cis u * v).re : ℂ) * cis u) =
      (cis u * cis u * v + star v) / 2 := by
    rw [Complex.re_eq_add_conj, map_mul]
    linear_combination (norm := ring1!) star v / 2 * one
  dsimp only [legFactor]
  rw [cis_add]
  simp only [star_mul, Complex.star_def, map_neg,
    Complex.conj_ofReal, Complex.conj_I]
  push_cast
  rw [mul_assoc, mul_assoc, neg_mul, r, Complex.star_def]
  have h := Complex.ofReal_ne_zero.mpr H.pos.ne'
  have w := Complex.ofReal_ne_zero.mpr hw
  field_simp
  ring

lemma Calibrated.matched (h : Calibrated t d) (l : Listening r t.ω) {n : ℋ ℤ}
    (e : Here r n t) (hx : K.Bd 0 x) :
    Ev (I * Eikonal.increment r.first.gate r.first.key n t.lf x * cis (t.hum x) =
      legFactor t.ω * (star (t.audio r.first x) -
        cis (t.hum x + t.hum x) * t.audio r.first x)) := by
  evt [h.mix l e hx, h.freq.2.ne_zero] with v w
  rw [v, Test.audio_eq]
  exact combine _ _ w

/-! ### Normalization -/

lemma Calibrated.lf (h : Calibrated t d) :
    World.Band 0 qbar d t.lf := by
  have a : World.Band 0 qbar 0 (fun x => cis (t.phase x)) := by
    refine (View.band_zero_all (by price)).mpr fun x => ?_
    have l := ((Gauge.Drift.kid (K := K) (d := qbar) x).sub
      (.const t.center)).kdot h.xi
    exact (l.kmono (by price)).kcis
  have b := (h.band.widen (by price : crop ≤ qbar)).smul_left (a.restrict View.bare_sub_all)
  apply listen_band (by price)
  unfold Test.metric
  exact View.Band.pi fun i => (b.eval i).re.grow (by price)

lemma lf_off {t : ℋ Test} (hx : ¬K.Bd (-Ep.a) (x-t.center)) : Ev (t.lf x = 0) := by
  have a : ¬ (panel t.center).has x := fun h =>
    hx (Scale.Bd.mono h (by price))
  evt [curtain_outside a] with e
  simp [Test.lf, listen, show K.window crop (x-t.center) = 0 from e.self_of_nhds]

namespace Test
variable [Cur]

def scale (t : Test) (z : ℝ) : Test := { t with h := z • t.h }

lemma lf_scale (t : Test) (z : ℝ) : (t.scale z).lf = z • t.lf := by
  simp only [lf, ← listen_scale]
  congr 1
  ext x i
  simp [metric, scale, Complex.real_smul, phase, center]
  ring

lemma row_scale (t : Test) (g : Beat) (z : ℝ) :
    (t.scale z).row g = z • t.row g := by
  have e (p : X 4) :
      Soft.stress p (t.scale z).tensor = z • Soft.stress p t.tensor := by
    rw [tensor, tensor, stress_pull, stress_pull]
    simp only [Soft.stress, scale, center, unpack, Pi.smul_apply, Complex.real_smul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [row, Soft.row, Soft.leg, e, Complex.real_smul]
  ring

end Test

/-- Response estimate to be proved at fixed normalization. -/
def Principal : Prop :=
  ∀ {r : ℋ Reset} {t : ℋ Test} {n : ℋ ℤ}, Listening r t.ω →
    Calibrated t (-1.001) → Here r n t →
    K.Fx (-(0.001+qbar+0.09*qbar)) (r.reply n t.ω t.lf) (r.ratio t.ω * t.row r.first)

lemma Principal.lead (w : Principal) : Lead := by
  intro r t d n l h e
  let z : ℋ ℝ := K.val ^ (d+1.001)
  let t' : ℋ Test := t.scale z⁻¹
  have hz : K.Mag (d+1.001) z := by unfold z; dominance
  have c : Calibrated t' (-1.001) :=
    ⟨h.solid, h.freq, h.wave, (h.band.const_smul hz.inv.1).grow (by price)⟩
  have f := w (t := t') l c e
  have fs : Ev (listen t.center t.metric = z • t'.lf) := by
    evt [hz.2.ne_zero] with e
    rw [show t'.lf = z⁻¹ • t.lf from Test.lf_scale .., smul_smul, mul_inv_cancel₀ e, one_smul]
    rfl
  have hs := l.primed.unboost (l.primed.represent n (c.lf.widen (by price)) hz.1.modt fs)
  have hr : Ev (z • (r.ratio t'.ω * t'.row r.first) = r.ratio t.ω * t.row r.first) := by
    evt [hz.2.ne_zero] with e
    rw [show t'.row _ = z⁻¹ • t.row r.first from Test.row_scale .., mul_smul_comm,
      smul_smul, mul_inv_cancel₀ e, one_smul]
    rfl
  have v := Scale.Fx.trans (hs _) ((f.smul hz.1).rew hr)
  simp only [unboost, ← mul_smul_comm, Scale.Fx, ← mul_sub] at v
  apply ((l.primed.ratio.inv.1.mul v).mono (by price)).congr
  evt [l.primed.ratio.2.ne_zero] with e
  rw [inv_mul_cancel_left₀ e]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Bus.Reset
