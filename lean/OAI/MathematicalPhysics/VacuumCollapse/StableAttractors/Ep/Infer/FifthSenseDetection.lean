module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Infer.FifthSenseField
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorIdentities
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon.Compare
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcRenew
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Est.CalcEstPower
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstCLM
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.GeoTensorSymBounds

/-!
# Detection (continuous data)

From triple comparisons on the continuum of tests, infer SZ bounds.

* Background fields, ray geometry, SZ: `Field`.
* Split rigidity, null patch continuation: `Splitting`.
* Metric rigidity: `Rigidity`.
* Here: apply all three on short rays; main result `Detection.quick`.
* Next, finite measurements: `Infer`.

Sense.3–4.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Infer

set_option autoImplicit false

open scoped Price
open scoped Accelerate FastAdditive
open Fifth
open Ray ER Poly
open scoped EstAuto

variable [Epoch]

/-! ## Reading the discrepancies

The hypothesis says that for each ray and frequency the value is approximately
independent of observation time, pair and split (compare always
to a fixed reference). We prove the three SZ bounds up to a cost,
using real projections of the data. -/

public section

@[expose] def reference [Cur] (i : ℤ) (L : LF) (tgt : X 5) (r : ℝ) : ℂ :=
  trialDisc i L (test tgt) 0 r (.early 0) 0

structure Detection (e : ℝ) (i : ℋ ℤ) (L : ℋ LF) : Prop extends Low i L where
  floor : -1 ≤ e
  compare {tgt : ℋ (X 5)} (htgt : K.Bd 0 tgt) {r : ℋ ℝ} (hr : K.Bd 0 r)
    {t : ℋ ℝ} (ht : K.Bd (-l) t) (a : Fin 3) {xy : ℋ (X 2)} (hxy : K.Bd 0 xy) :
    K.Bd e (trialDisc i L (test tgt) t r (.early a) xy - reference i L tgt r)

/-- Losses from split rigidity, a ray derivative, quadratic patch testing,
and finally metric rigidity. -/
@[expose, price_unfold] def cost (e : ℝ) : ℝ :=
  loss 2 (loss d0 e + l) + 23*j

end

namespace Detection
open scoped Dominance Est EvRW VDom

/-! ## Split readings -/

variable {e : ℝ} {i : ℋ ℤ} {L : ℋ LF}
  (D : Detection e i L)

/-- Fixed real functional on the complex data. Apply split rigidity to
these projected beam readings, getting real affine-fit fields `c,V`. -/
structure ProbeMap where
  π : ℂ →L[ℝ] ℝ
  normed : π Complex.I = 1

variable (P : ProbeMap)

section
variable [Cur] (i : ℤ) (L : LF)

def f (x : X 4) (a : Fin 3) (s : X 4) : ℝ :=
  P.π (reading i L (.early a) x s)

def c (x : X 4) : ℝ :=
  f P i L x 0 0

def V (x : X 4) : X 4 := fit (m x) (A x) (f P i L x)

end

variable {y : ℋ (X 5)} {r t : ℋ ℝ}
include D

variable [Kit] [Ladder]
variable {x : ℋ (X 4)} {w : ℋ Input}

lemma split (hy : K.Bd 0 y) (hr : K.Mag 0 r) (ht : K.Bd (-l) t)
    {a b : Fin 3} {s u : ℋ (X 4)} :
    let w : ℋ Input := (t, test y)
    Split (m (trialX w)) (A (trialX w)) (r • trialP w) a b s u →
    K.Bd e (f P i L (trialX w) a s + f P i L (trialX w) b u -
      r * rayPhi i L w - P.π (reference i L y r)) := by
  intro w hs
  -- Arrange sides cyclically.
  wlog ho : b = a+1 generalizing a b s u
  · have orient : ∀ a b : Fin 3, a ≠ b → b ≠ a+1 → a = b+1 := by decide
    exact (this hs.swap (orient a b hs.ne ho)).congr (by evt []; rw [add_comm])
  subst b
  have hw : Window w := ⟨ht, test_box hy⟩
  obtain ⟨xy, hxy, he⟩ := hw.invert a hr hs
  have hk : K.Bd 0 P.π := by est
  apply ((hk.clm_apply (D.compare hy hr.1 ht a hxy)).mono (by simp)).congr
  evt [he]
  rw [← he.1, ← he.2]
  have h (r : ℝ) : P.π (Complex.I * Complex.ofReal r) = r := by
    rw [mul_comm, ← Complex.real_smul, map_smul, P.normed, smul_eq_mul, mul_one]
  simp only [trialDisc, map_sub, map_add, h]
  rfl

/-- Hypotheses of split rigidity at each event. -/
lemma readout (hx : Prism x) :
    Readout (m x) (pole x) (A x) (f P i L x) d0 e where
  toFrame := mainFrame hx
  poly a := by
    evt [D.toLow.read_poly a] with hp
    exact (hp x).linear P.π.toLinearMap
  balanced p hp := by
    obtain ⟨y, r, hy, hr, ex, ep⟩ := shoot hx hp
    evrw [← ex, ← ep]
    intro a b a' b' s u s' u' hs hs'
    simpa only [sub_sub_sub_cancel_right] using
      (D.split P hy hr hx.time hs).sub (D.split P hy hr hx.time hs')

lemma f_sym (hx : Prism x) (a : Fin 3)
    {s : ℋ (X 4 → X 4)} (hs : K.Sym cap 0 s x) :
    K.Sym cap 2 (fun y => f P i L y a (s y)) x :=
  (D.toLow.read a (Gauge.Drift.kid _) hx hs).clm P.π

lemma c_sym (hx : Prism x) : K.Sym cap 2 (c P i L) x :=
  D.f_sym P hx 0 (.kconst .zero)

attribute [local est] Gauge.Sym.mv Gauge.Sym.bil

lemma vector (hx : Prism x) :
    K.Sym cap 2 (V P i L) x := by
  have hm := m_sym hx
  have ha := A_sym hx 0
  have hb := A_sym hx 1
  have hn := (mainFrame hx).cross (by decide : (0 : Fin 3) ≠ 1)
  apply Gauge.Sym.pi
  intro n
  have hr : K.Sym cap 0 (fun y =>
      right (m y) (A y 0) (A y 1) (axis _ n)) x := by
    simp only [right_apply]
    est
    exact hn.ne_zero
  have hl : K.Sym cap 0 (fun y =>
      left (m y) (A y 0) (A y 1) (axis _ n)) x := by
    simp only [left_apply]
    est
  exact ((D.f_sym P hx 0 hl).add (D.f_sym P hx 1 hr)).sub
    ((D.f_sym P hx 0 (.kconst .zero)).add (D.f_sym P hx 1 (.kconst .zero)))

/-! ## Differentiate along the ray

As in Sense.4. With the beam readings replaced by the fitted affine
form, the discrepancy simplifies to `summary`. It's almost constant
along each ray (for each unit frequency factor). Bound its derivative
through the prism time window. -/

section
variable [Cur] (i : ℤ) (L : LF)

def summary (r : ℝ) (w : Input) : ℝ :=
  2*c P i L (trialX w) + r * ((trialP w ⬝ᵥ V P i L (trialX w)) - rayPhi i L w)

end

lemma summary_sym (hr : K.Bd 0 r) (hw : Window w) :
    K.Sym cap 2 (summary P i L r) w := by
  have hc := hw.drift.kthen (D.c_sym P hw.loc)
  have hp := hw.p
  have hv := hw.drift.kthen (D.vector P hw.loc)
  have hφ := D.toLow.phase hw
  unfold summary
  est

lemma along (hy : K.Bd 0 y) (hr : K.Mag 0 r) (ht : K.Bd (-l) t) :
    K.Bd (loss d0 e)
      (summary P i L r (t, test y) - P.π (reference i L y r)) := by
  have hw : Window (t, test y) := ⟨ht, test_box hy⟩
  -- Read the discrepancy using any split; e.g., the fixed linear split.
  have hs := hw.frame.split (adj 0) ((hr.1.smul hw.frame.center.bd).mono (by simp))
  have hu := (D.readout P hw.loc).affine hs
  refine (((D.split P hy hr ht hs).mono (by price only)).sub hu).congr ?_
  evt []
  rw [smul_dotProduct, smul_eq_mul]
  unfold summary c V
  ring

omit D [Kit] [Ladder] in
/-- Ray derivative of an almost constant. -/
lemma osc {u : ℋ (ℝ → ℝ)} {b q : ℋ ℝ}
    (hs : ∀ t : ℋ ℝ, K.Bd (-l) t → K.Sym cap 2 u t)
    (h : ∀ t : ℋ ℝ, K.Bd (-l) t → K.Bd e (u t - b))
    (ht : K.Bd (-l) t) (hd : Ev (HasDerivAt u q t)) :
    K.Bd (e+l) q := by
  have hp : K.Sym l e (fun s => u s - u t) t := by
    refine K.renew_ball (a := 2) fun s hs' => ?_
    have hv : K.Bd (-l) s := by vdom [ht, hs']
    constructor
    · exact ((hs s hv).sub (.kconst (hs t ht).kval)).kcost
        (by price only [show 0 < l from Epoch.tiny_pos _])
    · simpa using (h s hv).sub (h t ht)
  refine (hp.kpd ()).kval.congr ?_
  evt [hd]
  exact (hd.sub_const _).deriv

section
variable [Cur] (i : ℤ) (L : LF)

/-- Metric mismatch; here with canonical variation in print units. -/
def mismatch (x : X 4) : Mat 4 :=
  lie (V P i L) G x -
    K.val ^ q • (printScale x • tensor (dCanon i L) x)

def dc (x : X 4) : X 4 :=
  fun k => pd k (c P i L) x

def slope (r : ℝ) (w : Input) : ℝ :=
  4 * printScale (trialX w) * (dc P i L (trialX w) ⬝ᵥ tangent w) +
    r * (mismatch P i L (trialX w)).bil (tangent w) (tangent w)

end

lemma slope_exact (r : ℋ ℝ) (hw : Window w) :
    Ev (HasDerivAt (fun t => summary P i L r (t, w.2))
      (slope P i L r w / (2*printScale (trialX w)*tangent w 0)) w.1) := by
  evt [hw.scalar ((D.c_sym P hw.loc).uc.diff le_top),
    hw.pair ((D.vector P hw.loc).uc.diff le_top), D.toLow.phase_d hw,
    hw.lo.ne_zero, (scale_mag hw.loc).2.ne_zero] with hc hv hφ hn hs
  apply ((hc.const_mul 2).add ((hv.sub hφ).const_mul r)).congr_deriv
  have he : phiRate i L w = K.val ^ q *
      (tensor (dCanon i L) (trialX w)).bil (tangent w) (tangent w) / (2*tangent w 0) := rfl
  unfold slope mismatch dc
  rw [he, Mat.sub_bil, Mat.smul_bil, Mat.smul_bil, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

lemma slope_bd (hy : K.Bd 0 y) (hr : K.Mag 0 r) (ht : K.Bd (-l) t) :
    K.Bd (loss d0 e + l) (slope P i L r (t, test y)) := by
  have hw : Window (t, test y) := ⟨ht, test_box hy⟩
  have hs (u : ℋ ℝ) (hu : K.Bd (-l) u) :
      K.Sym cap 2 (fun v => summary P i L r (v, test y)) u :=
    ((Gauge.Drift.kid u).prodMk (.const (test y))).kthen
      (D.summary_sym P hr.1 (w := (u, test y)) ⟨hu, test_box hy⟩)
  have hd := D.slope_exact P r hw
  dsimp only at hd
  have h := osc hs (fun _ hu => D.along P hy hr hu) ht hd
  dominance only [h, scale_mag hw.loc, hw.vel.kval.coord 0, hw.lo]

omit D [Epoch] [Kit] [Ladder] in
lemma two_tests {s x y : ℋ ℝ} (hs : K.Mag 0 s)
    (h : K.Bd e (4*s*x + 1*y)) (g : K.Bd e (4*s*x + 2*y)) :
    K.Bd e x ∧ K.Bd e y := by
  have hy : K.Bd e y := by simpa [two_mul, ← add_assoc] using g.sub h
  have hx : K.Bd e (4*s*x) := by simpa using h.sub hy
  exact ⟨by dominance only [hx, hs], hy⟩

/-- Two frequency factors separate the gradient term from the metric mismatch. -/
lemma tests (hy : K.Bd 0 y) (ht : K.Bd (-l) t) :
    let v : ℋ (X 4) := tangent (t, test y)
    let z : ℋ (X 4) := trialX (t, test y)
    K.Bd (loss d0 e + l) (dc P i L z ⬝ᵥ v) ∧
    K.Bd (loss d0 e + l) ((mismatch P i L z).bil v v) := by
  have hw : Window (t, test y) := ⟨ht, test_box hy⟩
  exact two_tests (scale_mag hw.loc)
    (D.slope_bd P hy (r := 1) (K.const_mag (by norm_num)) ht)
    (D.slope_bd P hy (r := 2) (K.const_mag (by norm_num)) ht)

/-! ## Null testing -/

/-- Shoot back again: tests are small on the patch at each event. -/
lemma test_patch (hx : Prism x) {p : ℋ (X 4)} (hp : Patch (m x) (pole x) p) :
    K.Bd (loss d0 e + l) ((m x).bil (dc P i L x) p) ∧
    K.Bd (loss d0 e + l) ((mismatch P i L x).bil ((m x).mv p) ((m x).mv p)) := by
  obtain ⟨y, r, hy, hr, ex, ep⟩ := shoot hx hp
  obtain ⟨h₁, h₂⟩ := D.tests P hy hx.time
  evrw [← ex, ← ep]
  constructor
  · simp only [Mat.bil_eq_dot, Mat.mv_smul, dotProduct_smul, smul_eq_mul]
    exact (hr.1.mul h₁).mono (by simp)
  · simp only [Mat.mv_smul, Mat.bil_smul_left, Mat.bil_smul_right, smul_eq_mul]
    exact (hr.1.mul (hr.1.mul h₂)).mono (by simp)

omit D in
lemma axis_lift (hx : Prism x) (k : Fin 4) :
    ∃ p : ℋ (X 4), K.Bd 0 p ∧ Ev ((m x).mv p = axis _ k) := by
  have ha : K.Bd 0 (axis (X 4) k) := by est
  refine ⟨_, ((g_sym hx).kval.mv ha).mono (by simp), ?_⟩
  evt [metric (pixel hx)] with hg
  exact Mat.inv_mv_mv hg.det _

lemma dc_small (hx : Prism x) (k : Fin 4) :
    K.Bd (cost e) (pd k (c P i L) x) := by
  obtain ⟨p, hp, he⟩ := axis_lift hx k
  have h := (mainFrame hx).linear (fun _ hy => (D.test_patch P hx hy).1) hp
  refine (h.mono (by price only)).congr ?_
  evt [he]
  rw [Mat.bil_eq_dot, he]
  simp [dotProduct, dc]

/-- So `c` is small everywhere, since normalized to zero at center. -/
lemma offset (hx : Prism x) : K.Bd (cost e) (c P i L x) := by
  refine (steady (fun _ hy => (D.c_sym P hy).uc.diff le_top)
    (fun _ => D.dc_small P) hx).congr ?_
  evt [D.toLow.zero] with hz
  simp only [c, f, hz, map_zero, sub_zero]

/-! ## The almost-conformal equation

Remove a multiple of the metric
by a cross measurement in a fixed pair of beam directions. -/

section
variable [Cur] (i : ℤ) (L : LF)

def slot (x : X 4) (M : Mat 4) : ℝ :=
  M.bil ((m x).mv (A x 0)) ((m x).mv (A x 1))

def factor (x : X 4) :=
  slot x (mismatch P i L x) / slot x (G x)

def remainder (x : X 4) : Mat 4 :=
  mismatch P i L x - factor P i L x • G x

end

omit D [Ladder] in
lemma metric_bil (hx : Prism x) :
    Ev (∀ p r, (G x).bil ((m x).mv p) ((m x).mv r) = printScale x * (m x).bil p r) := by
  evt [metric (pixel hx)] with hg
  intro p r
  rw [show G x = printScale x • g x from rfl, Mat.smul_bil, m, hg.bil_inv_mv_left,
    Mat.bil_eq_dot, smul_eq_mul]

omit D in
lemma slot_lo (hx : Prism x) : K.Lo 0 (slot x (G x)) := by
  have h : K.Lo 0 (printScale x * (m x).bil (A x 0) (A x 1)) := by
    dominance only [scale_mag hx, (mainFrame hx).cross (by decide : (0 : Fin 3) ≠ 1)]
  apply h.congr
  evt [metric_bil hx] with hg
  exact (hg _ _).symm

/-- Thus quadratic null testing controls the whole remainder. -/
lemma error (hx : Prism x) :
    K.Bd (loss 2 (loss d0 e + l)) (remainder P i L x) := by
  let B : ℋ (Mat 4) := (remainder P i L x).pull (m x)
  have hs : Ev B.Symm := by
    evt [(physical hx).temporal] with ht
    have ht' : (tensor (dCanon i L) x).Symm := unpack_swap _
    exact ((((lie_symm _ ht.metricAt.symm).sub ((ht'.smul _).smul _)).sub
      (ht.metricAt.isMetric.symm.smul _)).pull _)
  have hzero : Ev (B.bil (A x 0) (A x 1) = 0) := by
    evt [(slot_lo hx).ne_zero] with hn
    unfold B remainder
    rw [Mat.pull_bil, Mat.sub_bil, Mat.smul_bil, smul_eq_mul, factor]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ hn).symm
  have patch (p : ℋ (X 4)) (hp : Patch (m x) (pole x) p) :
      K.Bd (loss d0 e + l) (B.bil p p) := by
    apply (D.test_patch P hx hp).2.congr
    evt [metric_bil hx, hp.null] with hg hn
    unfold B remainder
    rw [Mat.pull_bil, Mat.sub_bil, Mat.smul_bil, hg, hn, mul_zero, smul_zero, sub_zero]
  refine Scale.Bd.pi fun u => Scale.Bd.pi fun v => ?_
  obtain ⟨p, hp, hu⟩ := axis_lift hx u
  obtain ⟨r, hr, hv⟩ := axis_lift hx v
  apply ((mainFrame hx).quadratic hs patch (by decide) hzero hp hr).congr
  evt [hu, hv]
  unfold B; rw [Mat.pull_bil, hu, hv, Mat.bil_axis_axis]

omit D in
lemma slot_sym (hx : Prism x) {M : ℋ (X 4 → Mat 4)} {b : ℝ}
    (hM : K.Sym cap b M x) :
    K.Sym cap b (fun y => slot y (M y)) x := by
  have hm := m_sym hx
  have ha := A_sym hx 0
  have hb := A_sym hx 1
  unfold slot
  est

lemma factor_sym (hx : Prism x) : K.Sym cap 200 (factor P i L) x := by
  have hg := at_cap (physical hx)
  have hm : K.Sym cap 10 (mismatch P i L) x := by
    refine ((lie_sym (D.vector P hx) hg).kmono (by price only)).sub ?_
    have hs := scale_sym hx
    have ht := D.toLow.tensor_sym hx
    est
  have ha := slot_sym hx hm
  have hb := slot_sym hx hg
  have hl := slot_lo hx
  unfold factor
  est
  exact hl.ne_zero

omit [Ladder] in
lemma units (hx : Prism x) (b : ℝ) :
    K.Bd b (K.val ^ q • canonPhys i L x -
      K.val ^ q • (printScale x • tensor (dCanon i L) x)) := by
  simp only [← smul_sub]
  exact ((K.pow_mag q).1.smul
    (PrintKit.canon_eq i D.dir (world hx) (b-q))).mono (by price only)

/-- Return to physical units: hypotheses of metric rigidity. -/
lemma forced :
    Forced (loss 2 (loss d0 e + l)) G (dPhys i L)
      (K.val ^ q) (V P i L) (factor P i L) where
  floor := by price only [D.floor]
  mag := (K.pow_mag q).1.mono (by price only)
  metric hx := (physical hx).temporal.mono fun h => h.metricAt.lower (by decide)
  gauge hx := by
    have h := (Photo.world false _ (world hx)).2.2.2
    exact ⟨h.jet.kcost (by price only), h.safe⟩
  gi hx := (inv_sym (physical hx)).kcost (by price only)
  vh hx := ((PrintKit.phys i D.dir (world hx)).kcost
    (by price only)).kmono (by price only)
  canon hx := ((PrintKit.canon i D.dir (world hx)).kcost
    (by price only)).kmono (by price only)
  vac hx := by
    simpa only [nom_phys, G, dPhys] using D.clean.ric (world hx)
  vec hx := ((D.vector P hx).kcost (by price only)).kmono (by price only)
  factor hx := (D.factor_sym P hx).kcost (by price only)
  eqn hx := by
    apply ((D.error P hx).sub (D.units hx _)).congr
    evt []
    unfold remainder mismatch canonPhys G
    abel

/-! ## Recovery -/

lemma small (a : Fin 3) (hx : Prism x) {s : ℋ (X 4)} (hs : On (m x) (A x a) s) :
    K.Bd (cost e) (f P i L x a s) := by
  have hv : K.Bd (cost e) (V P i L x) := ((D.forced P).rigidity hx).1
  have hu := (D.readout P hx).single hs
  have hb := hs.bd
  have ht : K.Bd (cost e) (s ⬝ᵥ V P i L x) := by est
  have hr := (D.offset P hx).add ht
  refine ((hu.mono (by price only)).add hr).congr ?_
  evt []
  exact sub_add_cancel ..

def vertical : ProbeMap := ⟨Complex.imCLM, rfl⟩
def diagonal : ProbeMap := ⟨Complex.reCLM + Complex.imCLM, by simp⟩

omit D [Epoch] [Kit] [Ladder] in
lemma complex {u : ℋ ℂ} (h : ∀ P : ProbeMap, K.Bd e (P.π u)) :
    K.Bd e u := by
  have hi : K.Bd e u.im := h vertical
  have hr : K.Bd e u.re := by
    simpa [diagonal] using (h diagonal).sub hi
  apply Scale.Bd.congr (x := u.re • (1 : ℂ) + u.im • Complex.I)
  · est
  · evt []; simp [Complex.real_smul]

/-- The continuous detection theorem. -/
public lemma quick : Quick (cost e) i L where
  metric {x} hx := by
    have h : K.Bd (cost e) (K.val ^ q • canonPhys i L x) :=
      ((D.forced vertical).rigidity hx).2
    have hu := h.sub (D.units hx _)
    simp only [sub_sub_cancel] at hu
    dominance only [hu, scale_mag hx]
  read a _ _ hx hs := complex (fun P => D.small P a hx hs)

end Detection

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Infer
