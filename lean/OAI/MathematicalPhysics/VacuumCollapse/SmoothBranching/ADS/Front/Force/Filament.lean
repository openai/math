module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Force.Pole
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.CapsWidth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsRoughAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSpectralAPI

/-!
# Filaments

We use two building blocks for the doubly reflected strip forcing. The smooth
component and the pulse away from both polar annuli are just smooth on each
hemisphere with good bounds on all derivatives (treated separately).
The singular component splits in two, supported in polar annuli. These are
called filaments here. They have conormal costs and are smooth even across the
wall.

In particular degree-one filaments, and also first derivatives of degree-zero
ones, have good temporal −1/2 cost (`Line` estimate). All also have good
bandwidth, from the action of vector fields in the polar calculus.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Force

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped RM.Charge Ultra.Auction Ultra.Grow

open Ultra Micro RM Years MeasureTheory Set Filter
open scoped Real ContDiff Topology ComplexConjugate
open scoped Years.TimePrice FastInstances FastInstances.Normed

/-! ## Smooth periodic data and support -/

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [Period]

structure Clean (f : ESU → E) : Prop where
  per : Per f
  cm : Cm ESU ∞ f

namespace Clean
variable {f : ESU → E} {g : ESU → F}

lemma one (h : Clean f) : Cm ESU 1 f := h.cm.of_le (by decide)

lemma pair (h : Clean f) (k : Clean g) : Clean (fun p => (f p, g p)) :=
  ⟨h.per.map₂ k.per _, h.cm.prodMk k.cm⟩

lemma smul (h : Clean f) {r : ESU → ℝ} (k : Clean r) :
    Clean (fun p => r p • f p) :=
  ⟨k.per.map₂ h.per (· • ·), k.cm.smul h.cm⟩

lemma const (c : E) : Clean (fun _ => c) := ⟨.const _, cm_const⟩

lemma add {k : ESU → E} (h : Clean f) (g : Clean k) :
    Clean (fun p => f p + k p) :=
  ⟨h.per.add g.per, h.cm.add g.cm⟩

lemma map (h : Clean f) (L : E →L[ℝ] F) : Clean (fun p => L (f p)) :=
  ⟨h.per.map L, h.cm.postcomp L.contDiff⟩

lemma e (h : Clean f) (i : Fin 4) : Clean (Ederiv i f) := by
  refine ⟨fun p => ?_, h.cm.Ederiv i⟩
  rw [← Ederiv_shift, show _ = f from funext h.per]

lemma sum {ι : Type} {r : ι → ESU → E} {s : Finset ι} (h : ∀ i ∈ s, Clean (r i)) :
    Clean (fun p => ∑ i ∈ s, r i p) :=
  ⟨fun p => Finset.sum_congr rfl fun i hi => (h i hi).per p,
    Cm.sum fun i hi => (h i hi).cm⟩

lemma vf (h : Clean f) {v : ESU → V 4} (hv : Clean v) :
    Clean (vfDer v f) :=
  sum fun i _ => (h.e i).smul (hv.map (ContinuousLinearMap.proj i))

lemma vfdiv {v : ESU → V 4} (hv : Clean v) : Clean (vfDiv v) :=
  sum fun i _ => (hv.map (ContinuousLinearMap.proj i)).e i

end Clean

end

lemma vf_dead {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ESU} {f : ESU → E} (h : f =ᶠ[𝓝 p] 0) (v) : vfDer v f =ᶠ[𝓝 p] 0 := by
  filter_upwards [h.eventually_nhds] with y hy
  exact Finset.sum_eq_zero fun i _ => by
    rw [show Ederiv i f y = 0 from
        (frD_congr _ i (show f =ᶠ[𝓝 y] (fun _ => 0) from hy)).trans (frD_const ..), smul_zero]

variable [Request] [Design] [Scene]

def launch [UIdx] := Icc (Action.Strip.time (-9)) (Action.Strip.time 0)

lemma small_time [Sparse] (x : ℝ) : Action.Strip.time x ≺ 1 ∧ Ev (0 < Action.Strip.time x) := by
  unfold Action.Strip.time r0 r2
  constructor <;> price []

lemma launch_interval [Sparse] : Ev (launch ⊆ Ioo 0 0.01) := by
  have : Ev (Action.Strip.time 0 < 0.01) := by aprice [(small_time 0).1]
  filter_upwards [(small_time (-9)).2, this] with _ l r t ht
  exact ⟨l.trans_le ht.1, ht.2.trans_lt r⟩

/-- Physical support on the ordinary positive period. -/
def Here [UIdx] (a : Bool) (p : ESU) : Prop :=
  p.1 ∈ launch ∧ Patch a 0.25 p

/-! ## Filament operations -/

section
open scoped RealArith
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A filament on one polar patch. Degree zero is the less singular case.
Degree one allows one extra inverse power of the width. -/
structure Fil (a : Bool) (s : Hy Slide) (c : Budget) (d : ℕ)
    (f : Hy (ESU → E)) : Prop where
  small : Small s
  clean : Ev (Clean f)
  away : Ev (∀ p : ESU, p.1 ∈ Icc 0 Yperiod → ¬Here a p → f =ᶠ[𝓝 p] 0)
  stria (l : Lens a s) : Ev (Here a l.x) → l.Con c (m / l.w ^ d) f

variable {a : Bool} {s : Hy Slide} {c : Budget} {d : ℕ}
  {f g : Hy (ESU → E)}

namespace Fil

lemma per (h : Fil a s c d f) : Ev (Per f) := h.clean.mono fun x => x.per

lemma cont (h : Fil a s c d f) : Ev (Continuous f) :=
  h.clean.mono fun x => x.cm.continuous

lemma mono (h : Fil a s c d f) {b : Budget} (hb : c ≤ b) : Fil a s b d f :=
  { h with stria := fun l e => (h.stria l e).mono_budget hb }

lemma add (h : Fil a s c d f) (k : Fil a s c d g) :
    Fil a s c d (fun p => f p + g p) where
  small := h.small
  clean := (h.clean.and k.clean).mono fun ⟨x,y⟩ => x.add y
  away := (h.away.and k.away).mono fun ⟨x,y⟩ p t a => by
    exact (zero_add (0 : ESU → E)) ▸ (x p t a).add (y p t a)
  stria l e := (h.stria l e).add (k.stria l e)

lemma map (h : Fil a s c d f) (L : E →L[ℝ] F) :
    Fil a s c d (fun p => L (f p)) where
  small := h.small
  clean := h.clean.mono fun x => x.map L
  away := h.away.mono fun x p t a => (x p t a).mono fun _ e =>
    (congrArg L e).trans (map_zero L)
  stria l e := (h.stria l e).map L

lemma product (h : Fil a s c d f) {r : Hy (ESU → ℝ)} {j : ℕ} (hr : Ev (Clean r))
    (cost : ∀ l : Lens a s, Ev (Here a l.x) →
      l.Con c (m / l.w ^ j) (fun p => r p • f p)) :
    Fil a s c j (fun p => r p • f p) where
  small := h.small
  clean := (h.clean.and hr).mono fun ⟨x,y⟩ => x.smul y
  away := h.away.mono fun x p t a => (x p t a).mono fun _ e => by simp [e]
  stria := cost

lemma deriv (h : Fil a s c d f) {v : Hy (ESU → V 4)} {k : Hy ℝ} {j : ℕ}
    (hv : Ev (Clean v))
    (cost : ∀ l : Lens a s, Ev (Here a l.x) →
      l.Con c (m / l.w ^ j) (fun p => k • vfDer v f p)) :
    Fil a s c j (fun p => k • vfDer v f p) where
  small := h.small
  clean := (h.clean.and hv).mono fun ⟨x,y⟩ => (x.vf y).smul (.const _)
  away := h.away.mono fun x p t a => (vf_dead (x p t a) v).mono fun _ e => by simp [e]
  stria := cost

lemma vf (h : Fil a s c d f) {v : Hy (ESU → V 4)} {j : ℕ}
    (hv : Ev (Clean v))
    (cost : ∀ l : Lens a s, Ev (Here a l.x) → l.Con c (m / l.w ^ j) (vfDer v f)) :
    Fil a s c j (vfDer v f) := by
  simpa only [one_smul] using h.deriv (j := j) (k := 1) hv (by simpa only [one_smul])

variable [Sparse]

lemma e (h : Fil a s c 0 f) (hc : tone ≤ c) (i : Fin 4) :
    Fil a s c 1 (Ederiv i f) := by
  have hv : Ev (Clean (unitV i)) := .of_forall (.const _)
  simpa only [vf_unit] using h.vf (j := 1) hv (fun l e => by
    simpa only [vf_unit, pow_zero, pow_one, inv_one, mul_one, div_eq_mul_inv] using
      (h.stria l e).e hc i)

lemma raise (h : Fil a s c 0 f) (hc : tone ≤ c) :
    Fil a s c 1 f :=
  { h with stria := fun l e => (h.stria l e).mono (by aprice [l.w_small, l.wp, hc]) }

lemma d_drift (h : Fil a s faint d f) (i : Fin 3) :
    Fil a s faint d (vfDer (drift a i) f) :=
  let t := tile_drift a i
  h.vf ((t.per.and t.smooth).mono fun g => ⟨g.1, g.2⟩) fun l e =>
    (h.stria l e).d_drift i

end Fil

/-! ## Supremum and line estimates -/
lemma Small.gap (h : Small s) (a : Bool) :
    Ev (∀ (t u : ℝ) (x : S3), m + |t-u| ≤
      2 * (gauge a s (t,x) + gauge a s (u,x))) := by
  have h' : Ev (∀ y, DifferentiableAt ℝ (Function.uncurry s) y ∧
      ‖fderiv ℝ (Function.uncurry s) y‖ ≤ 1/2) := by
    refine ev_forall.mpr fun y => Ev.and ?_ ?_
    · exact (h y 1).1.mono fun g => g.differentiableAt (by simp)
    · aprice [(h y).fderiv.val, Cost.faint_small]
  filter_upwards [h'] with _ g t u x
  have hs (θ) : |s t θ - s u θ| ≤ 1/2 * |t-u| := by
    have h := convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun x _ => (g x).1)
      (fun x _ => (g x).2) (mem_univ (u,θ)) (mem_univ (t,θ))
    rwa [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero,
      max_eq_left (norm_nonneg _)] at h
  have tr : |t-u| ≤ |skew a s (t,x)| + |skew a s (u,x)| +
      |s t (angle a (t,x)) - s u (angle a (t,x))| := by
    rw [show t-u = skew a s (t,x) - skew a s (u,x) +
          (s t (angle a (t,x)) - s u (angle a (t,x))) from by
        unfold skew lag tmr shim
        dsimp only
        rw [show angle a (u,x) = angle a (t,x) by cases a <;> rfl,
          show radius a (u,x) = radius a (t,x) by cases a <;> rfl]
        ring]
    exact (abs_add_le _ _).trans (by gcongr; exact abs_sub _ _)
  unfold gauge
  rarith [tr, hs (angle a (t,x)), m_pos]

variable [Sparse]

lemma Fil.val (h : Fil a s c d f) (p : Hy ESU) (hp : Ev (p.1 ∈ Icc 0 Yperiod)) :
    ‖f p‖ ≲[c] m / gauge a s p ^ d := by
  by_cases hx : Ev (Here a p)
  · obtain ⟨q,hq⟩ := shadow p (C := 0.01) ((launch_interval.and hx).mono fun ⟨g,j⟩ =>
      (abs_of_pos (g j.1).1).trans_le (g j.1).2.le)
    let l : Lens a s := ⟨⟨p,q,hq⟩,hx.mono (fun g => g.2.ann (by norm_num)), h.small⟩
    exact (h.stria l hx).val
  have hz : Ev (‖f p‖ = 0) := by
    filter_upwards [ev_not.mpr hx, h.away, hp] with _ j g t
    exact norm_eq_zero.mpr (g p t j).eq_of_nhds
  ugrow [hz]
omit [Sparse] in
lemma shift_into [UIdx] (p : ESU) :
    ∃ n : ℤ, (ESU.shift (n • Period.len) p).1 ∈ Icc 0 Yperiod := by
  obtain ⟨n,h⟩ := existsUnique_add_zsmul_mem_Ico Period.len_pos (p.1 : ℝ) 0
  refine ⟨n, ?_⟩
  rw [← len_eq]
  have g := h.1
  rw [zero_add] at g
  exact Ico_subset_Icc_self g

omit [Sparse] [NormedSpace ℝ E] in
lemma cost_everywhere (hp : Ev (Per f)) {A : Hy ℝ}
    (h : ∀ p : Hy ESU, Ev (p.1 ∈ Icc 0 Yperiod) → ‖f p‖ ≲[c] A) (p : Hy ESU) :
    ‖f p‖ ≲[c] A := by
  obtain ⟨n,hn⟩ := ev_exists.mp (.of_forall (shift_into p))
  have he : Ev (‖f (ESU.shift (n • Period.len) p)‖ = ‖f p‖) :=
    hp.mono fun g => congrArg _ (g.zshift n p)
  ugrow [h _ hn, he]

omit [Sparse] in
lemma gauge_ge (a : Bool) (s : Hy Slide) (p : Hy ESU) :
    Ev (0 < m ∧ m ≤ gauge a s p) :=
  .of_forall ⟨m_pos, le_add_of_nonneg_right (abs_nonneg _)⟩

lemma Fil.sup (h : Fil a s c 1 f) (p : Hy ESU) : ‖f p‖ ≲[c] 1 := by
  refine cost_everywhere h.per (fun q hq => ?_) p
  aprice [h.val q hq, gauge_ge a s q]

variable {I : Type} [Fintype I] {r : Hy (ESU → Arr I)}

lemma Fil.line (h : Fil a s c 1 r) (hc : tone ≤ c) : Line c r := by
  refine ⟨h.cont, h.sup, fun x => line_mass hc (fun t => ‖r (t,x)‖)
    (h.cont.mono fun g => (g.comp (continuous_id.prodMk continuous_const)).norm) ?_⟩
  intro t u ht hu
  have hg : Ev (m + |t-u| ≤ 2 * (gauge a s (t,x) + gauge a s (u,x))) :=
    (h.small.gap a).mono fun g => g t u x
  aprice [hg, gauge_ge a s (t,x), gauge_ge a s (u,x), h.val (t,x) ht, h.val (u,x) hu]

/-! ## Bandwidth -/

open Leak

lemma Cost.axes : Axes N m⁻¹ := by
  constructor <;> price [Cost.huge_m.same_poly]

section

omit [Sparse] [Fintype I] in
lemma induct_width {α : Type}
    (D : Hy (CField I) → Prop) (td : TestDom D)
    (G : Hy (α → COp I I)) (rdic : ∀ i, Ready D D (G i))
    (P : Hy (ESU → Arr I) → Prop) {A : Hy ℝ}
    (bound : ∀ (f : Hy (ESU → Arr I)), P f → OBall c 1 (coeff f) A)
    (step : ∀ i (f : Hy (ESU → Arr I)), P f → ∃ g : Hy (ESU → Arr I), P g ∧ Ev (coeff g = G i (coeff f)))
    (hr : P r) (dom : D (coeff r)) :
    Width c A G (coeff r) := by
  intro l
  suffices ∃ g : Hy (ESU → Arr I), P g ∧
      Ev (coeff g = wordsOp (l.map G) (coeff r)) from
    let ⟨_, h, e⟩ := this
    (bound _ h).congr e
  induction l with
  | nil => exact ⟨r, hr, .of_forall (by intro; simp)⟩
  | cons i l ih =>
    obtain ⟨f,h,e⟩ := ih
    obtain ⟨g,hg,eg⟩ := step i f h
    have app := (rdic i).mul_ap (ready_wordsOp td rdic l) dom
    refine ⟨g,hg,?_⟩
    filter_upwards [e,eg,app] with _ e₁ e₂ e₃
    rw [List.map_cons, wordsOp_cons, e₃, e₂, e₁]

variable [BaseAPI]

omit [Sparse] in
lemma Fil.full (h : Fil a s c d r) : Full (coeff r) :=
  fun t => h.clean.mono fun g => fits_full_coeff_infty g.per g.cm t

omit [BaseAPI] in
lemma Cost.period : Yperiod ≲[faint] 1 := by
  have : (M ^ (-1.011 : ℝ)) ≲[haze] 1 := by price [Cost.huge_M.same_poly]
  price [Yperiod_bounds, this, Cost.haze_faint]

lemma Fil.ball (h : Fil a s faint 1 r) : OBall faint 1 (coeff r) 1 := by
  obtain ⟨A,x,y⟩ := upper (fun p => ‖r p‖) h.sup
  refine ⟨_, (h.cont.and y).mono (fun ⟨c,g⟩ =>
    coeff_bound c MeasurableSet.univ (fun _ h => (h trivial).elim) g.1 g.2), ?_⟩
  simp only [len_eq]; aprice [x, Cost.period]

omit [BaseAPI] in
/-- Apply a momentum generator, at unit costs if tangent at width scale. -/
lemma Fil.mom (h : Fil a s faint 1 r)
    {v : Hy (ESU → V 4)} (hv : Ev (Clean v))
    (hv' : ∀ x : Dot, x.Ord faint 1 v)
    (ht : ∀ l : Lens a s, l.Con faint l.w (vfDer v (tmr a))) :
    Fil a s faint 1 (vfMom v r) := by
  have hvf : Fil a s faint 1 (vfDer v r) := by
    refine h.vf hv (fun l e => ?_)
    simpa only [mul_one] using (h.stria l e).tangent (B := 1) (hv' _)
      (by simpa only [one_mul] using ht l) .rfl
  have hb : Fil a s faint 1 (fun p => (vfDiv v p / 2) • r p) := by
    simp only [div_eq_inv_mul]
    let L : ℝ →L[ℝ] ℝ := (2 : ℝ)⁻¹ • .id ℝ ℝ
    apply h.product (hv.mono fun g => g.vfdiv.map L)
    intro l e
    have ho : l.Ord faint 1 (vfDiv v) := by
      apply In.sum
      exact fun i _ => Dot.Ord.e ((hv' _).eval i) i
    simpa only [one_mul] using
      ((l.lift Cost.tone_faint ho).map L).smul (h.stria l e)
  exact (hvf.add hb).map ((-Complex.I) • ContinuousLinearMap.id ℝ _)

variable [RoughAPI]

lemma Fil.width {α : Type} {K : Hy ℝ} {v : α → ESU → V 4}
    (h : Fil a s faint 1 r) (hk : 1 ≲[faint] K)
    (hv : ∀ i, Cm ESU ∞ (v i))
    (hc : ∀ i, Coeff faint 1 (v i))
    (ht : ∀ i (l : Lens a s), l.Con faint (K*l.w) (vfDer (v i) (tmr a))) :
    Width faint 1 (fun i => (K : ℂ)⁻¹ • momOp (v i)) (coeff r) := by
  refine induct_width Full Full.testDom _ ?_ (Fil a s faint 1)
    (fun _ g => g.ball) ?_ h h.full
  · intro i
    have x : (Probe.vector (v i)).Valid false faint := ⟨hc _, by simp⟩
    exact x.ready_full.smul _
  intro i f g
  let w : Hy (ESU → V 4) := K⁻¹ • v i
  have hw : Ev (Clean w) :=
    (hc i).per.mono fun p => (Clean.mk p (hv i)).smul (.const _)
  refine ⟨vfMom w f, g.mom hw ?_ ?_, ?_⟩
  · intro d
    change d.Ord faint 1 (fun p => K⁻¹ • v i p)
    charge [d.std (b := faint) (hv i).cmAt]
    aprice [hk]
  · intro l
    have ht' : l.Con faint l.w (fun p => K⁻¹ • vfDer (v i) (tmr a) p) := by
      charge [ht i l]; aprice [hk]
    unfold vfDer w
    simpa only [vfDer, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc] using ht'
  · filter_upwards [hw, g.clean] with _ x y
    rw [← momOp_coeff x.per x.one y.per y.one]
    unfold w
    rw [momOp_smul, ← Complex.ofReal_inv, Complex.coe_smul]

lemma Fil.band [ZAPI] (h : Fil a s faint 1 r) :
    FullBw N m⁻¹ (coeff r) := by
  refine ⟨Cost.axes, h.full, 1, .rfl,
    h.width Cost.axes.l_lo ZAPI.cm (fun z => ZAPI.coeff z) (fun z l => l.z_tmr z),
    h.width (v := unitV) Cost.axes.p_lo (fun _ => cm_const) (fun _ => ?_) ?_⟩
  · exact Coeff.const_std _
  · intro i l
    rw [show vfDer (unitV i) (tmr a) = _ from vf_unit i _]
    exact (l.coarse (l.tmr_ord.e i)).mono (by aprice [l.mw, gauge_ge a s l.x])

end

end

/-! ## Winding around time

Every input is supported in the interior of the *positive* period.
Winding agrees as germs even at its endpoints. -/

open Action.Strip (time time_mono)

section
variable [UIdx]

def early := Icc (time (-15)) (time 1)

lemma launch_early : launch ⊆ early :=
  Icc_subset_Icc (time_mono.monotone (by norm_num)) (time_mono.monotone (by norm_num))

structure Clear : Prop where
  period : 1 ≤ Yperiod
  start : 0 < time (-15)
  finish : time 1 < 0.01

lemma Clear.day (h : Clear) : early ⊆ Ioo 0 0.01 :=
  fun _ g => ⟨h.start.trans_le g.1, g.2.trans_lt h.finish⟩

lemma Clear.into (h : Clear) : early ⊆ Icc 0 Yperiod :=
  fun _ g => ⟨(h.day g).1.le, (h.day g).2.le.trans ((by norm_num : (0.01 : ℝ) ≤ 1).trans h.period)⟩

def winding (p : ESU) : ESU := (foldTime p.1, p.2)

variable {E : Type}

def wind (f : ESU → E) := f ∘ winding

lemma wind_per (f : ESU → E) : Per (wind f) := by
  intro p
  rw [len_eq]
  exact congrArg f (Prod.ext (foldTime_periodic p.1) rfl)

lemma wind_start (h : Clear) (f : ESU → E) (p : ESU) (hp : p.1 ∈ early) :
    wind f =ᶠ[𝓝 p] f := by
  filter_upwards [continuous_fst.continuousAt.eventually (isOpen_Ioo.eventually_mem (h.day hp))]
    with y hy
  have b : |(y.1 : ℝ)| < Yperiod/2 := abs_lt.mpr (by constructor <;> linarith [hy.1,hy.2,h.period])
  exact congrArg f (Prod.ext (foldTime_eq b) rfl)

lemma Clear.wrap (h : Clear) {t : ℝ}
    (ht : t ∈ Ioo (-0.01) (Yperiod + time (-15))) :
    foldTime t = t ∨ (t ∉ early ∧ foldTime t ∉ early) := by
  rcases lt_or_ge t (Yperiod/2) with g|g
  · exact .inl (foldTime_eq (abs_lt.mpr ⟨by linarith [h.period, ht.1],g⟩))
  have e : foldTime t = t-Yperiod := by
    have : time (-15) < 0.01 :=
      (time_mono (by norm_num : (-15 : ℝ) < 1)).trans h.finish
    unfold foldTime
    rw [← toIcoMod_sub, (toIcoMod_eq_self _).mpr]
    constructor <;> linarith [ht.2,h.period]
  rw [e]
  right
  exact ⟨fun x => by linarith [(h.day x).2,h.period], fun x => by linarith [ht.2,x.1]⟩

def Early [Zero E] (f : ESU → E) : Prop := ∀ p : ESU, p.1 ∉ early → f p = 0

lemma Early.germ [Zero E] {f : ESU → E} (h : Early f) (c : Clear)
    {p : ESU} (hp : p.1 ∈ Icc 0 Yperiod) :
    wind f =ᶠ[𝓝 p] f := by
  have x : p.1 ∈ Ioo (-0.01 : ℝ) (Yperiod + time (-15)) := by
    constructor <;> linarith [hp.1,hp.2,c.start]
  filter_upwards [continuous_fst.continuousAt.eventually (isOpen_Ioo.eventually_mem x)]
    with y hy
  rcases c.wrap hy with e|e
  · exact congrArg f (Prod.ext e rfl)
  · exact (h _ e.2).trans (h y e.1).symm

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma Early.clean {f : ESU → E} (h : Early f) (c : Clear) (smooth : Cm ESU ∞ f) :
    Clean (wind f) := by
  refine ⟨wind_per f, fun p => ?_⟩
  obtain ⟨n,hn⟩ := shift_into p
  have k := (smooth _).congr_of_eventuallyEq (h.germ c hn)
  have e : wind f ∘ ESU.shift (n • Period.len) = wind f := funext ((wind_per f).zshift n)
  exact e ▸ k.comp p (ESU.cd_shift _ _)

end

lemma clear_ev [Sparse] : Ev Clear := by
  have hy : Ev (1 ≤ Yperiod) := by price [Yperiod_bounds]
  have ht : Ev (time 1 < 0.01) := by aprice [(small_time 1).1]
  filter_upwards [hy,ht,(small_time (-15)).2] with _ x y z using ⟨x,z,y⟩
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma wind_fil [Sparse] {f : Hy (ESU → E)}
    {a : Bool} {s : Hy Slide} {c : Budget} {d : ℕ} (hs : Small s)
    (hf : Ev (Cm ESU ∞ f))
    (hz : Ev (∀ p, ¬Here a p → f p = 0))
    (cost : ∀ l : Lens a s, Ev (Here a l.x) → l.Con c (m / l.w ^ d) f) :
    Fil a s c d (wind f) := by
  have h : Ev (Early f) := hz.mono fun g p t => g p fun hp => t (launch_early hp.1)
  refine ⟨hs, ?_, ?_, fun l e => (cost l e).congr ?_⟩
  · filter_upwards [h, clear_ev, hf] with _ x y z using x.clean y z
  · filter_upwards [h, clear_ev, hz] with _ x y z p hp g
    refine (x.germ y hp).trans ?_
    have hc : IsClosed {p | Here a p} :=
      (isClosed_Icc.preimage continuous_fst).inter (patch_closed ..)
    exact (hc.isOpen_compl.eventually_mem g).mono z
  · filter_upwards [clear_ev, e] with _ c' g using wind_start c' f _ (launch_early g.1)

end

/-! ## Time gates and the optical function -/
section
variable [UIdx]

def clock (t : ℝ) : ℝ := r2⁻¹ * (t-r0)

lemma time_clock (t : ℝ) : time (clock t) = t := by
  rw [time, clock, mul_comm r2⁻¹, mul_assoc, inv_mul_cancel₀ r2_pos.ne', mul_one, add_sub_cancel]

def shutter (L R t : ℝ) := plateau L R (clock t)

namespace shutter

lemma smooth (L R : ℝ) : ContDiff ℝ ∞ (shutter L R) :=
  (plateau.smooth L R).comp (contDiff_const.mul (contDiff_id.sub contDiff_const))

lemma one {L R t : ℝ} (h : t ∈ Icc (time L) (time R)) : shutter L R t = 1 := by
  apply plateau.one
  constructor <;> apply time_mono.le_iff_le.mp <;> rw [time_clock]
  exacts [h.1,h.2]

lemma zero {L R t : ℝ} (h : t ∉ Ioo (time (L-0.01)) (time (R+0.01))) :
    shutter L R t = 0 :=
  plateau.zero fun g => h (by
    rw [← time_clock t]
    exact ⟨time_mono g.1, time_mono g.2⟩)

lemma early {L R : ℝ} (hL : -14 ≤ L) (hR : R ≤ 0.9) :
    Early (fun p => shutter L R p.1) :=
  fun _ hp => zero fun g => hp ⟨(time_mono (by linarith)).le.trans g.1.le,
    g.2.le.trans (time_mono (by linarith)).le⟩

end shutter

/-- Final taper on the drive. -/
def veilLine := shutter (-10) 0.3

def veil := wind (fun p => veilLine p.1)

/-- Slightly narrower. -/
def inset := wind (fun p => shutter (-9.5) 0.1 p.1)

lemma veilLine_mem (t : ℝ) : veilLine t ∈ Icc 0 1 :=
  plateau.mem ..

lemma veilLine_supp {t : ℝ} (h : t ∉ Icc (time (-11)) (time 0.5)) : veilLine t = 0 :=
  shutter.zero fun g => h
    ⟨(time_mono (by norm_num)).le.trans g.1.le, g.2.le.trans (time_mono (by norm_num)).le⟩

lemma veilLine_early : Early (fun p => veilLine p.1) :=
  shutter.early (by norm_num) (by norm_num)

lemma inset_or (p : ESU) : veil p = 1 ∨ inset p = 0 := by
  by_cases h : (winding p).1 ∈ Icc (time (-10)) (time 0.3)
  · exact .inl (shutter.one h)
  exact .inr (shutter.zero fun g => h
    ⟨(time_mono (by norm_num)).le.trans g.1.le, g.2.le.trans (time_mono (by norm_num)).le⟩)

lemma inset_launch (c : Clear) {p : ESU} (h : p.1 ∈ launch) :
    inset p = 1 :=
  (wind_start c _ p (launch_early h)).eq_of_nhds.trans (shutter.one
    (Icc_subset_Icc (time_mono (by norm_num)).le (time_mono (by norm_num)).le h))

def watchLine (p : ESU) : ℝ := shutter (-12) 0.7 p.1 * p.1

def watch := wind watchLine

def query (a : Bool) (p : ESU) : ℝ :=
  watch p - tape a p - Action.Strip.edgeTime

lemma watch_early : Early watchLine := by
  intro p hp
  unfold watchLine
  exact mul_eq_zero_of_left (shutter.early (by norm_num) (by norm_num) p hp) _

lemma query_eq {a : Bool} (c : Clear) {p : ESU}
    (ht : p.1 ∈ Icc (time (-11)) (time 0.5)) (hp : Patch a 0.35 p) :
    query a p = lag a p := by
  have t : p.1 ∈ Icc (time (-12)) (time 0.7) :=
    Icc_subset_Icc (time_mono (by norm_num)).le (time_mono (by norm_num)).le ht
  have e : p.1 ∈ early :=
    Icc_subset_Icc (time_mono (by norm_num)).le (time_mono (by norm_num)).le ht
  rw [query, tape, hp.mask, one_mul, watch, (wind_start c _ p e).eq_of_nhds,
    watchLine, shutter.one t, one_mul]
  rfl

lemma query_launch {a : Bool} (c : Clear) {p : ESU} (h : Here a p) :
    query a =ᶠ[𝓝 p] lag a := by
  have t : ∀ᶠ y in 𝓝 p, y.1 ∈ Icc (time (-11)) (time 0.5) :=
    continuous_fst.continuousAt (Icc_mem_nhds
      ((time_mono (by norm_num)).trans_le h.1.1) (h.1.2.trans_lt (time_mono (by norm_num))))
  filter_upwards [t,h.2.near (j := 0.35) (by norm_num)] with y ht hp using query_eq c ht hp

end

variable [Sparse]

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Hy (ESU → E)}
  {c : Budget} {A : Hy ℝ}

/-- Coefficient costs for a winding, testing only where the original may be supported. -/
lemma wind_coeff (sm : Ev (Cm ESU ∞ f)) (e : Ev (Early f))
    (h : ∀ d : Dot, Ev (d.x.1 ∈ early) → d.Ord c A f) :
    Coeff c A (wind f) := by
  have cl : Ev (Clean (wind f)) := by
    filter_upwards [clear_ev,e,sm] with _ clear early s using early.clean clear s
  refine ⟨.of_forall (wind_per _), fun _ =>
    cl.mono (fun g => g.cm.of_le (WithTop.coe_le_coe.mpr le_top)), fun is => ?_⟩
  refine cost_everywhere (.of_forall fun p => ?_) ?_
  · rw [← Ederivs_shift, show _ = wind f from funext (wind_per _)]
  intro p hp
  by_cases t : Ev (p.1 ∈ early)
  · have g : Ev (|(p.1 : ℝ)| ≤ 1) := by
      filter_upwards [t, clear_ev] with _ x clear
      rw [abs_of_pos (clear.day x).1]
      exact (clear.day x).2.le.trans (by norm_num)
    obtain ⟨q,hq⟩ := shadow p g
    let d : Dot := ⟨p,q,hq⟩
    have ho : d.Ord c A (wind f) :=
      (h d t).congr ((clear_ev.and t).mono fun ⟨x,y⟩ => wind_start x f _ y)
    exact (ho.es is).val
  have z : Ev (‖Ederivs is (wind f) p‖ = 0) := by
    filter_upwards [ev_not.mpr t, hp, clear_ev,e] with _ x y clear g
    have eq : wind f =ᶠ[𝓝 p] 0 :=
      (g.germ clear y).trans
        (((isClosed_Icc.preimage continuous_fst).isOpen_compl.eventually_mem x).mono g)
    rw [norm_eq_zero, Ederivs, frDs_congr _ is eq, frDs_zero]
    rfl
  ugrow [z]

end

lemma Cost.clock : r2⁻¹ ≲[tone] 1 := by
  have h : Huge 0 r2⁻¹ := by
    unfold r2
    intro x hx; obtain ⟨a,ha⟩ := std_zero_iff.mp hx
    price [ha]
  exact h.same_poly.1.mono Cost.strap_tone

lemma shutter.ord (L R : ℝ) (d : Dot) (h : Ev (d.x.1 ∈ Force.early)) :
    d.Ord tone 1 (fun p => shutter L R p.1) := by
  have t : d.Ord tone 1 (fun p => clock p.1) := by
    unfold clock
    charge [d.time (b := tone)]; aprice [Cost.r0_small, Cost.clock]
  refine t.post (.of_compact (s := Icc (-15) 1) isCompact_Icc
    (fun _ _ => (plateau.smooth L R).contDiffAt) ?_)
  filter_upwards [h] with _ g
  constructor <;> apply time_mono.le_iff_le.mp <;> rw [time_clock]
  exacts [g.1,g.2]

lemma shutter.coeff {L R : ℝ} (hL : -14 ≤ L) (hR : R ≤ 0.9) :
    Coeff tone 1 (wind (fun p => shutter L R p.1)) :=
  wind_coeff (.of_forall (ESU.cm_fst.postcomp (smooth L R)))
    (.of_forall (early hL hR)) (ord L R)

lemma veil_coeff : Coeff tone 1 veil :=
  shutter.coeff (by norm_num) (by norm_num)

lemma inset_coeff : Coeff tone 1 inset :=
  shutter.coeff (by norm_num) (by norm_num)

omit [Sparse] in
private lemma cm_watch [UIdx] : Cm ESU ∞ watchLine :=
  (ESU.cm_fst.postcomp (shutter.smooth ..)).mul ESU.cm_fst

lemma watch_coeff : Coeff tone 1 watch :=
  wind_coeff (.of_forall cm_watch) (.of_forall watch_early)
    (fun d h => ((shutter.ord _ _ d h).mul d.time).mono (by ugrow []))

lemma query_coeff [RoughAPI] (a : Bool) : Coeff tone 1 (query a) :=
  (watch_coeff.sub (tile_tape a).coeff).sub (.const (by ugrow [Cost.edge]))

lemma query_clean (a : Bool) : Ev (Clean (query a)) := by
  filter_upwards [clear_ev, (tile_tape a).smooth, (tile_tape a).per] with _ c sm p
  have h := watch_early.clean c cm_watch
  exact ⟨(h.per.sub p).sub (.const _), (h.cm.sub sm).sub cm_const⟩

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Hy (ESU → E)}
  {a : Bool} {s : Hy Slide}

/-- Gain of one degree for multiplication by the optical function. -/
lemma Fil.delay (h : Fil a s faint 1 f) :
    Fil a s faint 0 (fun p => query a p • f p) := by
  refine h.product (query_clean a) ?_
  intro l e
  have q := l.con_lag.congr (f' := query a)
    ((clear_ev.and e).mono fun ⟨x,y⟩ => query_launch x y)
  exact (q.smul (h.stria l e)).mono (by aprice [l.wp])

omit [Sparse] in
/-- Use support to test scalar commutations. -/
lemma Fil.off {d : ℕ} {c : Budget} (h : Fil a s c d f) {r : Hy (ESU → ℝ)}
    (hr : Ev (Per r)) (hz : Ev (∀ p, Here a p → r p = 0)) :
    Ev (∀ p, f p ≠ 0 → r p = 0) := by
  filter_upwards [h.away,h.per,hr,hz] with _ away per per' z p hp
  obtain ⟨n,hn⟩ := shift_into p
  rw [← per'.zshift n p]
  refine z _ (by_contra fun g => hp ?_)
  rw [← per.zshift n p]
  exact (away _ hn g).eq_of_nhds

end

/-! ## The ember class

Images under operators of order −1. Closed under standard finite sums so
that the user needn't track the index set. This includes the degree-zero
filaments themselves, by an elementary elliptic rewrite. Thus estimates
for transfer operators need treat just the one model case. -/

/-- Images of singular filaments. -/
inductive Ember (c : Budget) {J : Type} : Hy (CField J) → Prop
  | gen {I : Type} [Fintype I] {a : Bool} {s : Hy Slide} {f : Hy (ESU → Arr I)}
      {X : Hy (COp I J)}
      (want : Fil a s c 1 f) (viaOp : Smooth .base 1 (-1) X) : Ember c (X (coeff f))
  | zero : Ember c 0
  | add {x y : Hy (CField J)} : Ember c x → Ember c y → Ember c (x + y)
  | congr {x y : Hy (CField J)} : Ember c x → Ev (x = y) → Ember c y

variable {I J : Type} {x : Hy (CField I)} {c : Budget}

omit [Sparse] in
lemma Ember.sum {α : Type} (s : Finset α) {f : Hy (α → CField I)}
    (h : ∀ i ∈ s, Ember c (f i)) :
    Ember c (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact .add (h i (by simp)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

variable [Fintype I] [Fintype J]

omit [Sparse] in
lemma weight_smooth [SpectralAPI] (n : ℝ) :
    Smooth (I := I) .base 1 n (MatOp.weight (full n)) := by
  classical
  have h := (principal_lam (I := I) (f := fun _ => 1) contDiff_const
    ⟨1,0,fun _ _ => rfl⟩ n (d := 1) (.of_forall zero_lt_one)).smooth
  simpa only [Complex.real_smul, mul_one, MatOp.weight_eq, full_apply] using h

variable [BaseAPI] [RoughAPI]

omit [Sparse] in
lemma Ember.smooth (h : Ember c x) {X : Hy (COp I J)} (hx : Smooth .base 1 0 X) :
    Ember c (X x) := by
  change Ember c (@x) at h
  induction h with
  | gen hf hg =>
    exact (.gen hf (by simpa only [mul_one, zero_add] using hx.mul hg) : Ember ..).congr
      (hx.ready.mul_ap hg.ready hf.full)
  | zero => simp only [map_zero]; exact .zero
  | add _ _ a b => simp only [map_add]; exact a.add b
  | congr _ e a => exact a.congr (e.mono fun g => congrArg _ g)

omit [Sparse] in
lemma Ember.neg (h : Ember c x) : Ember c (-x) := by
  have k := h.smooth Smooth.one.neg
  simpa [MatOp.neg_ap] using k

lemma Fil.ember [SpectralAPI] {a : Bool} {s : Hy Slide} {f : Hy (ESU → Arr I)}
    (h : Fil a s c 0 f) (hc : tone ≤ c) : Ember c (coeff f) := by
  let W : Hy (COp I I) := MatOp.weight (RM.full (-2))
  have w : Smooth .base 1 (-2) W := weight_smooth _
  have A : Ember c (W (coeff f)) := .gen (h.raise hc) (w.order (by norm_num))
  have B (i : Fin 4) : Ember c (W ((frameOp i ⊚ frameOp i) (coeff f))) := by
    have r : Smooth (I := I) .base 1 1 (frameOp i) := Smooth.frameOp _
    have g := h.e hc i
    have hX : Smooth .base 1 (-1) (W ⊚ frameOp i) := by
      convert w.mul r using 1
      · simp
      · norm_num
    apply (Ember.gen g hX).congr
    filter_upwards [h.clean, r.ready.mul_ap r.ready h.full, w.ready.mul_ap r.ready g.full]
      with _ k e e'
    rw [e', e, coeff_Ederiv k.per k.one]
  have C : Ember c (W (MatOp.weight (RM.full 2) (coeff f))) := by
    apply (A.add (Ember.sum Finset.univ (fun i _ => B i)).neg).congr
    refine .of_forall ?_
    intro
    rw [← frameOp_lap, MatOp.sub_ap, MatOp.sum_ap, map_sub, map_sum, MatOp.one_ap]
    rfl
  apply C.congr
  refine .of_forall ?_
  intro
  funext i
  unfold W
  rw [MatOp.weight_ap, MatOp.weight_ap, full_apply, full_apply,
    ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add (lam_pos _)]
  simp

lemma Ember.energy (h : Ember c (@x)) (hc : tone ≤ c) :
    OBall c (full 0.5) x m := by
  induction h with
  | gen hf hx =>
    have g := (hx.mono_budget c.base_le).shift.bound 0.5
    rw [show (0.5 : ℝ) + -1 = -0.5 by norm_num] at g
    refine ((g.ap (((hf.line hc).temp_cost hc).wmono_ev ?_)).trans (by ugrow []))
    refine .of_forall (fun p => ?_)
    rw [Lane.wt, full_apply, temp_apply]
    exact Real.rpow_le_rpow_of_nonpos (tlam_pos _) (tlam_le_lam _) (by norm_num)
  | zero => exact .zero
  | add _ _ a b => exact a.add b
  | congr _ e a => exact a.congr e

open Leak

lemma Ember.band [ZAPI] [BandAPI] (h : Ember c (@x)) (hc : c ≤ faint) :
    FullBw N m⁻¹ x := by
  induction h with
  | gen hf hx =>
    exact (hf.mono hc).band.rough (hx.mono_budget faint.base_le).rough .rfl
  | zero => exact .zero Cost.axes
  | add _ _ a b => exact a.add b
  | congr _ e a => exact a.congr e

lemma Fil.temp [SpectralAPI] {a : Bool} {s : Hy Slide} {f : Hy (ESU → Arr I)}
    (h : Fil a s c 0 f) (hc : tone ≤ c) :
    OBall c (RM.temp 0.5) (coeff f) m :=
  ((h.ember hc).energy hc).wmono_ev (.of_forall (temp_le_full (by norm_num)))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Force
