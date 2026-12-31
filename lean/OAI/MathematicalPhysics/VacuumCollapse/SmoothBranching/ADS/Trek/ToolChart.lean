module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Trek.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.LR.Chart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.JPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Leg toolbox

* More on the conormal jet estimates `CJ` with budgets.
  Includes composition via control of time and retarded time jets.
* Dictionary of coordinate terms.
* Comparisons among the scales (some lemmas intended also as pricing hints).
* Logarithmic interpolation and a chart for outgoing rays.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Trek

open scoped Extensions.Matrix

set_option autoImplicit false

sb_fix_matrix

@[expose] public section
noncomputable section

open scoped Ultra.Auction Ultra.JPrice

open Set Filter Ultra Past Align Exit
open Past.LR (t)
open Launch (bh)
open Layer (Window grade)
open scoped ContDiff Real Matrix Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

section Jets

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {p : Hy (V 4)} {B B' : Budget} {k k' : ℕ} {a a' : Hy ℝ}
  {f g : Hy (V 4 → E)}

namespace CJ

theorem jet (hf : CJ B k a f p) : JetAt B k a (f ∘ LR.chart p) 0 := hf

theorem mono (hf : CJ B k a f p) (ha : a ≲[B] a') : CJ B k a' f p := hf.jet.mono ha

theorem mono_budget (hf : CJ B k a f p) (hb : B ≤ B') : CJ B' k a f p :=
  hf.jet.mono_budget hb

theorem of_le (hf : CJ B k a f p) (hl : k' ≤ k) : CJ B k' a f p :=
  hf.jet.of_le (ev_const.mpr hl)

theorem of_J (hf : LR.J k a f p) : CJ B k a f p := hf.jet.mono_budget (B.base_le)

theorem basic (hf : CJ B k a f p) : ∃ a' : Hy ℝ, a' ≲[B] a ∧ LR.J k a' f p :=
  ⟨_, hf.jet.bound, hf.jet.cd, .refl _⟩

theorem reg (hf : CJ B k a f p) (hp : LR.Good p) : LR.Reg k f p :=
  let ⟨_, _, h⟩ := hf.basic
  h.reg hp

theorem val (hf : CJ B k a f p) (hp : LR.Good p) : ‖f p‖ ≲[B] a :=
  let ⟨_, ha, h⟩ := hf.basic
  .trans (by aprice [h.val hp]) ha

theorem congr (hf : CJ B k a f p) (hp : LR.Good p) (he : Ev (g =ᶠ[𝓝 p] f)) : CJ B k a g p :=
  let ⟨_, ha, h⟩ := hf.basic
  (of_J (h.congr hp he)).mono ha

protected theorem Z (hf : CJ B (k + 1) a f p) (hp : LR.Good p) (i : Fin 4) :
    CJ B k a (LR.Z i f) p :=
  let ⟨_, ha, h⟩ := hf.basic
  (of_J (h.Z hp i)).mono ha

protected theorem X (hf : CJ B (k + 1) a f p) (hp : LR.Good p) (i : Fin 3) :
    CJ B k ((t p)⁻¹ * a) (LR.X i f) p :=
  let ⟨_, ha, h⟩ := hf.basic
  (of_J (h.X hp i)).mono (.mul .rfl ha)

protected theorem pd (hf : CJ B (k + 1) a f p) (hp : LR.Good p) (i : Fin 4) :
    CJ B k ((LR.Q p)⁻¹ * a) (pd i f) p :=
  let ⟨_, ha, h⟩ := hf.basic
  (of_J (h.pd hp i)).mono (.mul .rfl ha)

protected theorem grad (hf : CJ B (k + 1) a f p) (hp : LR.Good p) :
    CJ B k ((LR.Q p)⁻¹ * a) (grad f) p :=
  let ⟨_, ha, h⟩ := hf.basic
  (of_J (h.grad hp)).mono (.mul .rfl ha)

end CJ

/-! ### Composition -/

open Past.LR (θ n Q coord)

section
variable {x : Hy F} {v : Hy (F → V 4)}

theorem coord_jet (hp : LR.Good p) (hx : Ev (v x = p))
    (hv : JetAt B k (t p) v x) (hq : JetAt B k (Q p) (Q ∘ v) x) :
    JetAt B k 1 (coord p ∘ v) x := by
  have ht : JetAt B k (t p) (t ∘ v) x := hv.apply 0
  have et : Ev (t (v x) = t p) := hx.mono fun h => congrArg _ h
  have hn : JetAt B k 1 (n ∘ v) x := by
    show JetAt B k 1 (fun y => (t (v y))⁻¹ • sp (v y)) x
    ajprice [ht, hv, et, hp.t_pos]
  have eq : Ev (θ p = Q p / t p) :=
    hp.t_pos.mono fun h => (eq_div_iff h.ne').mpr ((mul_comm ..).trans (LR.t_mul_θ p))
  have hθ : JetAt B k (θ p) (θ ∘ v) x := by
    have : JetAt B k (θ p) (fun y => Q (v y) / t (v y)) x := by
      ajprice [ht, hq, et, hp.t_pos, eq]
    apply this.congr
    filter_upwards [et, hp.t_pos, ht.cd] with i ei hi hc
    have h : 0 < t (v x) := ei.symm ▸ hi
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds h)] with y hy
    exact (eq_div_iff (ne_of_gt hy)).mpr ((mul_comm ..).trans (LR.t_mul_θ (v y)))
  have eθ : Ev (θ (v x) = θ p) := hx.mono fun h => congrArg _ h
  have hs : JetAt B k 1 (fun y => √(θ p / θ (v y))) x := by
    ajprice [hθ, eθ, hp.θ_pos]
  unfold LR.coord Function.comp
  ajprice [ht, hn, hs, hp.t_pos, hp.n_bound]

theorem CJ.jet_comp (hf : CJ B k a f p) (hp : LR.Good p) (hx : Ev (v x = p))
    (hv : JetAt B k (t p) v x) (hq : JetAt B k (Q p) (Q ∘ v) x) :
    JetAt B k a (f ∘ v) x := by
  have e : Ev ((coord p ∘ v) x = 0) := (hp.ev.and hx).mono fun h =>
    show coord p (v x) = 0 by rw [h.2, h.1.coord_self]
  apply ((coord_jet hp hx hv hq).comp_left (hf.jet.congr_point (e.mono Eq.symm)) (.const k)).congr
  filter_upwards [hp.ev, hx, hv.cd] with i hi he hc
  filter_upwards [hc.continuousAt.eventually (he.symm ▸ hi.eventually)] with y hy
  exact congrArg f (hi.chart_coord hy).symm

end

theorem good_of_ret (hp : Ev (0 < ret p)) : LR.Good p :=
  hp.mono fun h => sub_pos.mp h

theorem good_of_one (hp : Ev (1 ≤ ret p)) : LR.Good p :=
  good_of_ret (hp.mono fun h => zero_lt_one.trans_le h)

/-- Useful as a pricing hint. -/
theorem costs (hp : LR.Good p) :
    Ev (0 ≤ r p ∧ r p < t p ∧ ret p = t p - r p ∧ ret p ≤ Q p ∧ Q p ≤ 2 * ret p) :=
  hp.ev.mono fun h => ⟨rad_nonneg _, h, rfl, h.sub_le_Q, h.Q_le_twice⟩

section
variable {x : Hy F} {v : Hy (F → V 4)}

theorem Q_of_ret (p : V 4) (ht : 0 < t p) :
    Q p = ret p * ((2 * t p - ret p) / t p) := by
  have : 2 * t p - ret p = t p + r p := by
    change 2 * t p - (t p - r p) = _
    ring
  rw [this, ← mul_div_assoc, eq_div_iff ht.ne', mul_comm, LR.t_mul_Q ht.ne']
  rfl

theorem jet_Q_of_ret (hp : LR.Good p) (hx : Ev (v x = p))
    (ht : JetAt B k (t p) (t ∘ v) x) (hu : JetAt B k (ret p) (ret ∘ v) x) :
    JetAt B k (Q p) (Q ∘ v) x := by
  have et : Ev (t (v x) = t p) := hx.mono fun h => congrArg _ h
  have : JetAt B k (Q p)
      (fun y => ret (v y) * ((2 * t (v y) - ret (v y)) / t (v y))) x := by
    ajprice [ht, hu, costs hp, et]
  apply this.congr
  filter_upwards [hp.t_pos, et, ht.cd] with i hi he hc
  have h : 0 < t (v x) := he.symm ▸ hi
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds h)] with y hy using Q_of_ret _ hy

theorem CJ.jet_ret (hf : CJ B k a f p) (hp : LR.Good p) (hx : Ev (v x = p))
    (hv : JetAt B k (t p) v x) (hu : JetAt B k (ret p) (ret ∘ v) x) :
    JetAt B k a (f ∘ v) x :=
  hf.jet_comp hp hx hv (jet_Q_of_ret hp hx (hv.apply 0) hu)

/-- Away from the front, ordinary annular chart cost suffices. -/
theorem CJ.jet_away (hf : CJ B k a f p) (hp : LR.Good p) (hx : Ev (v x = p))
    (hv : JetAt B k (t p) v x) (hu : t p ≲[B] ret p) :
    JetAt B k a (f ∘ v) x := by
  apply hf.jet_comp hp hx hv
  have et : Ev (t (v x) = t p) := hx.mono fun h => congrArg _ h
  have ht : JetAt B k (t p) (t ∘ v) x := hv.apply 0
  change JetAt B k (Q p) (fun y => t (v y) - (sp (v y) ⬝ᵥ sp (v y)) / t (v y)) x
  ajprice [hv, ht, hu, costs hp, et]

end

/-! ### The two radial variables -/

open Past.LR (chart)

/-- Pricing hint at the chart center. -/
theorem center (hp : LR.Good p) :
    Ev (t (chart p 0) = t p ∧ r (chart p 0) = r p ∧ ret (chart p 0) = ret p) :=
  hp.ev.mono fun h => by rw [h.chart_zero]; exact ⟨rfl, rfl, rfl⟩

theorem j_r (k : ℕ) (hp : LR.Good p) (hr : t p ≲ r p) : LR.J k (t p) r p := by
  unfold r
  ajprice [hp.j_sp (k := k), costs hp, center hp, hr]

theorem j_ang (k : ℕ) (hp : LR.Good p) (hr : t p ≲ r p) : LR.J k 1 ang p := by
  unfold ang
  ajprice [hp.j_sp (k := k), costs hp, center hp, hr]

theorem j_ret (k : ℕ) (hp : LR.Good p) (hr : t p ≲ r p) :
    LR.J k (ret p) ret p := by
  have h : LR.J k (ret p) (fun q => (t q * Q q) / (t q + r q)) p := by
    ajprice [LR.j_t (k := k) p, hp.j_Q (k := k), j_r k hp hr, costs hp, center hp]
  apply h.congr_inside hp
  rintro _ q hq
  rw [LR.t_mul_Q hq.t_pos.ne']
  exact (mul_div_cancel_right₀ _ (add_pos_of_pos_of_nonneg hq.t_pos (rad_nonneg _)).ne').symm

end Jets

/-! ### Coordinate dictionary -/

lemma ret_eq (p : V 4) : ret p = t p - r p := rfl

lemma r_tx (s : ℝ) (x : V 3) : r (tx s x) = rad x := congrArg rad (sp_tx ..)

lemma ang_tx (s : ℝ) (x : V 3) : ang (tx s x) = dir x := congrArg dir (sp_tx ..)

lemma t_smul (c : ℝ) (p : V 4) : t (c • p) = c * t p := rfl

lemma r_smul {c : ℝ} (hc : 0 < c) (p : V 4) : r (c • p) = c * r p := by
  unfold r
  rw [sp_smul, rad_smul, abs_of_pos hc]

lemma ret_smul {c : ℝ} (hc : 0 < c) (p : V 4) : ret (c • p) = c * ret p := by
  rw [ret_eq, t_smul, r_smul hc, ← mul_sub, ret_eq]

lemma ang_smul {c : ℝ} (hc : 0 < c) (p : V 4) : ang (c • p) = ang p := by
  unfold ang
  rw [sp_smul, dir_smul hc]

section
variable [Request] [Design] [Moment] (b : Band) (p : V 4)

lemma t_rise : t (rise b p) = m * (t p - b.shift) := congrArg _ (b.time_unshifted p)

lemma sp_rise : sp (rise b p) = m • sp p := by
  rw [rise, tag, sp_smul, b.sp_unshifted]

lemma r_rise : r (rise b p) = m * r p := by
  rw [rise, tag, r_smul m_pos, r, b.sp_unshifted]

lemma ret_rise : ret (rise b p) = m * (ret p - b.shift) := by
  rw [rise, tag, ret_smul m_pos, b.ret_unshifted]

lemma ang_rise : ang (rise b p) = ang p := by
  rw [rise, tag, ang_smul m_pos, ang, b.sp_unshifted]

lemma rise_sink : rise b (sink b p) = p := by
  rw [rise, sink, tag, b.unshifted_shifted, smul_inv_smul₀ m_pos.ne']

lemma sink_rise : sink b (rise b p) = p := by
  rw [rise, sink, tag, inv_smul_smul₀ m_pos.ne', b.shifted_unshifted]

lemma t_sink : t (sink b p) = m⁻¹ * t p + b.shift := b.time_shifted _

lemma sp_sink : sp (sink b p) = m⁻¹ • sp p := by
  rw [sink, b.sp_shifted, sp_smul]

lemma r_sink : r (sink b p) = m⁻¹ * r p := by
  unfold r
  rw [sp_sink, rad_smul, abs_of_pos (inv_pos.mpr m_pos)]

lemma ret_sink : ret (sink b p) = m⁻¹ * ret p + b.shift := by
  rw [sink, b.ret_shifted, ret_smul (inv_pos.mpr m_pos)]

lemma ret_sink_layer : ret (sink b p) = Layer.ret p + b.shift := by
  rw [ret_sink, Layer.ret, div_eq_inv_mul]
  rfl

lemma ang_sink : ang (sink b p) = ang p := by
  rw [← ang_rise b, rise_sink]

lemma cd_rise {k : ℕ∞ω} : ContDiff ℝ k (rise b) :=
  by unfold rise tag Band.unshifted; fun_prop

lemma cd_sink {k : ℕ∞ω} : ContDiff ℝ k (sink b) :=
  by unfold sink Band.shifted; fun_prop

lemma rise_cont : Continuous (rise b) := (cd_rise (k := 0) b).continuous
lemma sink_cont : Continuous (sink b) := (cd_sink (k := 0) b).continuous

lemma inCore_sink (g : Rep) : inCore b g (sink b p) = Canvas.phys 1 g p :=
  congrArg (Canvas.phys 1 g) (rise_sink b p)

lemma inCore_shift (g : Rep) : inCore b g = Canvas.shift (-b.shift) (Align.corePhysical g) := by
  have h := Canvas.phys_dilate 1 m_pos g
  rw [one_mul] at h
  exact congrArg (Canvas.shift (-b.shift)) h.symm

lemma inCore_sub (g f : Rep) : inCore b (g - f) = inCore b g - inCore b f :=
  funext fun _ => smul_sub ..

lemma from_inCore {p : V 4} (g : Rep) (hp : r p < π / 2) :
    g p = Canvas.factor 1 p ^ 2 • inCore b g (sink b p) := by
  rw [inCore_sink]
  exact (Canvas.coat_phys zero_lt_one (by simpa only [one_mul] using hp)).symm

end

/-! ### Scales and pricing hints -/

lemma huge {x : Hy ℝ} (hx : Ev (0 < x)) (hl : 1 ≺ x) : Huge 0 x := by
  intro c hc
  obtain ⟨_, h⟩ := std_zero_iff.mp hc
  aprice [hx, hl, h]

/-- Strict comparison for the polynomial budget from comparison with
each power. -/
lemma sharp_poly {x a b : Hy ℝ} (hx : Huge 0 x)
    (ha : ∀ n : ℕ, x ^ n * a ≺ b) :
    a ≺[Budget.poly 0 x] b := by
  rw [hx.strict_poly_iff]
  intro c hc
  obtain ⟨C, h⟩ := std_zero_iff.mp hc
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have e : Ev (x ^ n * |a| < |b|) := by aprice [ha n]
  filter_upwards [h, e, hx.one_lt] with i hi he hx
  apply lt_of_le_of_lt _ he
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [hi, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hx.le hn.le

lemma pay_poly {x a b : Hy ℝ} (hx : Huge 0 x) (h : a ≲[Budget.poly 0 x] b) :
    ∃ n : ℕ, Ev (|a| ≤ x ^ n * |b|) := by
  obtain ⟨c, hc, he⟩ := hx.bound_poly_iff.mp h
  obtain ⟨C, h⟩ := std_zero_iff.mp hc
  obtain ⟨n, hn⟩ := exists_nat_gt C
  refine ⟨n, ?_⟩
  filter_upwards [h, he, hx.one_lt] with i hi he hx
  refine he.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  rw [hi, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hx.le hn.le

section
open scoped RealArith
variable [Request] [Design] [Scene] [Sparse]

lemma hHuge : Huge 0 h⁻¹ := by
  apply huge <;> price []

lemma loss : Ev (0 < h) ∧ h ≺ 1 ∧ h ≐[bh] 1 := by
  have hp : Ev (0 < h) := .of_forall h_pos
  exact ⟨hp, by price [], by aprice [hHuge.same_poly, hp]⟩

lemma log_gap : h * Real.log m ≺ 1 := by
  have he : Ev (Real.log m = S 800 * Real.log d) := .of_forall (Real.log_rpow d_pos _)
  have hm : h * (S 800 * Real.log d) ≺ 1 := by price []
  aprice [hm, he]

section
attribute [local price_def] r0

lemma m_gap (n : ℕ) : m ≺[bh] r0 ^ n := sharp_poly hHuge (fun _ => by price [])

lemma r_gap : r0 ≺[bh] 1 := sharp_poly hHuge (fun _ => by price [])

end

/-- Pricing hint for macroscopic vs core time. -/
lemma scales : Ev (0 < m ∧ 0 < r0) ∧ r0 ≺[bh] 1 ∧ m ≺[bh] r0 ^ 10 :=
  ⟨.of_forall ⟨m_pos, r0_pos⟩, r_gap, m_gap 10⟩

variable {T R : Hy ℝ}

omit [Sparse] in
/-- Pricing hint involving the bottom scale. -/
lemma fresh_R (hr : GoodR R) : Ev (0 < R) ∧ 1 ≺[bh] R ∧ r0 * R ≺ 1 := by
  have hh := huge hr.positive (by aprice [hr.large])
  exact ⟨hr.positive, hr.large, by aprice [hr.small, hh.same_poly]⟩

/-- Range of intermediate times, sufficient for all the leg estimates.
An abbreviation to allow use as a pricing hint. -/
abbrev Medium (T : Hy ℝ) : Prop :=
  1 ≺[bh] T ∧ Ev (0 < T ∧ m * T ≤ 100 * r0)

lemma Medium.brief (hT : Medium T) : Ev (0 < T ∧ 0 < m) ∧ 1 ≺[bh] T ∧ m * T ≺[bh] 1 := by
  aprice [scales, hT]

omit [Sparse] in
lemma start_size (b : Band) (hr : GoodR R) :
    Ev (0 < R ∧ R ≤ start b R ∧ start b R ≤ 3 * R) := by
  unfold start
  aprice [hr.positive, hr.large]

lemma medium_start (b : Band) (hr : GoodR R) : Medium (start b R) := by
  aprice [scales, fresh_R hr, start_size b hr]

lemma Medium.log (hT : Medium T) : h * Real.log T ≺ 1 ∧ Real.log T ≲[bh] 1 := by
  have hi : Ev (1 ≤ T ∧ T ≤ m⁻¹) := by aprice [hT.brief]
  have e : Ev (0 ≤ Real.log T ∧ Real.log T ≤ -Real.log m) :=
    hi.mono fun h => ⟨Real.log_nonneg h.1, by
      rw [← Real.log_inv]; exact Real.log_le_log (zero_lt_one.trans_le h.1) h.2⟩
  aprice [e, log_gap, loss]

variable {b : Band} {p : Hy (V 4)}

omit [Sparse] in
lemma here_times (hp : Ev (Here b R p)) :
    Ev (start b R ≤ t p ∧ m * t p ≤ 5 * r0) :=
  hp.mono fun h => ⟨h.lo, (le_div_iff₀' m_pos).mp h.hi⟩

omit [Sparse] in
lemma medium_here (hr : GoodR R) (hp : Ev (Here b R p)) : Medium (t p) := by
  aprice [hr.large, start_size b hr, here_times hp, (show Ev (0 < r0) from .of_forall r0_pos)]

omit [Sparse] in
lemma rise_bounds (hp : Ev (Here b R p ∧ 1 ≤ ret p)) :
    Ev (r (rise b p) ≤ 5 * r0) := by
  filter_upwards [hp] with i hi
  rw [r_rise, ← le_div_iff₀' m_pos]
  exact (sub_pos.mp (zero_lt_one.trans_le hi.2)).le.trans hi.1.hi

lemma core_clear : Ev (100 * r0 < π / 2) := by aprice [r_gap, Real.pi_pos]

lemma m_start (b : Band) (hr : GoodR R) : m * start b R ≺ r0 := by
  aprice [scales, fresh_R hr, start_size b hr]

lemma shift_small (b : Band) : m * b.shift ≺ r0 := by aprice [scales]

lemma sink_here (b : Band) (hr : GoodR R) :
    Ev (∀ q, t q ∈ Icc (r0 / 2) (4 * r0) →
      (b.full = true ∨ Layer.ret q ≤ b.hi (ang q) + 2 * b.gap) →
      Here b R (sink b q)) := by
  have hs : Ev (|m * b.shift| ≤ r0 / 4 ∧ m * start b R ≤ r0 / 4) := by
    aprice [m_start b hr, shift_small b, scales.1]
  filter_upwards [hs] with i hi
  intro q hq hz
  have e : m * t (sink b q) = t q + m * b.shift := by
    rw [t_sink, mul_add, mul_inv_cancel_left₀ m_pos.ne']
  constructor
  · apply le_of_mul_le_mul_left _ m_pos
    rarith [(abs_le.mp hi.1).1, hq.1, hi.2, e]
  · rw [le_div_iff₀' m_pos]
    rarith [(abs_le.mp hi.1).2, hq.1, hq.2, e]
  · rw [ret_sink_layer, ang_sink, add_le_add_iff_right]
    exact hz

lemma spark_here (hf : b.full = true) (hr : GoodR R) :
    Ev (∀ q ∈ Launch.sparkSlab, Here b R (sink b q)) := by
  filter_upwards [sink_here b hr] with i hi
  intro q hq
  have h : |t q - r0| ≤ r0 / 10 := hq.1
  refine hi q ?_ (.inl hf)
  constructor <;> rarith [(abs_le.mp h).1, (abs_le.mp h).2]

lemma strip_here {w : Window} (hb : b.Ok) (hwin : w.hi = b.hi ∧ w.gap = b.gap)
    (hr : GoodR R) :
    Ev (∀ q ∈ w.strip, Here b R (sink b q)) := by
  filter_upwards [sink_here b hr] with i hi
  intro q hq
  have h : t q ∈ Icc (1.95 * r0) (3.4 * r0) := hq.1
  apply hi
  · constructor <;> aprice [h.1, h.2]
  · refine .inr (hq.2.2.trans ?_)
    rw [hwin.1, hwin.2]
    exact add_le_add le_rfl (by rarith [hb.pos])

end

/-! ### Outgoing chart -/

/-- Point at a given time, retarded time, angle. -/
def outPt (s u : ℝ) (θ : V 3) := tx s ((s - u) • θ)

/-- Logarithmic interpolation in time. -/
def spanTime (S T ξ : ℝ) := Real.exp (Real.log S + ξ * (Real.log T - Real.log S))

section
variable {s u : ℝ} {θ : V 3}

lemma t_outPt (s u : ℝ) (θ : V 3) : t (outPt s u θ) = s := LR.t_tx ..

lemma sp_outPt (s u : ℝ) (θ : V 3) : sp (outPt s u θ) = (s - u) • θ := sp_tx ..

lemma r_outPt (hs : u ≤ s) (hθ : rad θ = 1) : r (outPt s u θ) = s - u := by
  rw [outPt, r_tx, rad_smul, abs_of_nonneg (sub_nonneg.mpr hs), hθ, mul_one]

lemma ret_outPt (hs : u ≤ s) (hθ : rad θ = 1) : ret (outPt s u θ) = u := by
  rw [ret_eq, t_outPt, r_outPt hs hθ, sub_sub_cancel]

lemma ang_outPt (hs : u < s) (hθ : rad θ = 1) : ang (outPt s u θ) = θ := by
  rw [outPt, ang_tx, dir_smul (sub_pos.mpr hs), dir, hθ, inv_one, one_smul]

lemma outPt_self (p : V 4) : outPt (t p) (ret p) (ang p) = p := by
  rw [outPt, ret_eq, sub_sub_cancel, ang, r, rad_smul_dir, LR.t, tx_sp]

lemma rise_outPt [Request] [Design] [Moment] (b : Band) (s u : ℝ) (θ : V 3) :
    rise b (outPt s u θ) = outPt (m * (s - b.shift)) (m * (u - b.shift)) θ := by
  apply LR.t_sp_ext
  · rw [t_rise, t_outPt, t_outPt]
  · rw [sp_rise, sp_outPt, sp_outPt, ← mul_sub, sub_sub_sub_cancel_right, smul_smul]

lemma spanTime_zero {S : ℝ} (h : 0 < S) (T : ℝ) : spanTime S T 0 = S := by
  rw [spanTime, zero_mul, add_zero, Real.exp_log h]

lemma spanTime_one {T : ℝ} (h : 0 < T) (S : ℝ) : spanTime S T 1 = T := by
  rw [spanTime, one_mul, add_sub_cancel, Real.exp_log h]

lemma spanTime_mem {S T ξ : ℝ} (hs : 0 < S) (hst : S ≤ T) (hx : ξ ∈ Icc 0 1) :
    spanTime S T ξ ∈ Icc S T := by
  have h : Monotone (spanTime S T) := fun _ _ h => Real.exp_le_exp.mpr
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right h
      (sub_nonneg.mpr (Real.log_le_log hs hst))))
  exact ⟨(spanTime_zero hs T).ge.trans (h hx.1), (h hx.2).trans
    (spanTime_one (hs.trans_le hst) S).le⟩

lemma spanTime_deriv (S T ξ : ℝ) :
    HasDerivAt (spanTime S T) (spanTime S T ξ * (Real.log T - Real.log S)) ξ := by
  unfold spanTime
  simpa only [one_mul] using
    (((hasDerivAt_id' ξ).mul_const (Real.log T - Real.log S)).const_add (Real.log S)).exp

end

section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {p : Hy (V 4)} {B : Budget} {k : ℕ} {a : Hy ℝ} {f : Hy (V 4 → E)}
  {x : Hy F}

lemma CJ.outgoing {s u : Hy (F → ℝ)} {θ : Hy (F → V 3)} (hf : CJ B k a f p)
    (hp : LR.Good p) (hx : Ev (outPt (s x) (u x) (θ x) = p))
    (hs : JetAt B k (t p) s x) (hu : JetAt B k (ret p) u x)
    (hθ : JetAt B k 1 θ x)
    (hlt : Ev (u x < s x)) (hrad : Ev (∀ᶠ y in 𝓝 x, rad (θ y) = 1)) :
    JetAt B k a (fun y => f (outPt (s y) (u y) (θ y))) x := by
  apply hf.jet_ret hp (v := fun y => outPt (s y) (u y) (θ y)) hx
  · unfold outPt
    ajprice [hs, hu, hθ, costs hp]
  · apply hu.congr
    filter_upwards [hs.cd, hu.cd, hlt, hrad] with i h1 h2 h3 h4
    filter_upwards [h2.continuousAt.eventually_lt h1.continuousAt h3, h4] with y hy hr
    exact ret_outPt hy.le hr

variable [Request] [Design] [Scene] [Sparse]

lemma Medium.jet_log {T : Hy ℝ} (hT : Medium T) {s : Hy (F → ℝ)} (he : Ev (s x = T))
    (hs : JetAt bh k T s x) :
    JetAt bh k 1 (Real.log ∘ s) x := by
  have eq : Ev (Real.log (s x) = Real.log T) := he.mono fun h => congrArg _ h
  ajprice [he, hs, hT.log.2, eq, hT.2]

lemma spanTime_jet {S : Hy ℝ} (hs : Medium S) {s ξ : Hy (F → ℝ)} (ht : Medium (s x))
    (h : JetAt bh k (s x) s x) (hξ : JetAt bh k 1 ξ x) :
    JetAt bh k (spanTime S (s x) (ξ x)) (fun y => spanTime S (s y) (ξ y)) x := by
  unfold spanTime
  ajprice [hs.log.2, ht.jet_log (.of_forall rfl) h, hξ]

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Trek
