module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.NF.Projection
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.PathsJourneyAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CbJet
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.EngineRegular

/-!
# At a lens junction

Cn4–5, V route version. Through comparison given calibrated
kernels and accuracy of emission moments.

Read backward from `Session.transfer`. A Movie is model data,
with the **actual** kernel coefficients; it uses the **ideal**
adapted lens polynomial. A Session aligns it to the Journey,
including comparison of gate moments as a hypothesis (that task
involves the actual WKB expansion). At the lens, the Twin condition
of the Session is just high accuracy of mismatch values.

* `Live.step`: Step the model message itself, through the real
  lens. This gives the next model message through 10A (on a patch).
  Use lens moment expansion `Live.relaunch` and `project`.
* `Tube` propagates through Journey lens steps; this is an
  application of the physical-space lens bound (Ci5).
* `Session.through`: compare actual vs model by induction,
  using these two lemmas and interpolating transverse derivatives
  of errors.
* Clip the final run state and change calibration as in Test;
  `Session.transfer` gives the rendered output, before cutoffs.

Throughout, weights (`cape`) localize cumulative costs along the
train.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.NF

set_option autoImplicit false

@[expose] public section

noncomputable section

open SmoothBranching.Extensions
open scoped FilterAll Ultra.UPar

open Ultra Code Cal Param EAlg Split Paths Pass
open MeasureTheory _root_.Set
open scoped _root_.ContDiff Topology

section

variable [Scale] [Fact Scale.Ok] [Built] [Device]

omit [Scale] [Fact Scale.Ok] [Built] [Device] in
lemma ap_identity (a : Hy Aperture) : Ev (apσ a * ↑(2 * apM a : ℕ) = 1-2*ι) :=
  all_ap (P := fun b => apσ b * ↑(2 * apM b : ℕ) = 1-2*ι)
    (by intro b; cases b <;> dsimp only [apM, apσ] <;> upar) a

omit [Scale] [Fact Scale.Ok] [Built] [Device] in
lemma ap_price (a : Hy Aperture) : Ev (apσ a * ↑(2 * apM a : ℕ) ≤ 1) :=
  by upar [ap_identity a]

omit [Scale] [Fact Scale.Ok] [Device] in
lemma count_limit [BuiltOK] (t : Hy Terminal) : Ev (layout.count t ≤ giant 2080) := by
  have a : Ev (layout.nLogic ≤ giant 2080) := by upar [BuiltOK.nLogic]
  have b : Ev (layout.nF ≤ giant 2080) := by upar [BuiltOK.nF]
  have c : Ev (layout.nE ≤ giant 2080) := by upar [BuiltOK.nE]
  exact filter_all _ => by
    unfold Code.Layout.count
    split
    · exact ¡a
    split
    · exact ¡c
    exact ¡b

namespace Key

/-- Exterior weight at passage n. -/
def cape [UIdx] (k : Key) (n : ℕ) (v : ℝ) : ℝ :=
  veil k.frame.H (k.plan.load n) v

omit [Scale] [Fact Scale.Ok] in
lemma cape_ge [UIdx] (k : Key) (n : ℕ) (v : ℝ) : 1 ≤ k.cape n v := veil_ge ..

omit [Scale] [Fact Scale.Ok] [Device] in
lemma load_price [BuiltOK] (k : Hy Key) (n : Hy ℕ) :
    Ev (apσ k.ap * ↑(k.plan.load n) ≤ giant 2080) := by
  have c := count_limit k.w.dst
  have p := ap_price k.ap
  exact filter_all _ => by
    rw [k.load, Nat.cast_mul, ← mul_assoc]
    refine (mul_le_of_le_one_left (by positivity) ¡p).trans ?_
    have m := (Finset.card_le_card (Finset.inter_subset_right
      (s₁ := Finset.range n) (s₂ := k.train)))
    have t : k.train.card = layout.count k.w.dst := by simp [train, trainSlots]
    exact_mod_cast m.trans (t.le.trans ¡c)

end Key

@[upar_def] def shallow : Hy ℝ := -giant 2080

variable {k : Hy Key} {n : Hy ℕ} {v w : Hy ℝ}

namespace Gearing

variable (g : Gearing k)
include g

lemma weight_base {m : Hy ℕ} (hm : Std YY m) (hv : Cost 0 v) :
    Cost ((0-apσ k.ap)*m) (veil k.frame.H m v) := by
  refine Cost.pow ?_ hm
  by_cases h : Ev (1 ≤ |v/k.frame.H|)
  · exact (hv.div g.receiver).abs.of_eq (h.mono max_eq_right)
  · exact ((Cost.const (1:ℝ)).mono (by upar [ap_limits k.ap])).of_eq
      ((ev_not.mpr h).mono fun t => max_eq_left (lt_of_not_ge t).le)

lemma weight [BuiltOK] (hn : Std YY n) (hv : Cost 0 v) :
    Cost shallow (k.cape n v) :=
  (g.weight_base (g.plan.map₂ hn Pattern.load) hv).mono (by upar [Key.load_price k n])

lemma weight_gain (hn : Std YY n) (hv : Cost 0 v) :
    Cost (-1) (k.cape (n+1) v / k.cape n v) := by
  have sm : Ev (apσ k.ap * ↑(k.plan.skin n) ≤ 1) := filter_all _ => by
    rw [k.skin]; split
    · exact ¡(ap_price k.ap)
    · simp
  refine ((g.weight_base (g.plan.map₂ hn Pattern.skin) hv).mono (by upar [sm])).of_eq
    (.of_forall ?_)
  intro
  rw [Key.cape, Key.cape, Pattern.load_succ]
  unfold veil
  rw [pow_add, mul_div_cancel_right₀ _ (pow_ne_zero _
    (one_pos.trans_le (le_max_left ..)).ne')]

lemma ratio (hn : Std YY n) (h : Ev (|v| ≤ 2*|w| + k.frame.H)) :
    Cost 0 (k.cape n v / k.cape n w) := by
  refine (Cost.std ((g.plan.map₂ hn Pattern.load).map (fun j => (3:ℝ)^j))).of_le ?_
  exact filter_all _ => by
    rw [Real.norm_of_nonneg (div_nonneg (zero_le_one.trans (k.cape_ge ..))
      (zero_le_one.trans (k.cape_ge ..))), div_le_iff₀ (one_pos.trans_le (k.cape_ge ..))]
    unfold Key.cape veil
    rw [← mul_pow, abs_div, abs_div, abs_of_pos ¡g.receiver.pos]
    refine pow_le_pow_left₀ (zero_le_one.trans (le_max_left ..)) (max_le ?_ ?_) _
    · exact (one_le_mul_of_one_le_of_one_le (by norm_num) (le_max_left ..))
    apply (div_le_div_of_nonneg_right ¡h (¡g.receiver.pos).le).trans
    rw [add_div, mul_div_assoc, div_self (¡g.receiver.pos).ne']
    linarith only [le_max_left (1:ℝ) (|w|/k.frame.H), le_max_right (1:ℝ) (|w|/k.frame.H)]

lemma nearby (hn : Std YY n) (h : Cost 0.1 (v-w)) :
    Cost 0 (k.cape n v / k.cape n w) := by
  have b := h.norm_lt g.receiver (by upar [ap_limits k.ap])
    (.const _) (std_apσ _)
  refine g.ratio hn (b.mono ?_)
  intro _ t
  rw [Real.norm_eq_abs] at t
  linarith only [abs_sub_le v w 0, abs_nonneg w, t,
    show |v-0|=|v| by simp, show |w-0|=|w| by simp]

end Gearing

/-! ## Incident label -/

variable [Pulp] {r : Hy Reel}

omit [Fact Scale.Ok] [Built] [Device] [Pulp] in
lemma half_cost {a u : Hy ℝ} (h : Cost a u) : Cost a (u/2) := by
  simpa [div_eq_mul_inv] using h.mul_right (.const ((2:ℝ)⁻¹))

omit [Built] [Device] [Pulp] in
lemma base_cost {y : Hy (V 2)} (h : Cost apertureY y) : Cost 0.19 (focusBase D y) := by
  have s : Std YY D := by upar
  have a := coord h 0
  have b := coord h 1
  exact ((((a.pow s).add (b.pow s)).add ((half_cost (a.add b)).pow s)).add
    ((half_cost (a.sub b)).pow s)).mono (by upar)

namespace Loaded

variable (h : Loaded k r) (hn : Ev (n < k.last)) {u : Hy ℝ} {y : Hy (V 2)}
include h hn

lemma incident_split (hu : Cost apertureU u) (hy : Cost apertureY y) :
    ∃ s : Hy ℝ, Cost apertureY s ∧ Cost 0.19 (k.well r n u y - s*u) := by
  let j : Hy ℕ := 2 * apM (k.lens n)
  have t := (Cost.of_one ((h.tilt hn).mono level_le_sub)).norm
  have a : Cost 0 (r.tilt n).1 := t.of_le (.of_forall (le_max_left ..))
  have b : Cost 0 (r.tilt n).2 := t.of_le (.of_forall (le_max_right ..))
  have c := coord hy 0
  have d : Cost apertureY (rad2 y) :=
    ((c.pow (.const 2)).add ((coord hy 1).pow (.const _))).mono (by upar)
  have e := ((raised h.h (a := 1-2*ι) (by upar)).cost.mul_right b).mul d
  have l := ((raised h.h (a := 1-ι) (by upar)).cost.mul_right a).mul c
  refine ⟨u^(j-1) * rad2 y, Cost.mul_left ?_ d, ?_⟩
  · exact (hu.mono (by upar)).pow_zero_cost
      ((std_apM (k.lens n)).map (fun i => 2*i-1))
  refine ((base_cost hy).add ((e.mono (by upar)).add (l.mono (by upar)))).of_eq ?_
  have jp : Ev (1 ≤ j) := by unfold j; upar [ap_limits (k.lens n)]
  exact filter_all _ => by
    rw [Key.well, Pulp.well, mul_right_comm _ (rad2 y) u, ← pow_succ, Nat.sub_add_cancel ¡jp]
    unfold j
    ring

lemma incident_small (hu : Cost apertureU u) (hy : Cost apertureY y) :
    Cost apertureU (k.incident r n u y) := by
  obtain ⟨s, c, b⟩ := h.incident_split hn hu hy
  refine Cost.add ?_ (((c.mono (by upar)).mul_left hu).of_diff (b.mono (by upar)))
  by_cases p : Ev (n = 70)
  · exact (((unit_slope h.dil).cost.mul_left hu).add (h.shift.mono (by upar))).of_eq
      (p.mono fun t => ite_eq_left t)
  exact hu.of_eq ((ev_not.mpr p).mono fun t => ite_eq_right t)

/-- Exterior comparison with the lens input (even allowing a small
additional label error). -/
lemma tracks (hu : Cost apertureU u) (hy : Cost apertureY y)
    (hw : Cost 0.19 (w - k.incident r n u y)) :
    Cost 0 (k.cape n u / k.cape n w) := by
  by_cases p : Ev (n = 70)
  · exact (Cost.const (1:ℝ)).of_eq (filter_all _ => by
      simp [¡p, Key.cape, (¡h.valid).load_70, veil])
  obtain ⟨s, c, b⟩ := h.incident_split hn hu hy
  have e : Cost 0.19 (w - (1+s)*u) :=
    (hw.add b).congr (filter_all _ => by
      rw [Key.incident, Key.readLabel, ite_eq_right ¡(ev_not.mpr p)]; ring)
  have hs := c.norm_lt (.const (by norm_num : (0:ℝ)<1/2)) (by upar) (by upar) (.const _)
  have b := ((Cost.const 2).mul_left e).norm_lt h.toGearing.receiver
    (by upar [ap_limits k.ap]) (.const _) (std_apσ _)
  refine h.toGearing.ratio (h.length.of_le (hn.mono le_of_lt)) (filter_all _ => by
    have sl := ¡hs
    rw [Real.norm_eq_abs, abs_lt] at sl
    have m : (1/2:ℝ) ≤ |1+s| := (show 1/2 ≤ 1+s by linarith only [sl]).trans (le_abs_self _)
    have z := abs_sub_le ((1+s)*u) w 0
    rw [sub_zero, sub_zero, abs_mul, abs_sub_comm] at z
    have t := ¡b
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)] at t
    linarith only [mul_le_mul_of_nonneg_right m (abs_nonneg u), t, z])

end Loaded

/-! ## Temporal derivative of model message -/

namespace Live

variable {f : Hy (Fin 4 → Spec1)} (h : Live k r f)
include h

variable [SpecTheory] [Shapes] [PulpOK]

lemma state_pitch (hn : Ev (n ≤ k.last)) {x : Hy Mono} (hx : Ev (x ∈ k.plan.xs))
    (i : Hy SymIx) :
    Curtain k.h k.frame.H (k.plan.load n) 0 ((arg-1) * k.track r f n x i) := by
  have s := h.toReady.state hn hx i
  have sn := h.length.of_le hn
  have p := h.eval n (a := fun d =>
    pitch (d.pitch n) (k.plan.load n) (k.plan.state d n x i))
    ⟨h.toReady, by ustd [sn, h.plan, h.toReady.xs hx, std_fixed i], s.exponent,
      filter_all _ => (¡s.can).pitch (k.plan.can_pitch ¡hn) k.plan.known_arg⟩
  refine (p.smul ((h.toGearing.band.cost.mono (by upar)).ofReal)).congr
    (filter_all _ => by
      funext q
      rw [show (k.recipe r).pitch n = (k.stage f n).tuning k.W from rfl, Key.track]
      simp only [Pi.smul_apply, Pi.mul_apply, Pi.sub_apply, arg, Pi.one_apply, smul_eq_mul]
      rw [(¡(h.stage n)).eval_pitch k.W (k.plan.state_good _ n ¡hx i)]
      have hnz : (k.W : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (¡h.valid).W.ne'
      field_simp [hnz])

lemma temporal (hn : Ev (n ≤ k.last)) {x : Hy Mono} (hx : Ev (x ∈ k.plan.xs))
    (i : Hy SymIx) (v : Hy ℝ) :
    Cost (-1) (k.cape n v * deriv (syn k.h (k.track r f n x i)) v) := by
  have a := h.track hn hx i
  have b := h.state_pitch hn hx i
  have c : Cost (-1) (Complex.I / k.h) := ((Cost.const _).div_ofReal h.h).mono (by upar)
  refine (c.mul_right ((a.2 v).add (b.2 v))).congr (filter_all _ => by
    rw [deriv_syn ¡a.1.rapid]
    simp only [Key.cape, sub_mul, one_mul, map_sub, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring)

end Live

omit [Scale] [Fact Scale.Ok] [Built] [Device] [Pulp] in
lemma value_gap {g : Spec1} (hg : ContDiff ℝ ∞ g) (v w : ℝ) :
    ∃ z ∈ uIcc w v, ‖g v - g w‖ ≤ |v-w| * ‖deriv g z‖ := by
  simpa [patchSum] using patch_error hg v w 1

omit [Fact Scale.Ok] [Pulp] in
lemma shift_weight {a : Hy ℝ} {x : Hy ℂ}
    (c : Cost a (k.cape n v * x)) (r : Cost 0 (k.cape n w / k.cape n v)) :
    Cost a (k.cape n w * x) :=
  (r.ofReal.mul_left c).congr (.of_forall (by
    intro
    rw [←mul_assoc, Complex.ofReal_div,
      div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (one_pos.trans_le (k.cape_ge ..)).ne')]))

namespace Live

variable [SpecTheory] [Shapes] [PulpOK] {f : Hy (Fin 4 → Spec1)}
    (h : Live k r f) (hn : Ev (n ≤ k.last))
include h hn

lemma spectra_gap {x : Hy Mono} (hx : Ev (x ∈ k.plan.xs)) (i : Hy SymIx)
    {a : Hy ℝ} (d : Cost a (v-w)) (ha : Ev (0.1 ≤ a)) :
    Cost (a + -1) (k.cape n w *
      (syn k.h (k.track r f n x i) v - syn k.h (k.track r f n x i) w)) := by
  obtain ⟨z, b⟩ := ev_exists.mp ((h.track hn hx i).1.rapid.mono fun t =>
    value_gap (t.syn_smooth k.h) v w)
  have near : Cost 0.1 (w-z) := ((d.abs.mono ha).of_le (b.left.mono abs_sub_left_of_mem_uIcc)).symm
  have e := shift_weight (h.temporal hn hx i z)
    (h.toGearing.nearby (h.length.of_le hn) near)
  refine (d.abs.mul e.norm).of_le (b.right.mono ?_)
  intro _ t
  rw [norm_mul, norm_mul, mul_left_comm |v-w|]
  exact mul_le_mul_of_nonneg_left t (norm_nonneg _)

lemma point (v : Hy ℝ) {X : Hy Vec} (hx : Cost 0 X) (i : Hy SymIx) :
    Cost 0 (k.cape n v * k.msg r f n v X i) :=
  (Cost.sum (h.plan.map Pattern.xs) (f := fun x =>
    mon x X * (k.cape n v * syn k.h (k.track r f n x i) v)) fun x b =>
    (mon_cost (h.toReady.xs b) hx).mul_left ((h.track hn b i).2 v)).of_eq
      (filter_all _ => by
        rw [(¡h.valid).message r ¡h.rapid, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..)

lemma shape_gap {a : Hy ℝ} (d : Cost a (v-w)) (ha : Ev (0.1 ≤ a))
    {X : Hy Vec} (hx : Cost 0 X) (i : Hy SymIx) :
    Cost (a + -1) (k.cape n w * (k.msg r f n v X i - k.msg r f n w X i)) := by
  refine (Cost.sum (h.plan.map Pattern.xs) (f := fun x =>
    mon x X * (k.cape n w *
      (syn k.h (k.track r f n x i) v - syn k.h (k.track r f n x i) w))) fun x b =>
    (mon_cost (h.toReady.xs b) hx).mul_left (h.spectra_gap hn b i d ha)).of_eq ?_
  exact filter_all _ => by
    simp only [(¡h.valid).message r ¡h.rapid, ← Finset.sum_sub_distrib, Finset.mul_sum, ← mul_sub]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

end Live

end

/-! ## Projection of lens sources -/

def lbl (p : Vec) : ℝ := p 0

def sliceX (p : Vec) : Vec := tx 0 (sp p)

lemma continuous_sliceX : Continuous sliceX :=
  continuous_const.tx continuous_id.sp

open Micro (hintegral cis)

def collapse (g : Vec → ℂ) (x : Mono) (u : ℝ) : ℂ :=
  hintegral volume (fun y => mon x (tx 0 y) * g (tx u y))

private lemma fiber_integral {f : Vec → ℂ} (hf : Integrable f) :
    let P := fun u => hintegral volume (fun y => f (tx u y))
    Integrable P ∧ hintegral volume f = hintegral volume P := by
  intro P
  have c := Ch.integrable_tx hf
  have e : (fun u => ∫ y, f (tx u y)) =ᵐ[volume] P :=
    c.prod_right_ae.mono fun _ h => (Micro.hintegral_eq _ h).symm
  have d := c.integral_prod_left.congr e
  exact ⟨d, by rw [Micro.hintegral_eq _ hf, Micro.hintegral_eq _ d,
    Ch.integral_tx hf, integral_congr_ae e]⟩

lemma collapse_proj {g : Vec → ℂ} (c : Continuous g) (s : HasCompactSupport g)
    (x : Mono) (h : ℝ) :
    Integrable (collapse g x) ∧ moments h lbl sliceX g x = proj h (collapse g x) := by
  have d := ((continuous_mon x).comp continuous_sliceX).mul c
  constructor
  · unfold collapse
    simpa [ sliceX, Function.comp_def] using
      (fiber_integral (d.integrable_of_hasCompactSupport s.mul_left)).1
  rw [← observe_id, moments]
  funext q
  have a : Continuous (fun p => cis (-(q*lbl p/h))) := by unfold cis lbl; fun_prop
  have e := (fiber_integral ((a.mul d).integrable_of_hasCompactSupport
    s.mul_left.mul_left)).2
  simp only [observe]
  congr 1
  simpa [collapse, factor, sliceX, lbl, Function.comp_def] using! e

def spark [UIdx] (w : ℝ) (ζ : Vec → ℝ) (m : Msg) (p : Vec) : Ten ℂ :=
  ((w ^ (-2*ι):ℝ) : ℂ) • lensMask w p • m (ζ p) (sliceX p)

namespace Key

variable [Built] [Device] [Pulp] [UIdx] (k : Key) (r : Reel)

def ideal (n : ℕ) (p : Vec) : ℝ := k.incident r n (lbl p) (sp p)

omit [Pulp] in
lemma ideal_c (n : ℕ) : Continuous (k.ideal r n) :=
  (k.continuous_incident r n).comp ((continuous_apply 0).prodMk continuous_id.sp)

lemma spark_collapse (f : Fin 4 → Spec1) (n : ℕ) (i : SymIx) (x : Mono) (u : ℝ) :
    collapse (fun p => spark k.h (k.ideal r n) (k.msg r f n) p i) x u =
      window (u/k.h^apertureU) * k.relaunch r f windowY n x i u := by
  rw [collapse, relaunch, Split.factor]
  congr 1
  funext y
  simp only [spark, Pi.smul_apply, smul_eq_mul, Complex.real_smul,
    ideal, lensMask, aperture, lbl, sliceX, tx_zero, sp_tx, iris,
    apertureY, Complex.ofReal_mul]
  ring

end Key

lemma irisY : Iris windowY where
  smooth := windowY_smooth
  compact := HasCompactSupport.intro (isCompact_closedBall 0 2) fun _ o =>
    by_contra fun n => o (mem_closedBall_zero_iff.mpr (windowY_lt n).le)
  near := Filter.eventually_of_mem (Metric.closedBall_mem_nhds 0 one_pos) fun _ h =>
    windowY_one (mem_closedBall_zero_iff.mp h)

lemma edge_ap [UIdx] {w : ℝ} (hw : 0 < w) {p : Vec} (ne : lensMask w p ≠ 0) : InAperture w p :=
  let b := aperture_lt (by positivity) (by positivity) ne
  ⟨b.1.le, b.2.le⟩

lemma spark_cont [UIdx] {w : ℝ} (hw : 0 < w) {ζ : Vec → ℝ}
    (hc : ∀ p, InAperture w p → ContinuousAt ζ p) {m : Msg}
    (hm : Continuous (Function.uncurry m)) (i : SymIx) :
    Continuous (fun p => spark w ζ m p i) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases t : InAperture w p
  · exact (continuous_apply i).continuousAt.comp
      ((continuous_const (y := ((w ^ (-2*ι):ℝ):ℂ))).continuousAt.smul
        ((aperture_smooth (w^apertureU) (w^apertureY)).continuous.continuousAt.smul
          (hm.continuousAt.comp ((hc p t).prodMk continuous_sliceX.continuousAt))))
  have c : IsClosed {p | InAperture w p} :=
    (isClosed_le (continuous_apply _).abs continuous_const).inter
      (isClosed_le continuous_id.sp.norm continuous_const)
  refine (continuousAt_const (y := 0)).congr ?_
  filter_upwards [c.isOpen_compl.eventually_mem t] with z b
  have m : lensMask w z = 0 := by_contra fun e => b (edge_ap hw e)
  simp [spark, m]

open scoped Matrix

def arrival (J : Journey) (n : ℕ) (p : Vec) := lbl p + J.phase n p

lemma spark_step [UIdx] (J : Journey) (n : ℕ) (m : Msg) (v : ℝ) (Y : Vec) :
    J.step n m v Y =
      intV (fun p => beam J.h⁻¹ 0 (J.spool (n+1)) v Y (lbl p) (sliceX p) *ᵥ
        spark J.h (arrival J n) m p) := by
  rw [Journey.step_apply, Pi.smul_apply, Pi.smul_apply, refract_apply]
  unfold spark
  simp only [Matrix.mulVec_smul, intV_smul_real, Complex.coe_smul]
  rfl

/-! ## Spark estimates -/

section

variable [Scale] [Fact Scale.Ok] {p : Hy Vec}

lemma aperture_full {w : Hy ℝ} (hw : ExactCost 1 w) (ne : Ev (InAperture w p)) :
    Cost apertureU (lbl p) ∧ Cost apertureY (sp p) := by
  have u := raised (a := apertureU) hw (by upar)
  have y := raised (a := apertureY) hw (by upar)
  exact ⟨((Cost.const 2).mul_left u.cost).of_le
      ne.left,
    ((Cost.const 2).mul_left y.cost).of_le
      ne.right⟩

lemma aperture_sizes {w : Hy ℝ} (hw : ExactCost 1 w) (ne : Ev (lensMask w p ≠ 0)) :
    Cost apertureU (lbl p) ∧ Cost apertureY (sp p) :=
  aperture_full hw (filter_all _ => edge_ap ¡hw.pos ¡ne)

omit [Fact Scale.Ok] in
lemma slice_cost {a : Hy ℝ} (h : Cost a (sp p)) : Cost a (sliceX p) :=
  h.norm.of_le (.of_forall (by intro; simp [sliceX, norm_tx]))

omit [Fact Scale.Ok] in
lemma edge_cost (w : Hy ℝ) (p : Hy Vec) : Cost 0 (lensMask w p) :=
  (Cost.const (1:ℝ)).of_le (.of_forall (by
    intro; rw [lensMask, Real.norm_of_nonneg (aperture_nonneg ..)]
    exact aperture_le ..))

variable [Built] [Device] [Pulp] {k : Hy Key} {r : Hy Reel} {f : Hy (Fin 4 → Spec1)}
    {n : Hy ℕ}

namespace Live
variable (h : Live k r f)
include h

lemma spark_box {ζ : Hy (Vec → ℝ)} (c : Ev (∀ p, InAperture k.h p → ContinuousAt ζ p))
    (n : Hy ℕ) (i : Hy SymIx) :
    Enclosed (fun p => spark k.h ζ (k.msg r f n) p i) where
  cont := filter_all _ => spark_cont ¡h.h.pos ¡c ((¡h.valid).smooth_msg r ¡h.rapid n).continuous _
  support := by
    refine ⟨1, .const _, ev_forall.mpr fun p => ev_imp.mpr fun b => ?_⟩
    have e : Ev (lensMask k.h p = 0) := by
      by_contra ne
      obtain ⟨u, y⟩ := aperture_sizes h.h (ev_not.mpr ne)
      have a := u.norm_lt (.const one_pos) (by upar) (by upar) (.const _)
      have d := y.norm_lt (.const one_pos) (by upar) (by upar) (.const _)
      exact ev_not.mp (b.mono fun t => not_lt.mpr t.le)
        (filter_all _ => by rw [← tx_sp p, norm_tx]; exact max_lt ¡a ¡d)
    exact e.mono fun t => by simp [spark, t]

variable [SpecTheory] [Shapes] [PulpOK]
variable (hn : Ev (n < k.last))
include hn

lemma collapse (i : Hy SymIx) {x : Hy Mono} (hx : Ev (x ∈ rows order))
    (u : Hy ℝ) :
    Cost height (NF.collapse (fun p => spark k.h (k.ideal r n) (k.msg r f n) p i) x u -
      k.feed r f (n+1) i x u) := by
  simp only [Key.spark_collapse]
  have a : Cost 0 (window (u / k.h ^ apertureU)) :=
    (Cost.const (1:ℝ)).of_le (.of_forall (by
      intro; rw [Real.norm_of_nonneg (window_nonneg _)]
      exact window_le _))
  refine (a.ofReal.mul_left (h.relaunch irisY hn hx i u)).congr ?_
  by_cases z : Ev (k.feed r f (n+1) i x u = 0)
  · exact z.mono fun t => by rw [t, sub_zero, sub_zero]
  have v := h.feed_small _ _ _ _ (ev_not.mpr z)
  have b := (v.div (raised (a := apertureU) h.h (by upar))).norm_lt
    (.const one_pos) (by upar) (by upar) (.const _)
  exact b.mono fun t => by rw [window_one t.le, Complex.ofReal_one, one_mul, one_mul]

lemma mass (i : Hy SymIx) {x : Hy Mono} (hx : Ev (x ∈ rows order)) (q : Hy ℝ) :
    Cost (-1 + height)
      (moments k.h lbl sliceX (fun p => spark k.h (k.ideal r n) (k.msg r f n) p i) x q -
        k.source r f (n+1) i x q) := by
  let g : Hy (Vec → ℂ) := fun p => spark k.h (k.ideal r n) (k.msg r f n) p i
  have eg : Enclosed g := h.spark_box (.of_forall (fun _ _ => (k.ideal_c r n).continuousAt)) _ _
  have ef := h.enclosed (n+1) hx i
  obtain ⟨R, s, m⟩ := ef.support
  let d : Hy Spec1 := NF.collapse g x - k.feed r f (n+1) i x
  have b : Ev (∀ u, max R 1 < |u| → d u = 0) := by
    have p := raised (a := apertureU) h.h (by upar)
    have t := ((Cost.const 2).mul_left p.cost).lt (.const one_pos) (by upar) (by upar) (.const _)
    exact filter_all _ => fun u e => by
      obtain ⟨l, r⟩ := max_lt_iff.mp e
      have z : window (u / k.h ^ apertureU) = 0 := by
        by_contra v
        have a := window_lt v
        rw [abs_div, abs_of_pos ¡p.pos, div_lt_iff₀ ¡p.pos] at a
        exact r.asymm (a.trans ¡t)
      rw [show d _ = _ from Pi.sub_apply .., (¡m) u l]
      simp [g, k.spark_collapse, z]
  refine ((norming_cost h.h).mul (bounded_integral
    (f := fun u => cis (-(q*u/k.h)) * d u) (s.map (max · 1))
    (b.mono fun z u l => by rw [z u l, mul_zero])
    (fun u => (cis_cost _).mul_left (h.collapse hn i hx u)))).of_eq
      (filter_all _ => by
        obtain ⟨ig, e⟩ := collapse_proj ¡eg.cont ¡eg.compact x k.h
        change moments k.h lbl sliceX g _ _ - _ = _
        rw [e, k.source_proj, ← Pi.sub_apply, ← map_sub,
          proj_apply _ (ig.sub ((¡ef.cont).integrable_of_hasCompactSupport ¡ef.compact))]
        rfl)

lemma far (ζ : Hy (Vec → ℝ)) (p : Hy Vec) (i : Hy SymIx) :
    Cost (-2*ι) (spark k.h ζ (k.msg r f n) p i) := by
  simp only [spark, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
  refine (raised h.h (by upar)).cost.ofReal.mul_right ?_
  by_cases e : Ev (lensMask k.h p = 0)
  · exact Cost.of_zero (e.mono fun t => by simp [t])
  have y := slice_cost (aperture_sizes h.h (ev_not.mpr e)).2
  refine (edge_cost k.h p).ofReal.mul_left ?_
  refine (h.point (hn.mono le_of_lt) (ζ p) (y.mono (by upar)) i).of_norm_le ?_
  exact .of_forall (by
    intro
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans (k.cape_ge ..))]
    exact le_mul_of_one_le_left (norm_nonneg _) (k.cape_ge ..))

end Live

/-- At a junction, the data needed to compare one lens step. -/
structure Twin (k : Hy Key) (r : Hy Reel) (n : Hy ℕ) (ζ : Hy (Vec → ℝ)) : Prop where
  cont : Ev (∀ p, InAperture k.h p → ContinuousAt ζ p)
  close (p : Hy Vec) : Ev (InAperture k.h p) →
    Cost (30*A) (ζ p - k.ideal r n p)

variable [SpecTheory] [Shapes] [PulpOK] {ζ : Hy (Vec → ℝ)}

namespace Live

variable (h : Live k r f) (hn : Ev (n < k.last)) (t : Twin k r n ζ)
variable {v : Hy ℝ} (hv : Cost 0 v)
include h hn t hv

lemma localize (d : Cost 0.6 (v-lbl p)) (i : Hy SymIx) :
    Cost (-10*A) (k.cape (n+1) v * spark k.h (k.ideal r n) (k.msg r f n) p i) ∧
    Cost (20*A) (k.cape (n+1) v * (spark k.h ζ (k.msg r f n) p i -
      spark k.h (k.ideal r n) (k.msg r f n) p i)) := by
  simp only [spark, Pi.smul_apply, smul_eq_mul, Complex.real_smul, ←mul_sub, ←mul_assoc]
  by_cases e : Ev (lensMask k.h p = 0)
  · constructor <;> exact Cost.of_zero (e.mono fun z => by simp [z])
  obtain ⟨u, y⟩ := aperture_sizes h.h (ev_not.mpr e)
  have l := hn.mono le_of_lt
  have s := h.length.of_le l
  let D : Hy ℝ := k.cape n (k.ideal r n p)
  have b : Cost (-1) (k.cape (n+1) v / D) :=
    (((h.toGearing.weight_gain s hv).mul_right
      (h.toGearing.nearby s (d.mono (by upar)))).mul_right
        (h.toLoaded.tracks hn u y (Cost.diff_of_eq (.of_forall rfl)))).congr
      (.of_forall (by
        intro
        rw [div_mul_div_cancel₀ (one_pos.trans_le (k.cape_ge ..)).ne',
          div_mul_div_cancel₀ (one_pos.trans_le (k.cape_ge ..)).ne']
        rfl))
  have a := (b.mul (raised h.h (a := -2*ι) (by upar)).cost).mul_right (edge_cost k.h p)
  have aa {b : Hy ℝ} {z : Hy ℂ} (c : Cost b (D * z)) :
      Cost (-1+-2*ι+b) ((k.cape (n+1) v:ℂ) * ↑(k.h^(-2*ι)) * lensMask k.h p * z) := by
    refine (a.ofReal.mul c).congr (.of_forall ?_)
    intro
    have e : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (one_pos.trans_le (k.cape_ge ..)).ne'
    push_cast
    field_simp
  have Y : Cost 0 (sliceX p) := (slice_cost y).mono (by upar)
  exact ⟨(aa (h.point l _ Y i)).mono (by upar),
    (aa (h.shape_gap l (t.close _ (filter_all _ => edge_ap ¡h.h.pos ¡(ev_not.mpr e))) (by upar) Y i)).mono (by upar)⟩

variable [BuiltOK]

lemma shoot (R : Hy ℝ) (i : Hy SymIx) :
    Pierce k.h v (10*A) R (k.cape (n+1) v) lbl sliceX
      (fun p => spark k.h ζ (k.msg r f n) p i)
      (fun p => spark k.h (k.ideal r n) (k.msg r f n) p i)
      (k.source r f (n+1) i) := by
  have sn := h.length.of_le (hn.mono Nat.succ_le_of_lt)
  have a := (h.toGearing.weight sn hv).ofReal
  exact {
    actual := h.spark_box t.cont _ _
    proxy := h.spark_box (.of_forall (fun _ _ => (k.ideal_c r n).continuousAt)) _ _
    patch := fun p ne => by
      have b : Ev (lensMask k.h p ≠ 0) :=
        ne.mono fun t e => t (by simp [spark, e])
      exact (slice_cost (aperture_sizes h.h b).2).mono (by upar)
    far := fun p => ⟨(a.mul (h.far hn _ p i)).mono (by upar),
      (a.mul (h.far hn _ p i)).mono (by upar)⟩
    near := fun _ d => h.localize hn t hv d i
    mass := fun _ hx q _ => (a.mul (h.mass hn i hx q)).mono (by upar)
  }

omit t hv in
lemma step {J : Hy Journey} (wave : Ev (J.h = k.h)) (t : Twin k r n (arrival J n))
    (s : SpoolOK (J.spool (n+1))) (row : Ev (r.row (n+1) = Spool.coeff (J.spool (n+1))))
    {Y : Hy Vec} (hv : Cost pin v) (hy : Cost pin Y) :
    Cost (10*A) (k.cape (n+1) v • (J.step n (k.msg r f n) v Y -
      k.msg r f (n+1) v Y)) := by
  obtain ⟨R, p⟩ := symbolize s
  have b : Cost 0 v := hv.mono (by upar)
  have l := hn.mono Nat.succ_le_of_lt
  have sn := h.length.of_le l
  have c := h.passage l p (.of_forall rfl) row b (hy.mono (by upar))
    ((h.toGearing.weight sn b).mono (by upar)).ofReal fun u g => by
      simpa only [Complex.ofReal_div] using!
        (h.toGearing.nearby sn (g.mono (by upar))).ofReal
  obtain ⟨e, d⟩ := project (.of_forall le_rfl) h.h hv hy
    (.of_forall (continuous_apply 0)) (.of_forall continuous_sliceX)
    (f := spark k.h (arrival J n) (k.msg r f n)) p c (fun i => ⟨_, h.shoot hn t b R i⟩)
  exact d.of_eq (filter_all _ => by
    rw [spark_step, ¡wave, intV_eq ¡e, Complex.coe_smul])

end Live

end

/-! ## Through propagation -/

@[upar_def] def throughCost : Hy ℝ := 1.98*A

variable [Scale] [Built] [Device]

/-- Weighted transverse jet bound. We propagate only on the small
sampling patch. -/
def Tube (k : Hy Key) (n q : Hy ℕ) (a : Hy ℝ) (m : Hy Msg) : Prop :=
  Ev (ContDiff ℝ ∞ (Function.uncurry m)) ∧
  ∀ v : Hy ℝ, Cost pin v → ∀ X : Hy Vec, Cost pin X →
    Jet q 0 a (k.cape n v • m v) X

variable {k : Hy Key} {n q : Hy ℕ} {a : Hy ℝ} {m r : Hy Msg}

namespace Tube

variable (h : Tube k n q a m)
include h

lemma congr (e : Ev (m = r)) : Tube k n q a r := by
  refine ⟨filter_all _ => by simp only [← ¡e]; exact ¡h.1, fun v b X c =>
    (h.2 v b X c).congr ?_⟩
  exact e.mono fun t => by simp [t]

lemma one (e : Ev (1 ≤ q)) : Tube k n 1 a m :=
  ⟨h.1, fun v b X c => (h.2 v b X c).of_le e⟩

variable [Fact Scale.Ok]

lemma mono {b : Hy ℝ} (e : Ev (b ≤ a)) : Tube k n q b m :=
  ⟨h.1, fun v b X c => (h.2 v b X c).mono_cost e⟩

lemma add (g : Tube k n q a r) : Tube k n q a (m+r) := by
  refine ⟨filter_all _ => (¡h.1).add ¡g.1, fun v b X c => ?_⟩
  simp only [Pi.add_apply, smul_add]
  exact (h.2 v b X c).add (g.2 v b X c)

lemma sub (g : Tube k n q a r) : Tube k n q a (m-r) := by
  refine ⟨filter_all _ => (¡h.1).sub ¡g.1, fun v b X c => ?_⟩
  simp only [Pi.sub_apply, smul_sub]
  exact (h.2 v b X c).sub (g.2 v b X c)

omit h in
lemma fine (h : Tube k n pathDepth (-3*A) m)
    (p : ∀ v : Hy ℝ, Cost pin v → ∀ Y : Hy Vec, Cost pin Y →
      Cost (1.981*A) (k.cape n v • m v Y)) :
    Tube k n 1 throughCost m := by
  refine ⟨h.1, fun v b X c => ?_⟩
  have s (Y : Hy Vec) (e : Mic pin X Y) : Cost pin Y := c.of_diff (.of_bound e.2)
  have j := (jet_interp (by upar) (by upar)
    (fun Y e => h.2 v b Y (s Y e))
    (fun Y e => (p v b Y (s Y e)).bound) (by upar)).of_le
      (show Ev (1 ≤ pathDepth) by upar)
  exact j.mono_each (ev_forall.mpr fun _ => ev_imp.mpr fun b => by upar [b])

end Tube

variable [Fact Scale.Ok]

lemma Gearing.train_gain (g : Gearing k) (hn : Ev (n < k.last))
    {v : Hy ℝ} (hv : Cost 0 v) :
    ∃ b : Hy ℝ, TrainBonus (apM (layout.lens (layout.link k.path n))) v b ∧
      Cost (-b) (k.cape (n+1) v / k.cape n v) := by
  have e : Ev (k.cape (n+1) v / k.cape n v = veil k.frame.H (k.plan.skin n) v) :=
    .of_forall (by
      intro
      rw [div_eq_iff (one_pos.trans_le (k.cape_ge ..)).ne', Key.cape, Key.cape,
        Pattern.load_succ]
      unfold veil
      rw [pow_add])
  have small (b : Ev (veil k.frame.H (k.plan.skin n) v = 1)) :
      Cost (-0) (k.cape (n+1) v / k.cape n v) := by
    simpa only [neg_zero] using (Cost.const 1).of_eq
      (filter_all _ => (¡e).trans ¡b)
  by_cases t : Ev (n ∈ k.train)
  swap
  · exact ⟨0, .inl (.of_forall rfl), small ((ev_not.mpr t).mono fun z => by
      rw [k.skin, ite_eq_right z, veil, pow_zero])⟩
  by_cases p : Ev (|v / k.frame.H| ≤ 1)
  · exact ⟨0, .inl (.of_forall rfl), small (p.mono fun z => by
      rw [veil, max_eq_left z, one_pow])⟩
  have l := (ev_not.mpr p).mono lt_of_not_ge
  have low : k.frame.H ≲[sub] |v| := .of_abs_le (filter_all _ => by
    have b := ¡l
    rw [abs_div, abs_of_pos ¡g.receiver.pos, one_lt_div ¡g.receiver.pos] at b
    simpa [abs_of_pos ¡g.receiver.pos] using b.le)
  have m : |v| ≐[powb] 1 :=
    ⟨hv.abs.real_one.mono sub_le_powb, (scaleOk.powb_rpow (std_apσ k.ap)).2.trans
      ((g.receiver.lower.trans low).mono sub_le_powb)⟩
  obtain ⟨c, s, d⟩ := scaleOk.exists_exponent m
  have nneg := (scaleOk.rpow_le_rpow s (.const 0)).mp (d.2.trans hv.abs.real)
  refine ⟨1-2*ι-2*↑(apM k.ap)*c, .inr ⟨c, s, nneg, d.2, filter_all _ => by
    simp only [(¡g.valid).lens ¡hn, Key.lens, ite_eq_left ¡t]⟩, ?_⟩
  have vc := Cost.of_bound d.1 (x := v)
  refine ((((vc.div g.receiver).abs.pow ((std_apM k.ap).map (2*·)))).mono
    (by upar [ap_identity k.ap])).of_eq (filter_all _ => by
      rw [¡e, veil, k.skin, ite_eq_left ¡t, max_eq_right (¡l).le]
      rfl)

section
open scoped Ultra.ShowStd

variable [BuiltOK] [Pulp] {r₀ : Hy Reel} {J : Hy Journey}

lemma Tube.test (h : Tube k n 1 a m) (p : Loaded k r₀) (hn : Ev (n < k.last))
    (wave : Ev (J.h = k.h)) (t : Twin k r₀ n (arrival J n)) (ha : Std YY a)
    {v : Hy ℝ} (hv : Cost 0 v) :
    LensTest J.h (J.phase n) (k.cape n v • m) v a := by
  refine ⟨shallow+a, by show_std [ha], fun z ez => ?_⟩
  have sn := p.length.of_le (hn.mono le_of_lt)
  have ap : Ev (InAperture k.h z) := filter_all _ => by rw [← ¡wave]; exact ¡ez
  obtain ⟨u, y⟩ := aperture_full p.h ap
  let w : Hy ℝ := arrival J n z
  have e := t.close z ap
  have l : Cost pin w := ((p.incident_small hn u y).mono (by upar)).of_diff (e.mono (by upar))
  have b := h.2 w l _ ((slice_cost y).mono (by upar))
  have eq : Ev (∀ X, (k.cape n v • m) w X =
      (k.cape n v / k.cape n w) • (k.cape n w • m w) X) := .of_forall (by
    intro _ X
    simp only [Pi.smul_apply, smul_smul, div_mul_cancel₀ _
      (one_pos.trans_le (k.cape_ge ..)).ne'])
  constructor
  · have c : Cost shallow (k.cape n v / k.cape n w) :=
      (p.toGearing.weight sn hv).of_norm_le (.of_forall (by
        intro
        rw [norm_div, Real.norm_of_nonneg (zero_le_one.trans (k.cape_ge n w))]
        exact div_le_self (norm_nonneg _) (k.cape_ge ..)))
    exact (b.const_smul_cost c.real).congr (eq.mono fun e => by
      exact Filter.Eventually.of_forall e)
  · intro near
    have a := p.toGearing.nearby sn ((Cost.of_bound near.2).symm.mono (by upar))
    have d := p.tracks hn u y (e.mono (by upar))
    have c : Cost 0 (k.cape n v / k.cape n w) :=
      (a.mul_left d).congr (.of_forall (div_mul_div_cancel₀ (one_pos.trans_le (k.cape_ge ..)).ne'))
    exact (b.const_smul c.real_one).congr (eq.mono fun e => Filter.Eventually.of_forall e)

omit [Scale] [Fact Scale.Ok] [BuiltOK] [Device] [Pulp] in
lemma index_ok (hn : Ev (n ≤ k.last)) : Ev (n < layout.len k.w) :=
  hn.mono fun l => by
    unfold Key.last at l
    have := layout.len_pos k.w
    omega

lemma Tube.step [Annual] [Ink] [Ribbons] {ν : Hy Fld}
    (h : Tube k n 1 a m) (p : Loaded k r₀) (hn : Ev (n < k.last))
    (j : JourneyOK ν k.i k.y k.path J) (t : Twin k r₀ n (arrival J n))
    (ha : Std YY a) :
    Tube k (n+1) pathDepth a (J.step n m) := by
  have c := h.1.mono fun e => e.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)
  have e := index_ok (hn.mono Nat.succ_le_of_lt)
  refine ⟨j.step_smooth e c, fun v hv Y _ => ?_⟩
  have u : Cost 0 v := hv.mono (by upar)
  obtain ⟨b, g, w⟩ := p.toGearing.train_gain hn u
  have test := h.test p hn j.wave t ha u
  have out := j.step_cost e (g := k.cape n v • m) (c.mono fun c => c.const_smul (k.cape n v)) ha test g Y
  refine ((out.const_smul_cost w.real).mono_cost (by upar)).congr (.of_forall ?_)
  intro
  exact Filter.Eventually.of_forall fun X => by
    simp only [LinearMap.map_smul_of_tower, Pi.smul_apply, smul_smul,
      div_mul_cancel₀ _ (one_pos.trans_le (k.cape_ge ..)).ne']

end

section

variable [Pulp] {r₀ : Hy Reel} {f : Hy (Fin 4 → Spec1)}

omit [Fact Scale.Ok] in
lemma Live.polynomial (h : Live k r₀ f) (n : Hy ℕ) (v : Hy ℝ) :
    Ev (Taylor.IsPoly order (k.cape n v • k.msg r₀ f n v)) :=
  filter_all _ => by
    apply Taylor.IsPoly.pi
    intro i
    simp only [Pi.smul_apply, (¡h.valid).message r₀ ¡h.rapid]
    exact (Taylor.IsPoly.sum fun x hx => by
      simp only [mon, ← Complex.real_smul]
      exact ((Taylor.IsPoly.powMon x).mono (k.mem_xs.mp hx)).smul_const _).const_smul _

lemma Live.tube [SpecTheory] [Shapes] [PulpOK]
    (h : Live k r₀ f) (hn : Ev (n ≤ k.last)) :
    Tube k n pathDepth 0 (k.msg r₀ f n) := by
  refine ⟨filter_all _ => (¡h.valid).smooth_msg r₀ ¡h.rapid n, fun v hv X hx => ?_⟩
  have p := h.polynomial n v
  refine jet_of_top (by upar) (by upar) (fun Y _ => ?_) (fun Y d => ?_) (fun Y _ => ?_)
  · exact p.mono fun z => z.contDiffAt
  · apply Cost.bound
    refine vec fun i => ?_
    have y := (hx.mono (by upar)).of_diff (Cost.of_bound d.2)
    simpa only [Pi.smul_apply, Complex.real_smul] using h.point hn v y i
  · have b : Ev (order < pathDepth) := by upar
    apply Cost.real
    exact Cost.of_zero (filter_all _ => by simp [(¡p).iterated_zero ¡b])

end

/-! ## Through agreement -/

lemma Tube.sum {m : Hy (Input → Msg)}
    (h : ∀ i : Hy Input, Ev (i ∈ inputs) → Tube k n q a (m i)) :
    Tube k n q a (∑ i ∈ inputs, m i) := by
  have c : Ev (∀ i ∈ inputs, ContDiff ℝ ∞ (Function.uncurry (m i))) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun t => (h _ t).1
  refine ⟨c.mono fun e => ?_, fun v hv X hx => ?_⟩
  · unfold Function.uncurry
    simp only [Finset.sum_apply]
    exact ContDiff.sum e
  have t := Jet.sum (f := fun i => k.cape n v • m i v)
    (fun i e => (h i e).2 v hv X hx)
    (Cost.std (std_inputs.map (fun s => (s.card : ℝ)))).real
  exact (t.mono_cost (by upar)).congr (.of_forall (by
    intro; exact Filter.Eventually.of_forall fun y => by
      simp only [Pi.smul_apply, Finset.sum_apply, Finset.smul_sum]))

/-- One run-data bundle at a key, summed over the four input channels. -/
structure Movie where
  reels : Input → Reel
  signal : Fin 4 → Signal

def Movie.f (M : Movie) (i : Input) (j : Fin 4) := M.signal j (i j)

variable [Pulp]

def Movie.scene [UIdx] (M : Movie) (k : Key) (n : ℕ) : Msg :=
  ∑ i ∈ inputs, k.msg (M.reels i) (M.f i) n

def Movie.patch [UIdx] (M : Movie) (k : Key) : Stack :=
  ∑ i ∈ inputs, k.source (M.reels i) (M.f i) 0

/-- Contribution to the table, before addition over alternative paths. -/
def Key.sheet [UIdx] (k : Key) (r : Input → Reel) : Table :=
  fun c i => k.issue (k.recipe (r i)) c

def stageOut [UIdx] (w : ℝ) : Signal →ₗ[ℂ] Msg where
  toFun g v Y i := ∑ x ∈ rows order,
    mon x ((w^σ0)⁻¹ • Y) * syn w (g (i, x)) v
  map_add' := by intros; ext; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro z g
    funext v Y i
    simp [Finset.mul_sum, mul_left_comm z]

omit [Scale] [Device] [Built] [Pulp] in
lemma stageOut_eq [UIdx] (w g v Y i) :
    stageOut w g v Y i = ∑ x ∈ rows order,
      mon x ((w^σ0)⁻¹ • Y) * syn w (g (i, x)) v := rfl

attribute [irreducible] stageOut

omit [Scale] in
lemma Movie.play_sheet [UIdx] (M : Movie) (k : Key) (r : Input → Reel) :
    play k.frame (k.sheet r) M.signal = ∑ i ∈ inputs, k.caption (r i) (M.f i) := by
  ext1 c
  rw [Finset.sum_apply]; rfl

def trigger [UIdx] (J : Journey) (F : CFld) (z : V 4) : Ten ℂ :=
  (J.h^(-4*Param.a-1)) • J.cut z • F (J.src.loc z)

omit [Scale] [Built] [Device] [Pulp] in
lemma trigger_first [UIdx] (J : Journey) (F : CFld) (v : ℝ) (Y : Vec) :
    J.first F v Y =
      intV (fun z => beam J.h⁻¹ 0 (J.spool 0) v Y (label z) (transverse z) *ᵥ trigger J F z) := by
  rw [Journey.first_apply, Pi.smul_apply, Pi.smul_apply, send_apply]
  unfold trigger
  simp only [load_apply, join_label_transverse, Matrix.mulVec_smul, intV_smul_real]

variable [Annual] [Ink] [Ribbons]

/-- Projection data on the initial gate, and model lens steps, for an
entire journey. The hypothesis at entry concerns spectral moments of
`trigger`, in the gate aperture. -/
structure Session (ν : Hy Fld) (k : Hy Key) (J : Hy Journey)
    (F : Hy CFld) (M : Hy Movie) : Prop where
  rc : JourneyOK ν k.i k.y k.path J
  live {i : Hy Input} : Ev (i ∈ inputs) → Live k (M.reels i) (M.f i)
  row {i : Hy Input} : Ev (i ∈ inputs) → ∀ {n : Hy ℕ}, Ev (n ≤ k.last) →
    Ev ((M.reels i).row n = Spool.coeff (J.spool n))
  phase {i : Hy Input} : Ev (i ∈ inputs) → ∀ {n : Hy ℕ}, Ev (n < k.last) →
    Twin k (M.reels i) n (arrival J n)
  cont : Ev (Continuous F)
  size (z : Hy (V 4)) : Cost (4*Param.a+-A) (F z)
  entry {x : Hy Mono} : Ev (x ∈ rows order) → ∀ (q : Hy ℝ), Cost 0 q → ∀ i : Hy SymIx,
    Cost (1.981*A) (moments J.h label transverse (fun z => trigger J F z i) x q -
      M.patch k i x q)
  trigger_c : Ev (Continuous (trigger J F))

omit [Scale] [Pulp] [Annual] [Ink] [Ribbons] in
lemma cape_zero (k : Key) [UIdx] (v : ℝ) : k.cape 0 v = 1 := by
  simp [Key.cape, veil, Pattern.load]

omit [Scale] [Built] [Device] [Pulp] [Annual] [Ink] [Ribbons] in
lemma witness : ∃ i : Hy Input, Ev (i ∈ inputs) :=
  ⟨fun _ => (Classical.arbitrary _, 0), .of_forall (by intro; simp)⟩

namespace Session
open scoped Ultra.LocalTactic
variable {ν : Hy Fld} {J : Hy Journey} {F : Hy CFld} {M : Hy Movie}
  (s : Session ν k J F M)
include s

omit [Fact Scale.Ok] in
lemma gear : Gearing k :=
  let ⟨_, w⟩ := witness
  (s.live w).toGearing

omit [Fact Scale.Ok] in
lemma year : ExactCost 1 J.h := s.gear.h.of_eq s.rc.wave

lemma source (z : Hy (V 4)) (i : Hy SymIx) : Cost (-2*A) (trigger J F z i) := by
  apply coord
  exact ((raised s.year (by upar)).cost.smul
    (((Cost.const (1:ℝ)).of_le (s.rc.cut.mono fun t => t.2 z)).smul_left
      (s.size _))).mono (by upar)

lemma patch (z : Hy (V 4)) (i : Hy SymIx) (b : Ev (trigger J F z i ≠ 0)) :
    Cost pin z := by
  have e := (s.rc.cut_support (z := z)
    (b.mono fun t a => t (by simp [trigger, a]))).2
  simp only [sub_zero] at e
  exact (Cost.of_bound e).mono (by upar)

lemma pierce_start {R : Hy ℝ} (sr : Std YY R) (v : Hy ℝ) (i : Hy SymIx) :
    Pierce J.h v (1.981*A) R 1 label transverse
      (fun z => trigger J F z i) (fun z => trigger J F z i) (M.patch k i) := by
  have c : Enclosed (fun z => trigger J F z i) := by
    refine ⟨s.trigger_c.mono (fun e => (continuous_apply i).comp e), 1, .const _,
      ev_forall.mpr fun z => ev_imp.mpr fun t => ?_⟩
    by_contra ne
    exact ev_not.mp (t.mono fun e => not_lt.mpr e.le)
      ((s.patch z i (ev_not.mpr ne)).norm_lt (.const one_pos) (by upar) (by upar) (.const _))
  refine ⟨c, c, fun z e => (s.patch z i e).of_norm_le (.of_forall (norm_transverse_le _)),
    fun z => ?_, fun z _ => ?_, fun x b q l => ?_⟩
  · simp only [one_mul, and_self]
    exact (s.source z i).mono (by upar)
  · simp only [one_mul]
    exact ⟨(s.source z i).mono (by upar), Cost.diff_of_eq (.of_forall rfl)⟩
  · simpa only [one_mul] using s.entry b q ((Cost.std sr).of_le l) i

variable [SpecTheory] [Shapes] [PulpOK]

lemma scene (hn : Ev (n ≤ k.last)) : Tube k n pathDepth 0 (M.scene k n) :=
  Tube.sum fun _ b => (s.live b).tube hn

lemma start : Tube k 0 1 throughCost (J.first F - M.scene k 0) := by
  have n : Ev (0 ≤ k.last) := .of_forall (Nat.zero_le _)
  have coarse : Tube k 0 pathDepth (-3*A) (J.first F) := by
    refine ⟨s.rc.first_smooth s.cont, fun v _ X _ => ?_⟩
    simp only [cape_zero, one_smul]
    exact (s.rc.first_cost s.cont (by upar) s.size v X).mono_cost (by upar)
  refine (coarse.sub ((s.scene n).mono (by upar))).fine fun v hv Y hy => ?_
  obtain ⟨R, p⟩ := symbolize (s.rc.spool (index_ok n))
  have g : Passage (J.spool 0) J.h v Y 1 (M.patch k) (M.scene k 0 v Y) := by
    simp only [Movie.scene, Finset.sum_apply]
    refine Passage.sum std_inputs fun i mi =>
      (s.live mi).passage n p s.rc.wave (s.row mi n) (hv.mono (by upar)) (hy.mono (by upar))
        ((Cost.const _).mono (by upar)) (fun u _ => ?_)
    simp only [Pattern.load, Finset.range_zero, Finset.sum_empty, veil, pow_zero,
      Complex.ofReal_one, div_one]
    exact Cost.const _
  obtain ⟨e, d⟩ := project (by upar) s.year hv hy
    (.of_forall joinIso.symm.continuous.fst) (.of_forall joinIso.symm.continuous.snd)
    (f := trigger J F) p g fun i => ⟨_, s.pierce_start (p.field i i).std v i⟩
  exact d.of_eq (filter_all _ => by
    rw [cape_zero, one_smul, one_smul, Pi.sub_apply, Pi.sub_apply,
      trigger_first]
    exact congrArg (· - _) (intV_eq ¡e))

variable [BuiltOK]

lemma error_step (hn : Ev (n < k.last)) :
    Tube k (n+1) 1 throughCost (J.step n (M.scene k n) - M.scene k (n+1)) := by
  obtain ⟨i, w⟩ := witness
  have l := hn.mono Nat.succ_le_of_lt
  have b := ((s.scene (hn.mono le_of_lt)).one (by upar)).step
    (s.live w).toLoaded hn s.rc (s.phase w hn) (.const _)
  refine ((b.sub (s.scene l)).mono (by upar)).fine fun v hv Y hy => ?_
  simp only [Movie.scene, map_sum, ← Finset.sum_sub_distrib, Finset.sum_apply, Finset.smul_sum]
  exact Cost.sum std_inputs fun j a => ((s.live a).step hn s.rc.wave (s.phase a hn)
    (s.rc.spool (index_ok l)) (s.row a l) hv hy).mono (by upar)

lemma through (hn : Ev (n ≤ k.last)) :
    Tube k n 1 throughCost (J.progress n F - M.scene k n) := by
  have L : Local YY (fun n : Hy ℕ => Ev (n ≤ k.last) →
      Tube k n 1 throughCost (J.progress n F - M.scene k n)) := by
    unfold Tube Cost
    show_local
  refine L.induction (fun _ => ?_) (fun j _ ih g => ?_) n (s.gear.length.of_le hn) hn
  · simpa only [Journey.progress_zero] using s.start
  · obtain ⟨i, w⟩ := witness
    have h := g.mono Nat.lt_of_succ_le
    have a := (ih (h.mono le_of_lt)).step (s.live w).toLoaded h s.rc (s.phase w h) (by upar)
    exact ((a.one (by upar)).add (s.error_step h)).congr (.of_forall (by
      intro; rw [map_sub, sub_add_sub_cancel, Journey.progress_succ]; rfl))

theorem transfer {r' : Hy (Input → Reel)}
    (t : ∀ i : Hy Input, Ev (i ∈ inputs) →
      Compare k.plan k.last throughCost (k.recipe (M.reels i)) (k.recipe (r' i)))
    {v : Hy ℝ} {Y : Hy Vec} (hv : Cost pin v) (hy : Cost σ0 Y) :
    Cost throughCost (k.cape k.last v •
      (J.last k.path F v Y - stageOut k.h (play k.frame (k.sheet r') M.signal) v Y)) := by
  have yp := ((s.gear.rad.inv.cost.smul hy).mono (show Ev (0 ≤ _) by upar))
  have start := Cost.of_bound ((s.through (.of_forall (le_refl _))).2 v hv Y
    (hy.mono (by upar))).val
  refine (start.add (y := k.cape k.last v • (M.scene k k.last v Y -
    stageOut k.h (play k.frame (k.sheet r') M.signal) v Y)) ?_).congr ?_
  · simp only [Movie.scene, Movie.play_sheet, map_sum, Finset.sum_apply,
      ←Finset.sum_sub_distrib, Finset.smul_sum]
    refine Cost.sum std_inputs fun i m => ?_
    refine vec fun j => ?_
    have g := s.live m
    have e : Ev _ := filter_all _ => (¡g.valid).message (M.reels i) ¡g.rapid k.last v Y j
    simp only [Pi.smul_apply, Complex.real_smul, Pi.sub_apply, stageOut_eq]
    let dif : Hy (Mono → Spec1) := fun x =>
      (k.rad:ℂ)^x.card • k.track (M.reels i) (M.f i) k.last x j -
        k.caption (r' i) (M.f i) (j, x)
    refine (Cost.sum rows_std (f := fun x => mon x (k.rad⁻¹ • Y) *
      (veil k.frame.H (trainK k.w.dst) v * syn k.h (dif x) v)) (fun x hx =>
        (mon_cost (rows_std.of_mem_fs hx) yp).mul_left
          ((g.clip (by upar) (by upar) (t i m) (c := (j, x)) (hx.mono fun b =>
            (mem_channels _).mpr (k.mem_xs.mp b))).2 v))).of_eq ?_
    exact filter_all _ => by
      have e := ¡e
      rw [e, Key.cape, (¡g.valid).load_last]
      change _ * ((∑ x ∈ rows order, _) - _) = _
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have r : mon x Y = mon x (k.rad⁻¹ • Y) * (k.rad:ℂ)^x.card := by
        rw [mul_comm]
        have t : Y = k.rad • (k.rad⁻¹ • Y) :=
          (smul_inv_smul₀ (¡s.gear.rad.pos).ne' _).symm
        conv_lhs => rw [t]
        simp [mon, Taylor.powMon_smul]
      rw [r]
      simp only [dif, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Key.rad]
      ring
  · exact .of_forall (by
      intro
      simp only [Pi.smul_apply, Pi.sub_apply, ←smul_add, sub_add_sub_cancel]
      rfl)

end Session

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.NF
