module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Trek.Radiation.Transport
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealLinear

/-!
# Radiation on a window

For a window (with possible outer restriction of the solution to
certain retarded times), and with a comparator, we transfer the
estimates and radiation to the coordinates for the layer analysis.
In particular we calibrate the radiation against the news prescribed
at the exit.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Trek.Radiation

open scoped Extensions.Matrix

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

sb_fix_matrix

@[expose] public section
noncomputable section

open Set Filter Ultra Past Align Exit
open Past.LR (t)
open Launch (bh)
open Layer (Window grade)
open scoped ContDiff Real Matrix Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

open SmoothBranching.Extensions
open scoped RealArith Ultra.Auction Ultra.JPrice

open Layer (eps ann shoe physAnn bad wave discrepancy)

variable [Request] [Design]

/-! ### News -/

def message (b : Band) (w : Window) (p : V 4) :=
  w.news (tx (ret p - b.shift) (ang p))

section

variable [Scene] [Arenas]

structure Inflow (smooth : Bool) (k : ℕ) (u : Use) (b : Band) (c : Hy Cabin)
    (y z B : Hy Rep) (w : Window) : Prop where
  hk : 30 ≤ k
  trip : Trip (grade smooth (k+1000)) u b c y z
  fits : Ev (Fits y B)
  ok : w.Ok k
  hi : w.hi = b.hi
  early : w.early = b.early
  gap : w.gap = b.gap
  emits : Emits (grade smooth (cost k)) b c w.news

namespace Inflow

variable {smooth : Bool} {k : ℕ} {u : Use} {b : Band} {c : Hy Cabin}
  {y z B : Hy Rep} {w : Window}

omit [Request] [Design] [Scene] [Arenas] in
lemma order : (k:ℕ∞ω) + 2 ≤ grade smooth (k+1000) := by
  unfold grade
  split
  · exact_mod_cast (show ((k+2:ℕ):ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)
  · exact_mod_cast (by omega : k + 2 ≤ k + 1000)

variable (hI : Inflow smooth k u b c y z B w)

include hI

lemma ready : Ready (grade smooth (k+1000)) (arena.ext u) b c := hI.trip.ready

lemma radius : GoodR c.R := hI.ready.radius

lemma band : b.Ok := hI.ready.band_ok

variable [Sparse]

lemma at_exit {p : Hy (V 4)} (hr : Ev (1 ≤ ret p))
    (ht : Ev (t p = start b c.R)) (hz : Ev (ret p ≤ b.hi (ang p) + b.gap + b.shift)) :
    ∃ a : Hy ℝ, a ≺ 1 ∧ LR.J k a (received b c - message b w) p := by
  have he : Ev (b.early ≤ ret (b.unshifted p)) := hr.mono fun hi => by
    rw [b.ret_unshifted, Band.shift]
    rarith [hi]
  have hw : Ev (b.test (8*b.gap) (b.unshifted p)) := hz.mono fun hi => by
    rw [Band.test, b.ret_unshifted, b.sp_unshifted]
    rarith [hi, hI.band.pos]
  have hs : Ev (b.unshifted p ∈ c.slab b) := by
    have hb : Ev (m * r p ≤ π / 2) := by
      aprice [ht, costs (good_of_one hr), (medium_start b hI.radius).brief, Real.pi_pos]
    filter_upwards [hb, ht, hw, hI.radius.positive] with i hi htime hz' hp
    refine ⟨?_, ?_, .inr hz'⟩
    · change m * SmoothBranching.rad (sp (b.unshifted p)) ≤ _
      rwa [b.sp_unshifted]
    · rw [b.time_unshifted]
      unfold LR.t start at htime
      constructor <;> rarith [htime, hp]
  have hkc : (k:ℕ∞ω) + 1 ≤ grade smooth (cost k) := by
    have hle : grade smooth (k+1000) ≤ grade smooth (cost k) := by
      unfold grade cost
      split
      · exact le_rfl
      · exact_mod_cast (by omega : k + 1000 ≤ k + 10000)
    exact (add_le_add le_rfl (by decide)).trans (order.trans hle)
  obtain ⟨a, ha, hj⟩ := hI.emits _ hs he hw k hkc
  refine ⟨a, ha, hj.jet.congr ?_⟩
  exact .of_forall (Eventually.of_forall fun q => by
    dsimp only [Function.comp_apply, signalError, Pi.sub_apply]
    rw [b.shifted_unshifted, b.ret_unshifted, b.sp_unshifted]
    rfl)

lemma radiation [Compass] {p : Hy (V 4)}
    (hp : Zone (grade smooth (k+1000)) u b c y z p)
    (hz : Ev (ret p ≤ b.hi (ang p) + b.gap + b.shift)) :
    ∃ a : Hy ℝ, a ≺ 1 ∧ LR.J k a (readout (diff u b z) - message b w) p := by
  have hw : Ev (ret (anchor (start b c.R) p) ≤
      b.hi (ang (anchor (start b c.R) p)) + b.gap + b.shift) := by
    filter_upwards [hp.anchorRet, hp.early, hp.unit, hz] with i he ha hu hi
    rwa [he, anchor, ang_outPt ha hu]
  obtain ⟨a, ha, hj⟩ := hI.at_exit hp.anchorPt.one (Zone.anchorTime b c p) hw
  refine ⟨|a| + h, by aprice [ha, loss], ?_⟩
  have hw' : LR.J k (|a| + h)
      (readout (diff u b z) - received b c ∘ anchor (start b c.R) +
        (received b c - message b w) ∘ anchor (start b c.R)) p := by
    ajprice [hp.reception order 1, hp.run hj, loss]
  apply hw'.congr hp.good
  have hc : Continuous r := continuous_rad.comp continuous_sp
  filter_upwards [hp.pos, hp.early] with i hr he
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hr),
    continuous_ret.continuousAt.eventually (gt_mem_nhds he)] with q hq hlt
  have hu := rad_dir (rad_pos_iff.mp hq)
  rw [Pi.add_apply, Pi.sub_apply, Pi.sub_apply, Function.comp_apply, Function.comp_apply,
    Pi.sub_apply, ← add_sub_assoc, sub_add_cancel, message, message, anchor,
    ret_outPt (le_of_lt hlt) hu, ang_outPt hlt hu]

/-! ### Whole strip -/

lemma strip : Ev (∀ p ∈ w.strip,
    Here b c.R (sink b p) ∧ p ∈ Canvas.ball 1) := by
  filter_upwards [strip_here hI.band ⟨hI.hi, hI.gap⟩ hI.radius] with i hi
  intro p hp
  exact ⟨hi _ hp, (one_mul _).trans_le hp.2.1.2⟩

lemma valid : Ev (∀ p ∈ w.strip, Canvas.Valid 1 (grade smooth k) z p) := by
  have hk : 2 ≤ grade smooth k := by
    unfold grade
    split
    · decide
    · exact_mod_cast ((by decide : 2 ≤ 30).trans hI.hk)
  have hk' : grade smooth k ≤ grade smooth (k+1000) := by
    unfold grade
    split
    · exact le_rfl
    · exact_mod_cast (by omega : k ≤ k+1000)
  filter_upwards [hI.strip, hI.trip.valid] with i hs hi
  intro p hp
  have hv := hi _ (hs p hp).1
  rw [rise_sink] at hv
  exact (hv (hs p hp).2).of_le hk hk'

lemma agree : Ev (∀ p ∈ w.strip, Layer.ret p ≤ w.early →
    z p = B p ∧ z =ᶠ[𝓝 p] y) := by
  have he : Ev (m * w.early ≤ 0.05 * r0) := by aprice [scales]
  filter_upwards [he, hI.strip, hI.trip.agree, hI.fits] with i hm hs ha hf
  intro p hp hu
  have hr := (div_le_iff₀' m_pos).mp hu
  have hb : B p = y p := hf p
    ⟨⟨by aprice [hp.1.1, r0_pos], by rarith [hr, hm]⟩, hp.2.1.2⟩
    (by aprice [hp.1.2, r0_pos])
  have hv := ha _ (hs p hp).1
  rw [rise_sink, ret_sink_layer, Band.shift] at hv
  rw [hI.early] at hu
  have e := hv (hs p hp).2 (by rarith [hu])
  exact ⟨e.self_of_nhds.trans hb.symm, e⟩

end Inflow
end

/-! ### Annular coordinates -/

section
variable [Moment] (b : Band) (p : V 4)

def point := sink b (ann p)

lemma t_ann : t (ann p) = r0 * r p + m * t p := LR.t_tx ..

lemma r_ann : r (ann p) = r0 * r p := by
  rw [ann, r_tx, rad_smul, abs_of_pos r0_pos]

lemma ang_ann : ang (ann p) = ang p := by
  rw [ann, ang_tx, dir_smul r0_pos]

lemma ret_ann : Layer.ret (ann p) = t p := by
  change ret (ann p) / m = _
  rw [ret_eq, t_ann, r_ann, add_sub_cancel_left, mul_div_cancel_left₀ _ m_pos.ne']

lemma ret_pt : ret (point b p) = t p + b.shift := by
  rw [point, ret_sink_layer, ret_ann]

lemma r_pt : r (point b p) = r p / eps := by
  rw [point, r_sink, r_ann, eps, div_div_eq_mul_div, div_eq_inv_mul, mul_comm r0]

lemma ang_pt : ang (point b p) = ang p := by
  rw [point, ang_sink, ang_ann]

lemma sp_pt : sp (point b p) = eps⁻¹ • sp p := by
  rw [point, sp_sink, ann, sp_tx, smul_smul, eps, inv_div, div_eq_inv_mul]

lemma t_pt : t (point b p) = r p / eps + (t p + b.shift) := by
  rw [← ret_pt, ret_eq, r_pt, add_sub_cancel]

lemma point_eq : point b p =
    tx (r p / eps + (t p + b.shift)) (eps⁻¹ • sp p) := by
  rw [← t_pt, ← sp_pt, LR.t, tx_sp]

lemma phys_pt (g : Rep) : physAnn g p = inCore b g (point b p) :=
  (inCore_sink ..).symm

lemma bad_pt (g : Rep) : bad g p = sway (inCore b g) (point b p) := by
  rw [bad, phys_pt b, sway, nullForm, ang_pt]
  rfl

lemma cont_ann : Continuous ann :=
  ((continuous_const.mul (continuous_rad.comp continuous_sp)).add
    (continuous_const.mul (continuous_apply 0))).tx
      ((continuous_const (y := r0)).smul continuous_sp)

lemma cont_point : Continuous (point b) :=
  (sink_cont b).comp cont_ann

def weighted (f : Rep) (q : V 4) :=
  (r q / eps) • scrTF (ang q) (f (point b q))

lemma wave_pt (B g : Rep) :
    wave B g p = weighted b (inCore b g - inCore b B) p := by
  rw [wave, phys_pt b, phys_pt b]
  rfl

lemma pd_weighted (f : Rep) (hd : DifferentiableAt ℝ (weighted b f) p)
    (hf : DifferentiableAt ℝ f (point b p)) :
    pd 0 (weighted b f) p = readout f (point b p) := by
  let e : V 4 := Pi.single 0 1
  have hs (x : ℝ) : sp (p + x • e) = sp p := by
    rw [sp_add, sp_smul, show sp e = 0 from sp_single_zero _, smul_zero, add_zero]
  have he (x : ℝ) : point b (p + x • e) = point b p + x • e := by
    apply LR.t_sp_ext
    · have plus (q : V 4) : t (q + x • e) = t q + t (x • e) := rfl
      rw [t_pt, plus, plus, t_pt, r, hs, add_right_comm (t p), ← add_assoc]
    · rw [sp_pt, hs, sp_add, sp_pt, sp_smul, show sp e = 0 from sp_single_zero _,
        smul_zero, add_zero]
  have deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : V 4} {F : V 4 → E}
      (h : DifferentiableAt ℝ F q) :
      HasDerivAt (fun x : ℝ => F (q + x • e)) (pd 0 F q) 0 := by
    have dx : HasDerivAt (fun x : ℝ => q + x • e) e 0 := by
      simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const e).const_add q)
    exact (show HasFDerivAt F (fderiv ℝ F q) (q + (0:ℝ) • e) from
      by rw [zero_smul, add_zero]; exact h.hasFDerivAt).comp_hasDerivAt 0 dx
  have hc := ((screen (ang p)).hasFDerivAt.comp_hasDerivAt 0 (deriv hf)).const_smul
    (r p / eps)
  apply (deriv hd).unique
  rw [readout, r_pt, ang_pt]
  exact hc.congr_of_eventuallyEq (.of_forall fun x => by
    dsimp only [Function.comp_apply]
    rw [weighted, he, ang, r, hs]
    rfl)

end

variable [Scene] [Sparse] [Arenas]

/-- A measurement on the annulus, in the window. -/
structure Test (smooth : Bool) (k : ℕ) (u : Use) (b : Band) (c : Hy Cabin)
    (y z B : Hy Rep) (w : Window) (p : Hy (V 4)) : Prop
    extends Inflow smooth k u b c y z B w where
  mem : Ev (ann p ∈ w.strip)
  finite : t p ≲ 1

namespace Test
open scoped RealLinear

variable {smooth : Bool} {k : ℕ} {u : Use} {b : Band} {c : Hy Cabin}
  {y z B : Hy Rep} {w : Window} {p : Hy (V 4)}
  (hp : Test smooth k u b c y z B w p)

include hp

lemma here : Ev (Here b c.R (point b p)) :=
  (hp.toInflow.strip.and hp.mem).mono fun h => (h.1 _ h.2).1

section
omit [Sparse]

lemma finite_ret : ret (point b p) ≲ 1 := by
  have e : Ev (ret (point b p) = t p + b.shift) := .of_forall (ret_pt ..)
  aprice [e, hp.finite]

lemma cut : Ev (ret (point b p) ≤ b.hi (ang (point b p)) + b.gap + b.shift) := by
  filter_upwards [hp.mem] with i hi
  rw [point, ret_sink_layer, ang_sink, add_le_add_iff_right, ← hp.hi, ← hp.gap]
  exact hi.2.2

lemma times : Ev (1.95 * r0 ≤ t (ann p) ∧ t (ann p) ≤ 3.4 * r0) :=
  hp.mem.mono fun h => h.1

end

lemma zone (h : Ev (w.early ≤ t p)) :
    Zone (grade smooth (k+1000)) u b c y z (point b p) := by
  refine ⟨hp.trip, hp.here.and ?_, ?_⟩
  · filter_upwards [h] with i hi
    rw [ret_pt, Band.shift, ← hp.early]
    rarith [hi]
  · aprice [hp.finite_ret, medium_start b hp.toInflow.radius]

lemma offset : Ev (|t (ann p) - r (ann p)| < 0.05 * r0) := by
  have h : Ev (t (ann p) - r (ann p) = m * t p) := .of_forall (by
    intro i
    rw [t_ann, r_ann, add_sub_cancel_left])
  aprice [h, hp.finite, scales]

lemma ann_bounds : Ev (1 ≤ r p ∧ r p ≤ 4) := by
  have h : Ev (r0 ≤ r0 * r p ∧ r0 * r p ≤ 4 * r0) := by
    filter_upwards [hp.times, hp.offset] with i hi he
    rw [r_ann] at he
    rlinear [hi, he]
  aprice [h, scales.1]

lemma rad_pos : Ev (0 < r p) := by aprice [hp.ann_bounds]

lemma eps_time : t (point b p) ≐ eps⁻¹ := by
  have he : Ev (t (point b p) = m⁻¹ * t (ann p) + b.shift) :=
    .of_forall (t_sink ..)
  unfold eps
  aprice [he, hp.times, scales]

lemma germ_comparator : Ev (B =ᶠ[𝓝 (ann p)] arena.ext u ∧ B =ᶠ[𝓝 (ann p)] y) := by
  filter_upwards [hp.fits, hp.trip.move, hp.times, hp.offset, core_clear] with i hf hm ht he hc
  have hr : r (ann p) < π/2 := by rlinear [hc, ht, he]
  have hmv : y =ᶠ[𝓝 (ann p)] arena.ext u :=
    (hm (ann p) (by change |t (ann p)| ≤ _; rlinear [ht]) hr.le).1
      (by change r _ ≤ _; rlinear [ht, he])
  suffices e : B =ᶠ[𝓝 (ann p)] y from ⟨e.trans hmv, e⟩
  have ct : ContinuousAt t (ann p) := (continuous_apply 0).continuousAt
  have cr : ContinuousAt r (ann p) := (continuous_rad.comp continuous_sp).continuousAt
  have hu : t (ann p) ∈ Ioo (1.9*r0) (4*r0) := by rlinear [ht, he]
  have hd : t (ann p) - r (ann p) < 0.05*r0 := (abs_lt.mp he).2
  filter_upwards [ct.eventually (isOpen_Ioo.mem_nhds hu), cr.eventually (gt_mem_nhds hr),
    (ct.sub cr).eventually (gt_mem_nhds hd)] with q hq hqr hqd
  exact hf q ⟨⟨hq.1.le, (sub_lt_iff_lt_add'.mp hqd).le⟩, hqr.le⟩ hq.2.le

lemma normP : ‖p‖ ≲ 1 := by
  have e : Ev (‖p‖ ≤ max |t p| (r p)) := by
    apply Eventually.of_forall
    intro i
    refine (pi_norm_le_iff_of_nonneg (le_max_of_le_left (abs_nonneg _))).mpr ?_
    refine Fin.cases (le_max_left _ _) ?_
    intro j
    exact le_max_of_le_right (((norm_le_pi_norm (sp p) j)).trans (norm_le_rad _))
  aprice [e, hp.finite, hp.ann_bounds]

lemma jet_polar (n : ℕ) :
    JetAt .base n 1 r p ∧ JetAt .base n 1 ang p := by
  unfold r ang
  constructor <;> ajprice [hp.normP, hp.ann_bounds]

lemma pull {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (V 4 → E)} {L : Budget} {n : ℕ} {a : Hy ℝ}
    (h : Ev (w.early ≤ t p)) (hf : CJ L n a f (point b p)) :
    JetAt L n a (f ∘ point b) p := by
  have hz := hp.zone h
  apply hf.jet_ret hz.good (.of_forall rfl)
  · have e : Ev (point b = fun q =>
          tx (r q / eps + (t q + b.shift)) (eps⁻¹ • sp q)) := .of_forall (funext (point_eq b))
    apply JetAt.congr _ (e.mono fun he => EventuallyEq.of_eq he)
    have ht : JetAt L n 1 t p := by unfold LR.t; ajprice [hp.normP]
    ajprice [hp.normP, ht, (hp.jet_polar n).1, hp.eps_time, hz.medium]
  · apply JetAt.congr _ (.of_forall (Eventually.of_forall (ret_pt b)))
    unfold LR.t
    ajprice [hp.normP, hz.one]

lemma pulsed (h : Ev (w.early ≤ t p)) :
    JetAt bh k eps (diff u b z ∘ point b) p := by
  have hz := hp.zone h
  apply hp.pull h
  exact ((hz.drift (le_self_add.trans Inflow.order)).front hz.shell).mono
    (by aprice [hp.eps_time])

omit hp [Sparse] [Scene] [Arenas] in
lemma phys_eq [Moment] {q : V 4} {A C : Rep} (h : A (ann q) = C (ann q)) :
    physAnn A q = physAnn C q ∧ bad A q = bad C q := by
  have he : physAnn A q = physAnn C q := by
    unfold physAnn Canvas.phys
    rw [h]
  exact ⟨he, by rw [bad, bad, he]⟩

lemma cmp : Ev (∀ᶠ q in 𝓝 p,
    physAnn B q = physAnn (arena.ext u) q ∧ bad B q = bad (arena.ext u) q) := by
  filter_upwards [hp.germ_comparator] with i hi
  exact (cont_ann.continuousAt.eventually hi.1).mono fun _ h => phys_eq h

lemma phys_jet (h : Ev (w.early ≤ t p)) :
    JetAt bh k eps (physAnn z - physAnn B) p := by
  apply (hp.pulsed h).congr
  filter_upwards [hp.cmp] with i hi
  filter_upwards [hi] with q hq
  rw [Pi.sub_apply, hq.1, phys_pt b, phys_pt b]
  rfl

lemma bad_jet (h : Ev (w.early ≤ t p)) :
    JetAt bh k (eps^2) (bad z - bad B) p := by
  have hd := ((hp.zone h).drift (le_self_add.trans Inflow.order)).relative hp.finite_ret
  apply ((hp.pull h hd).mono (by aprice [hp.eps_time])).congr
  filter_upwards [hp.cmp] with i hi
  filter_upwards [hi] with q hq
  rw [Pi.sub_apply, hq.2, bad_pt b, bad_pt b]
  rfl

lemma wave_jet (h : Ev (w.early ≤ t p)) :
    JetAt bh k 1 (weighted b (diff u b z)) p := by
  have hε : Ev (0 < eps) := .of_forall (div_pos m_pos r0_pos)
  unfold weighted scrTF scrProj
  ajprice [hp.pulsed h, (hp.jet_polar k).1, (hp.jet_polar k).2, hε]

lemma discrepancy_germ (h : Ev (w.early ≤ t p)) :
    Ev (discrepancy w B z =ᶠ[𝓝 p]
      (readout (diff u b z) - message b w) ∘ point b) := by
  have hk : 1 ≤ (k:ℕ∞ω) := by exact_mod_cast ((by decide : 1 ≤ 30).trans hp.hk)
  filter_upwards [hp.cmp, (hp.zone h).cd, (hp.wave_jet h).cd] with i hi hd hw
  have e : wave B z =ᶠ[𝓝 p] weighted b (diff u b z) := by
    filter_upwards [hi] with q hq
    rw [weighted, diff, Pi.sub_apply, ← phys_pt, ← phys_pt, wave, hq.1]
    rfl
  filter_upwards [e.pd 0, (cont_point b).continuousAt.eventually (hd.eventually (by decide)),
    (hw.of_le hk).eventually (by decide)] with q he hd' hw'
  rw [discrepancy, he, pd_weighted _ _ _ (hw'.differentiableAt one_ne_zero)
    (hd'.differentiableAt (by decide)), Function.comp_apply, Pi.sub_apply,
    message, ret_pt, ang_pt, add_sub_cancel_right]
  rfl

lemma early_germ (h : Ev (t p < w.early)) :
    Ev (physAnn z - physAnn B =ᶠ[𝓝 p] 0 ∧
      bad z - bad B =ᶠ[𝓝 p] 0 ∧ discrepancy w B z =ᶠ[𝓝 p] 0) := by
  filter_upwards [hp.toInflow.agree, hp.mem, hp.germ_comparator, h, hp.rad_pos]
    with i hi hm hb he hr
  have e := (hi _ hm (by rw [ret_ann]; exact he.le)).2.trans hb.2.symm
  have ep : ∀ᶠ q in 𝓝 p, physAnn z q = physAnn B q ∧ bad z q = bad B q :=
    (cont_ann.continuousAt.eventually e).mono fun _ h => phys_eq h
  refine ⟨ep.mono fun _ h => sub_eq_zero.mpr h.1, ep.mono fun _ h => sub_eq_zero.mpr h.2, ?_⟩
  have ew : wave B z =ᶠ[𝓝 p] 0 := by
    filter_upwards [ep] with q hq
    rw [wave, hq.1, sub_self]
    change _ • screen (ang q) 0 = 0
    rw [map_zero, smul_zero]
  have ct : Continuous t := continuous_apply 0
  have cr : Continuous r := continuous_rad.comp continuous_sp
  filter_upwards [ct.continuousAt.eventually (gt_mem_nhds he),
    cr.continuousAt.eventually (lt_mem_nhds hr), ew.pd 0] with q hq hrq heq
  rw [discrepancy, heq, pd_zero, hp.ok.news_zero (Layer.angle q)
    (rad_dir (rad_pos_iff.mp hrq)) (q 0) hq.le, sub_self, Pi.zero_apply]

lemma estimates [Compass] :
    JetAt bh k eps (physAnn z - physAnn B) p ∧
    JetAt bh k (eps^2) (bad z - bad B) p ∧
    ∃ a : Hy ℝ, a ≺ 1 ∧ JetAt .base k a (discrepancy w B z) p := by
  rcases ev_or.mp (.of_forall (lt_or_ge (t p) w.early)) with h | h
  · have he := hp.early_germ h
    exact ⟨JetAt.zero.congr (he.mono fun h => h.1), JetAt.zero.congr (he.mono fun h => h.2.1),
      0, by aprice [], JetAt.zero.congr (he.mono fun h => h.2.2)⟩
  · obtain ⟨a, ha, hj⟩ := hp.toInflow.radiation (hp.zone h) hp.cut
    exact ⟨hp.phys_jet h, hp.bad_jet h, a, ha,
      (hp.pull h (CJ.of_J hj)).congr (hp.discrepancy_germ h)⟩

end Test

lemma legEnd [Compass] {smooth : Bool} {k : ℕ} {u : Use} {b : Band} {c : Hy Cabin}
    {y z B : Hy Rep} {w : Window} (hi : Inflow smooth k u b c y z B w) :
    Layer.LegEnd smooth k w B z where
  window := hi.ok
  valid := hi.valid
  agree := hi.agree.mono fun h p hp hu => (h p hp hu).1
  estimates p hp hu := by
    obtain ⟨ha, hb, a, h, hj⟩ := Test.estimates ⟨hi, hp, hu⟩
    refine ⟨ha.bound, hb.bound, ?_⟩
    aprice [(hj.of_le (ev_const.mpr (Nat.sub_le k 1))).bound, h]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Trek.Radiation
