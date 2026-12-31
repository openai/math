module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Stage.Record
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Leakage
public import OAI.Analysis.NormEstimates.Absorption
import OAI.Analysis.AsymptoticField.Representatives
import OAI.Analysis.AsymptoticField.CIWidth

/-! # Early estimates and setup of the late contest

1. Wash bound (`Booth.wash`) — weighted absorption with no law.
2. Low-beat iteration — a particular solution (`Whole.tune`).
3. End of file: `Campaign` setup. We will prove the remaining
   estimate for such a residual campaign, and put it all together
   in Proof. We already have momentum and velocity up to start
   (`Campaign.pre_bound`).

## Low-beat fields preserved by cleared dynamics

For use on spray inputs. Primitive, Leray, multiplication by the
geometry, and the Duhamel maps preserve subtone. We work with fields
on the full stage, and demand beat properties only on the low segment
(the fields vanish through remaining working times).

Picard particular: `Whole.tune` gives a candidate `Tune` solving
the no-law response with very small primitive error. `Echo.picard`
iterates on a would-be velocity f (initially the spray Q):

* proposed momentum m := echo(f) = drift(B f);
* reply velocity := Q + Leray(m);
* discrepancy between f and reply shrinks geometrically.

The contraction (`Echo.shrink`) doesn't charge the propagator:
on subtones the gain for integrating ($e^{-S_{206}}$) outpaces
the geometry loss for A, so estimate on the low interval via

  m = ∫ B f − ∫ Aᵀ m

absorbing the second term. This also lets the first iterate be
priced by a mass of Q rather than pointwise size.

Use one finite proposed m and its reply velocity, not a limit.
-/

open OAI.Analysis AsymptoticField.SeparatedParameters NormEstimates
open PotentialTheory.BiotSavart

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.PressureLaw.Stage

open AsymptoticField Set Relay Filter Topology
open scoped Interval FastCol Matrix Matrix.Norms.Elementwise Quick

variable [Scale]

section
open Matrix

/-! ## A wash estimate

Absorb candidates with only a small primitive error.
No branch law — or compatibility — needed.
-/

/-- Nonnegative envelope of bounded integral. -/
structure Mass (a b : 𝓡) (w : 𝓡 → 𝓡) (M : ℝ) : Prop where
  order : a ≤ b
  ni : NearlyInternalOn w (Icc a b)
  pos : ∀ t ∈ Icc a b, 0 ≤ w t
  bound : ‖intervalIntegral a b w‖ ≤ M

namespace Mass
variable {a b t : 𝓡} {w : 𝓡 → 𝓡} {M : ℝ}

lemma nonneg (h : Mass a b w M) : 0 ≤ M := (norm_nonneg _).trans h.bound

lemma part (h : Mass a b w M) (ht : t ∈ Icc a b) : Mass a t w M := by
  have l : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  exact ⟨ht.1, h.ni.mono l, fun _ hu => h.pos _ (l hu),
    (h.ni.norm_intervalIntegral_segment h.pos le_rfl ht.1 ht.2).trans h.bound⟩

lemma flat (hab : a ≤ b) (hs : ‖b - a‖ ≤ 1) (hn : 0 ≤ M) :
    ∃ w, Mass a b w M ∧ ∀ t, ‖w t‖ = M := by
  obtain ⟨z, hz, hzm⟩ := exists_col_nonneg hn
  refine ⟨fun _ => z, ⟨hab, .const z, fun _ _ => hz, ?_⟩, fun _ => hzm⟩
  rw [intervalIntegral_const, norm_smul, hzm]
  exact mul_le_of_le_one_left hn hs

lemma fill (h : Mass a b w M) (hs : ‖b - a‖ ≤ 1) {B} (hb : M ≤ B) :
    ∃ v, Mass a b v B ∧ ∀ t ∈ Icc a b, ‖w t‖ ⊔ B ≤ ‖v t‖ := by
  obtain ⟨v, hv, he⟩ := flat h.order hs (h.nonneg.trans hb)
  refine ⟨fun t => w t + v t, ⟨h.order, h.ni.add hv.ni,
    fun t ht => add_nonneg (h.pos t ht) (hv.pos t ht), ?_⟩, fun t ht => ?_⟩
  · rw [intervalIntegral_add (by rw [uIcc_of_le h.order]; exact h.ni)
      (by rw [uIcc_of_le h.order]; exact hv.ni)]
    trop [h.bound.trans hb, hv.bound]
  · rw [← he t]
    exact sup_le (AsymptoticField.norm_mono (h.pos _ ht) (le_add_of_nonneg_right (hv.pos _ ht)))
      (AsymptoticField.norm_mono (hv.pos _ ht) (le_add_of_nonneg_left (h.pos _ ht)))

lemma charge (h : Mass a b w M) {c W : ℝ} {f : 𝓡 → AsymptoticVector3}
    (hW : 0 < W) (hc : 0 ≤ c) (hf : NearlyInternalOn f (Icc a b))
    (he : ∀ t ∈ Icc a b, W * ‖f t‖ ≤ c * ‖w t‖) :
    W * ‖intervalIntegral a b f‖ ≤ c * M := by
  rw [mul_comm, ← le_div_iff₀ hW, mul_div_right_comm]
  refine le_trans (norm_intervalIntegral_le_norm_intervalIntegral ?_ ?_ ?_ (div_nonneg hc hW.le) ?_)
    (mul_le_mul_of_nonneg_left h.bound (div_nonneg hc hW.le)) <;>
    rw [uIcc_of_le h.order]
  · exact hf
  · exact h.ni
  · exact h.pos
  · intro t ht; rw [← mul_div_right_comm, le_div_iff₀ hW, mul_comm]; exact he t ht

end Mass

variable [Params] {d : Stage} {t : 𝓡}

lemma OK.weight_pos (l : OK d) (ht : t ∈ d.early) : 0 < d.weight t :=
  zero_lt_one.trans_le (l.weight _ ht).1

lemma OK.short_from (l : OK d) {s} (hs : s ∈ d.all) (ht : t ∈ d.all) :
    ‖t - s‖ ≤ 1 := by
  trop [l.short _ hs, l.short _ ht]

namespace Booth

variable (w : Booth d) (l : OK d) {x : AsymptoticVector3}
include l

lemma leray_bound [NearlyInternal.ColKernelTheory] {W A : ℝ}
    (ht : t ∈ d.b.U) (hw : 0 < W) (hn : 0 ≤ A)
    (hm : ∀ x ∈ d.Ω, W * ‖w.m (t, x)‖ ≤ A) :
    W * ‖w.leray (t, x)‖ ≤ A := by
  rw [← le_div_iff₀' hw]
  exact (l.vie.shot ht).out_norm l.board.openΩ (w.source l ht)
    (fun _ hx => (le_div_iff₀' hw).mpr (hm _ hx)) (div_nonneg hn hw.le) _

lemma quiet (ht : t ∈ d.all) (hx : x ∈ d.Ω)
    (hz : EqOn w.S 0 (d.b.slab (Icc d.desk.start t))) :
    w.m (t, x) = w.credit (t, x) + drift d.g d.desk.start (Vie.eddy d.g w.v) (t, x) := by
  rw [w.credit_eq l ⟨l.span ht, hx⟩, target]
  rw [sub_add_eq_add_sub, eq_sub_iff_add_eq, add_right_inj]
  refine l.natural_drift.eq (l.span ht) hx (fun s hs => ?_)
  have hs' := ordConnected_Icc.uIcc_subset l.enter ht hs
  rw [uIcc_of_le ht.1] at hs
  rw [Pi.sub_apply, div_zero (p := (s, x)) (S := w.S) l.board l.vie ⟨l.span hs', hx⟩
    (eventually_of_mem (l.board.openΩ.isOpen.mem_nhds hx) (fun _ hy => hz ⟨hs, hy⟩)),
    sub_zero]

lemma linear_gain {c M} {m : 𝓡 → 𝓡}
    (ht : t ∈ d.early) (hx : x ∈ d.Ω)
    (hm : Mass d.desk.start t m M)
    (hc : 0 ≤ c)
    (hv : ∀ s ∈ Icc d.desk.start t, d.weight s * ‖w.v (s, x)‖ ≤ ‖m s‖)
    (hg : ∀ s ∈ Icc d.desk.start t,
      d.weight t * ‖((d.g.F (t, x))⁻¹)ᵀ * (d.g.F (s, x))ᵀ * d.g.B (s, x)‖ ≤ c * d.weight s) :
    d.weight t * ‖drift d.g d.desk.start (Vie.eddy d.g w.v) (t, x)‖ ≤ c * M := by
  let R := ((d.g.F (t, x))⁻¹)ᵀ
  have ha := l.span l.enter
  have hb := l.span (l.useEarly ht)
  have hf := l.vie.regF.transpose.mulVec (Vie.OK.reg_eddy l.vie w.vr)
  rw [drift, driftRaw, ← mul_vec_integral l.board hf ha hb hx (R := R) (fun _ _ => rfl)]
  refine hm.charge (l.weight_pos ht) hc
    ((reg_column ((RegularOn.const R).mulVec hf) hx).ni.mono (l.board.interval.out ha hb))
    (fun s hs => ?_)
  rw [Vie.eddy, mulVec_mulVec, mulVec_mulVec]
  refine le_trans (mul_le_mul_of_nonneg_left (norm_mulVec_le ..) (l.weight_pos ht).le) ?_
  rw [← mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_right (hg _ hs) (norm_nonneg _)) ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hv _ hs) hc

variable [NearlyInternal.ColKernelTheory]

/-- Momentum bound with a weighted-L¹ envelope on the input.
Using the ultrametric norm at every addition, bound the projected
momentum by the same bound as the momentum, and the momentum
by strict contraction (linear_gain) plus error. -/
lemma wash {m M E} (ht : t ∈ d.early)
    (hz : EqOn w.S 0 (d.b.slab (Icc d.desk.start t)))
    (hm : Mass d.desk.start t m M)
    (herr : ∀ p ∈ d.b.slab (Icc d.desk.start t), d.weight p.1 * ‖w.credit p‖ ≤ E)
    (hin : ∀ p ∈ d.b.slab (Icc d.desk.start t), d.weight p.1 * ‖w.input p‖ ≤ ‖m p.1‖) :
    ∀ p ∈ d.b.slab (Icc d.desk.start t), d.weight p.1 * ‖w.m p‖ ≤ M ⊔ E := by
  have hte : Icc d.desk.start t ⊆ d.early := Icc_subset_Icc_right ht.2
  obtain ⟨c, hc, hn, hg⟩ := l.gain
  refine (AbsorptionTest.boundsOn _ _).absorb_max (le_sup_of_le_left hm.nonneg) hc ?_ ?_
  · obtain ⟨A, hA⟩ := w.ms
    exact ⟨_, fun _ hp => mul_le_mul (l.weight _ (hte hp.1)).2
      (hA.norm ⟨l.span (l.useEarly (hte hp.1)), hp.2⟩ (l.useEarly (hte hp.1)))
      (norm_nonneg _) (Real.exp_pos _).le⟩
  rintro B hB hb ⟨r, x⟩ ⟨hr, hx⟩
  have hre := hte hr
  have hrs : Icc d.desk.start r ⊆ Icc d.desk.start t := Icc_subset_Icc_right hr.2
  rw [w.quiet l (l.useEarly hre) hx (fun _ hp => hz ⟨hrs hp.1, hp.2⟩)]
  refine le_trans (mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_add_le_max ..)
    (l.weight_pos hre).le) ?_
  rw [mul_max_of_nonneg _ _ (l.weight_pos hre).le]
  -- B also pays for weighted projections; create a new envelope
  -- v covering both them and weighted input. Its mass is still B.
  obtain ⟨v, hv, hve⟩ := hm.fill (l.short_from l.enter (l.useEarly ht)) (le_sup_left.trans hB.le)
  refine sup_le_sup (le_sup_of_le_right (herr _ ⟨hr, hx⟩))
    (w.linear_gain l hre hx (hv.part hr) hn ?_ (fun _ hs => hg _ hre _ hs _ hx))
  intro s hs
  have hs' := hrs hs
  have hw := l.weight_pos (hte hs')
  rw [w.velocity, Pi.add_apply]
  refine le_trans (mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_add_le_max ..) hw.le) ?_
  rw [mul_max_of_nonneg _ _ hw.le]
  exact (sup_le_sup (hin (s, x) ⟨hs', hx⟩)
    (w.leray_bound l (l.span (l.useEarly (hte hs'))) hw hv.nonneg
      (fun y hy => hb (s, y) ⟨hs', hy⟩))).trans (hve s hs')

lemma early {E} (ht : t ∈ d.early)
    (hz : EqOn w.S 0 (d.b.slab (Icc d.desk.start t))) (hn : 0 ≤ E)
    (herr : ∀ p ∈ d.b.slab (Icc d.desk.start t), ‖w.credit p‖ ≤ E)
    (hin : ∀ p ∈ d.b.slab (Icc d.desk.start t), ‖w.input p‖ ≤ E) :
    ∀ p ∈ d.b.slab (Icc d.desk.start t),
      ‖w.m p‖ ≤ cost 812.4 * E ∧ ‖w.v p‖ ≤ cost 812.4 * E := by
  have hw : ∀ s ∈ Icc d.desk.start t, d.weight s ∈ Icc 1 (cost 812.4) :=
    fun _ hs => l.weight _ ⟨hs.1, hs.2.trans ht.2⟩
  have hb := (hw t ⟨ht.1, le_rfl⟩).1.trans (hw t ⟨ht.1, le_rfl⟩).2
  have hp := mul_nonneg (zero_le_one.trans hb) hn
  obtain ⟨m, hm, hme⟩ := Mass.flat ht.1 (l.short_from l.enter (l.useEarly ht)) hp
  have he : ∀ p ∈ d.b.slab (Icc d.desk.start t), ‖w.m p‖ ≤ cost 812.4 * E := by
    intro p hq
    refine (le_mul_of_one_le_left (norm_nonneg _) (hw _ hq.1).1).trans ?_
    refine (w.wash l ht hz hm ?_ ?_ p hq).trans (sup_idem _).le
    · exact fun _ hr => mul_le_mul (hw _ hr.1).2 (herr _ hr)
        (norm_nonneg _) (zero_le_one.trans hb)
    · exact fun _ hr => (mul_le_mul (hw _ hr.1).2 (hin _ hr)
        (norm_nonneg _) (zero_le_one.trans hb)).trans (hme _).ge
  rintro ⟨s, x⟩ hq
  have hs := l.span (l.useEarly ⟨hq.1.1, hq.1.2.trans ht.2⟩)
  refine ⟨he _ hq, ?_⟩
  rw [w.velocity, Pi.add_apply]
  exact (IsUltrametricDist.norm_add_le_max ..).trans
    (sup_le ((hin _ hq).trans (le_mul_of_one_le_left hn hb))
      ((l.vie.shot hs).out_norm l.board.openΩ (w.source l hs)
        (fun y hy => he (s, y) ⟨hq.1, hy⟩) hp _))

end Booth

lemma wash [HarmonicTransfer.FarApart] [NearlyInternal.ColKernelTheory] {b law p u w e}
    (l : d.OK) (stop : d.desk.stop = d.low.b)
    (hr : Response d.desk b d.Y law p u)
    (hz : EqOn u.S 0 d.desk.zone) (he : d.Pays u e)
    (hw : NearlyInternalOn w d.all) (hn : ∀ t ∈ d.all, 0 ≤ w t)
    (hin : ∀ x ∈ d.b.slab d.all, d.weight x.1 * ‖d.incident p x‖ ≤ ‖w x.1‖) :
    d.Wash u w e := by
  obtain ⟨z, h⟩ := l.record hr
  rintro ⟨t, y⟩ ⟨ht, hy⟩
  obtain ⟨x, hx, rfl⟩ := l.chart.hat.surjOn hy
  rw [← show z.m (t, x) = u.m (t, d.hat x) from h.m ⟨ht, hx⟩]
  refine z.wash l ⟨l.forward, stop.le⟩ ?_ ⟨l.forward, hw, hn, le_rfl⟩ ?_ ?_ (t, x) ⟨ht, hx⟩
  · intro q hq
    exact (h.S hq).trans (hz ⟨hq.1, l.chart.hat.mapsTo hq.2⟩)
  · intro q hq
    have hpay : ‖z.credit q‖ ≤ _ := h.price l hr he hq.1 hq.2
    have hw := l.weight _ ⟨hq.1.1, hq.1.2.trans stop.le⟩
    trop [hw.1, hw.2, hpay, he.1]
  · intro q hq
    rw [h.input l hr hq]
    exact hin q hq

end

section

open Matrix

lemma jac_zero {g : Vie} {p} {f : VF}
    (hz : slice f p.1 =ᶠ[𝓝 p.2] fun _ => 0) : g.jac f p = 0 := by
  rw [Vie.jac, Shot.jac, jacobianWithin_congr hz,
    show jacobianWithin univ (fun _ => (0 : AsymptoticVector3)) p.2 =
      0 by ext; simp [jacobianWithin, dirDerivWithin_const], zero_mul]

variable [p : Params]

variable {d : Stage} {r : Cut} {t : 𝓡}

/-! ## Timelines; low-beat fields -/

namespace OK
variable (l : OK d)
include l

lemma lowLate : d.low.span ⊆ d.late := Icc_subset_Icc_right l.curtain

lemma useLoop : d.low.span ⊆ d.all := l.lowLate.trans l.useLate

lemma openLate : d.low.a ∈ d.late := l.lowLate ⟨le_rfl, d.low.order⟩

lemma lateDrum : d.highLate.OK d.b :=
  ⟨ordConnected_Icc, l.useLate.trans l.span, fun _ ht => l.short _ (l.useLate ht),
    fun _ _ _ hv => hv.elim⟩

lemma lowStart : start ∈ d.low.span :=
  ⟨l.wake.le.trans (hand_mono (by norm_num)), by
    rw [l.leave]
    exact hand_mono (by norm_num)⟩

end OK

namespace Whole
variable (s : Whole d r)
include s

lemma open_day : span ⊆ d.late := Icc_subset_Icc s.lowStart.1 s.end_eq.ge

lemma use_day : span ⊆ d.all := s.open_day.trans s.useLate

lemma last : d.low.b < d.desk.stop := by
  rw [s.leave, s.end_eq]
  exact hand_lt_finish (by rw [norm_neg, norm_one])

end Whole

/-- Low-only (in support through working times); temporally
oscillatory in the Beat sense; on late times has full mixed spatial
rate. -/
structure Subtone (d : Stage) (f : VF) : Prop where
  rate : ∃ M, Tab (d.highLate.box d.b) f M
  beat : ∀ x ∈ d.Ω, d.low.Beat (fun t => f (t, x))
  mute : ∀ p ∈ d.b.slab d.all, p.1 ∉ Ioo d.low.a d.low.b → f p = 0

namespace Subtone

variable {f g : VF} {x : AsymptoticVector3} (h : Subtone d f)
include h

lemma reg : RegularOn f d.b.dom := h.rate.choose_spec.reg

lemma add (k : Subtone d g) : Subtone d (f + g) :=
  ⟨⟨_, h.rate.choose_spec.add k.rate.choose_spec⟩, fun _ hx => (h.beat _ hx).add (k.beat _ hx),
    fun _ hp ht => by rw [Pi.add_apply, h.mute _ hp ht, k.mute _ hp ht, add_zero]⟩

lemma sub (k : Subtone d g) : Subtone d (f - g) :=
  ⟨⟨_, h.rate.choose_spec.sub k.rate.choose_spec⟩, fun _ hx => (h.beat _ hx).sub (k.beat _ hx),
    fun _ hp ht => by rw [Pi.sub_apply, h.mute _ hp ht, k.mute _ hp ht, sub_self]⟩

lemma mul {L : Sq} {M N}
    (hl : Tab (d.highLate.box d.b) L M)
    (hs : Tab (d.soft.box d.b) L N) :
    Subtone d (fun p => L p *ᵥ f p) :=
  ⟨⟨_, hl.mulVec h.rate.choose_spec⟩,
    fun _ hx => (h.beat _ hx).bilinear (hs.soft le_rfl le_rfl (by intros; exact le_rfl) hx)
      (mulVecBilin 𝓡 𝓡).flip,
    fun _ hp ht => by rw [h.mute _ hp ht, mulVec_zero]⟩

variable (l : OK d)
include l

lemma band : ∃ M, Tab (RateBox d) f M := by
  obtain ⟨M, hm⟩ := h.rate
  refine ⟨M, Tab.of_slice l.board h.reg hm.nonneg (fun _ _ => rfl)
    (fun t ht hu => ?_)⟩
  rcases le_total t d.low.a with he | he
  · exact (Tab.zero.mono hm.nonneg).congr l.board.openΩ.isOpen
      (fun _ hx => h.mute _ ⟨ht, hx⟩ (fun g => he.not_gt g.1))
  · exact hm.slice hu ⟨he, ht.2⟩

omit l in
lemma pre (ht : t ∈ d.all) (he : t ≤ d.low.a) (hx : x ∈ d.Ω) :
    integrate d.desk.start f (t, x) = 0 := by
  refine (intervalIntegral_congr (g := fun _ => 0) ?_).trans (by simp)
  rw [uIcc_of_le ht.1]
  exact fun _ hs => h.mute _ ⟨⟨hs.1, hs.2.trans ht.2⟩, hx⟩
    (fun g => (hs.2.trans he).not_gt g.1)

lemma split_low (ht : t ∈ d.b.U) (hx : x ∈ d.Ω) :
    integrate d.desk.start f (t, x) = integrate d.low.a f (t, x) := by
  have n := (reg_column h.reg hx).ni
  have e := n.intervalIntegral_adjacent l.board.interval (l.span l.enter) d.low.left ht
  exact e.symm.trans (by
    change integrate d.desk.start f (_, x) + _ = _
    rw [h.pre (l.useLate l.openLate) le_rfl hx, zero_add]; rfl)

lemma primitive : Subtone d (integrate d.desk.start f) := by
  refine ⟨⟨_, (h.rate.choose_spec.integrate l.board l.lateDrum l.openLate).congr
      l.board.isOpen (fun _ hp => h.split_low l hp.1 hp.2)⟩,
    fun _ hx => (h.beat _ hx).primitive.congr (fun _ ht => h.split_low l ht hx), ?_⟩
  rintro ⟨t, x⟩ ⟨ht, hx⟩ g
  rcases le_or_gt t d.low.a with he | he
  · exact h.pre ht he hx
  have hb : d.low.b ≤ t := le_of_not_gt (fun ht => g ⟨he, ht⟩)
  have n := (h.beat _ hx).reg.ni
  rw [h.split_low l (l.span ht) hx]
  refine (n.intervalIntegral_adjacent l.board.interval d.low.left d.low.right
    (l.span ht)).symm.trans ?_
  rw [(h.beat _ hx).mean, zero_add]
  refine (intervalIntegral_congr (g := fun _ => 0) ?_).trans (by simp)
  rw [uIcc_of_le hb]
  have hb' := l.useLoop ⟨d.low.order, le_rfl⟩
  exact fun _ hs => h.mute _ ⟨⟨hb'.1.trans hs.1, hs.2.trans ht.2⟩, hx⟩
    (fun g => hs.1.not_gt g.2)

omit l
variable (s : Whole d r)
include s

lemma drift : Subtone d (Stage.drift d.g d.desk.start f) :=
  ((h.mul s.late_rate.F.transpose s.soft.F.transpose).primitive s.toOK).mul
    s.late_rate.invF.transpose s.soft.invF.transpose

lemma offset : Subtone d (Stage.offset d.g d.desk.start f) :=
  ((h.mul s.late_rate.invF s.soft.invF).primitive s.toOK).mul s.late_rate.F s.soft.F

lemma eddy : Subtone d (Vie.eddy d.g f) :=
  h.mul (s.late_rate.A.transpose.sub s.late_rate.A)
    (s.soft.A.transpose.sub s.soft.A)

lemma leray [Projection] (hp : d.b.Packed f) : Subtone d (d.g.leray d.Ω f) := by
  have R := s.vie.leray_vie s.board
  refine ⟨⟨_, R.tab ?_ hp h.rate.choose_spec⟩,
    fun _ => s.vie.beat_leray s.board rfl s.soft_move ⟨h.reg, hp⟩ h.beat,
    fun p hq ht => ?_⟩
  · rw [union_empty]; exact s.late_move
  have k := (s.vie.shot (s.span hq.1)).leray_shot s.board.openΩ
  exact ((k.congr (f := slice f p.1) (g := 0)
    (fun _ hx => h.mute _ ⟨hq.1, hx⟩ ht)) hq.2).trans (k.zero hq.2)

lemma beatJac (hx : x ∈ d.Ω) : d.low.Beat (fun t => d.g.jac f (t, x)) := by
  have b (j) : d.low.Beat (fun t => dirDerivWithin univ (asymptoticUnitVec j) (slice f t) x) :=
    Loop.Beat.cds_slice h.reg s.board.openΩ.isOpen h.beat hx [asymptoticUnitVec j]
  have bj : d.low.Beat (fun t => jacobianWithin univ (slice f t) x) := by
    have bc (j) : d.low.Beat (fun t => vecMulVec
      (dirDerivWithin univ (asymptoticUnitVec j) (slice f t) x) (asymptoticUnitVec j)) :=
      (b j).linear ((vecMulVecBilin 𝓡 𝓡).flip (asymptoticUnitVec j))
    refine (Loop.Beat.sum Finset.univ (fun j _ => bc j)).congr (fun t _ => ?_)
    ext i j
    simp [Matrix.sum_apply, vecMulVec_apply, jacobianWithin_apply, asymptoticUnitVec, Pi.single_apply]
  exact bj.bilinear
    (s.soft.invF.soft le_rfl le_rfl (by intros; exact le_rfl) hx)
    (LinearMap.mul 𝓡 AsymptoticMatrix3)

lemma quietJac (ht : t ∈ d.all) (he : t ∉ Ioo d.low.a d.low.b) (hx : x ∈ d.Ω) :
    d.g.jac f (t, x) = 0 := by
  exact jac_zero (eventually_of_mem
    (s.board.openΩ.isOpen.mem_nhds hx) (fun _ hy => h.mute _ ⟨ht, hy⟩ he))

end Subtone

lemma Whole.recv {Q : VF} {a} (s : Whole d r) (h : d.Spray Q a) : Subtone d Q := by
  refine ⟨h.band, h.beat, ?_⟩
  rintro ⟨t, x⟩ ⟨ht, hx⟩ hn
  have hc {u v : 𝓡} (hu : u < v) (huv : Icc u v ⊆ d.all)
      (he : ∀ y ∈ Ioo u v, y ∉ d.low.span) :
      EqOn (fun t => Q (t, x)) (fun _ => 0) (Icc u v) :=
    EqOn.of_subset_closure
      (fun _ hy => h.shut _ ⟨huv (Ioo_subset_Icc_self hy), hx⟩ (he _ hy))
      ((reg_column h.band.choose_spec.reg hx).continuousOn.mono (huv.trans s.span))
      continuousOn_const Ioo_subset_Icc_self (closure_Ioo hu.ne).ge
  rcases le_or_gt t d.low.a with hl | hl
  · exact hc s.launch (Icc_subset_Icc_right s.openLate.2)
      (fun _ hy hy' => hy.2.not_ge hy'.1) ⟨ht.1, hl⟩
  · have hb : d.low.b ≤ t := le_of_not_gt (fun h => hn ⟨hl, h⟩)
    exact hc s.last (Icc_subset_Icc_left (s.launch.le.trans d.low.order))
      (fun _ hy hy' => hy.1.not_ge hy'.2) ⟨hb, ht.2⟩

/-! ## Picard iteration -/

structure Tune (w : Booth d) (a : ℝ) : Prop where
  spray : d.Spray w.input a
  zeroS : w.S = 0
  beat : Subtone d w.m
  bound : ∀ q ∈ d.b.slab d.all, ‖w.m q‖ ≤ cost 546 * a
  defect : ∀ q ∈ d.b.slab d.all, ‖w.credit q‖ ≤ (cost 814)⁻¹ * a
  vacuum : ∀ q ∈ d.b.slab d.all, (∀ s ∈ d.all, d.g.B (s, q.2) = 0) → w.m q = 0

namespace Echo

abbrev cheap := Real.exp (p.S 207)
abbrev ratio := Stage.slow * cheap

omit [Scale] in
lemma pos : 0 < ratio := mul_pos (Real.exp_pos _) (Real.exp_pos _)

def echo (d : Stage) (f : VF) :=
  drift d.g d.desk.start (Vie.eddy d.g f)

variable (s : Whole d r) {f : VF} {x : AsymptoticVector3}

/-- Bounds on the low interval. -/
def Low (d : Stage) (f : VF) (M : ℝ) : Prop :=
  ∀ q ∈ d.b.slab d.low.span, ‖f q‖ ≤ M

variable {M : ℝ}

lemma Low.full (h : Low d f M) (hn : 0 ≤ M) (hf : Subtone d f) :
    ∀ q ∈ d.b.slab d.all, ‖f q‖ ≤ M := by
  intro q hq
  by_cases ht : q.1 ∈ Ioo d.low.a d.low.b
  · exact h q ⟨Ioo_subset_Icc_self ht, hq.2⟩
  rw [hf.mute _ hq ht, norm_zero]
  exact hn

include s

lemma tone (hf : Subtone d f) : Subtone d (echo d f) :=
  (hf.eddy s).drift s

lemma holds : d.b.Holds d.v.W (echo d f) :=
  s.natural_drift.holds (s.support.eddy f)

lemma cheapB (q) (hq : q ∈ d.b.slab d.low.span) : ‖d.g.B q‖ ≤ cheap := by
  change ‖(d.g.A q)ᵀ - d.g.A q‖ ≤ _
  trop [s.cheap q hq]

lemma kick (hf : Subtone d f) (h : Low d f (cheap * M)) :
    Low d (integrate d.low.a f) (ratio * M) := by
  rintro ⟨t, x⟩ ⟨ht, hx⟩
  unfold ratio
  rw [mul_assoc, ← s.width]
  exact (hf.beat _ hx).norm_primitive (fun _ hu => h _ ⟨hu, hx⟩) ht

section
variable [HarmonicTransfer.FarApart]

omit s [Scale] in
lemma gain : ratio < 1 := by trop

lemma price (hf : Subtone d f) (hn : 0 ≤ M)
    (h : Low d (integrate d.low.a (Vie.eddy d.g f)) M) : Low d (echo d f) M := by
  let m := echo d f
  have hm := tone s hf
  have hk := hm.mul s.late_rate.A.transpose s.soft.A.transpose
  let k : VF := fun q => (d.g.A q)ᵀ *ᵥ m q
  change Subtone d k at hk
  refine (AbsorptionTest.boundsOn _ _).absorb_max hn gain ?_ ?_
  · obtain ⟨C, hC⟩ := hm.rate
    exact ⟨C, fun _ hq => hC.norm ⟨d.low.within hq.1, hq.2⟩ (s.lowLate hq.1)⟩
  rintro B _ hb ⟨t, x⟩ ⟨ht, hx⟩
  have kl : Low d k (cheap * B) := by
    intro q hq
    change ‖(d.g.A q)ᵀ *ᵥ echo d f q‖ ≤ _
    trop [hb q hq, s.cheap q hq]
  have eq := interval_eq_sub (f := Vie.eddy d.g f - k) s.board hm.reg d.low.left
    (d.low.within ht) hx (fun u hu => (Transport.force (p := (u, x)) s.board s.vie (s.span s.enter)
      (hf.eddy s).reg ⟨d.low.within (d.low.to_mem ht hu), hx⟩).eqn)
  rw [hm.mute (d.low.a, x) ⟨s.useLate s.openLate, hx⟩ (fun g => lt_irrefl _ g.1), sub_zero] at eq
  change integrate d.low.a _ _ = _ at eq
  rw [← eq, (natural_integrate s.board d.low.left).sub (hf.eddy s).reg hk.reg ⟨d.low.within ht, hx⟩,
    Pi.sub_apply]
  trop [h (t, x) ⟨ht, hx⟩, kick s hk kl (t, x) ⟨ht, hx⟩]

lemma first {Q a} (h : d.Spray Q a) : Low d (echo d Q) (cost 546 * a) := by
  have hf := s.recv h
  refine price s hf (mul_nonneg (Real.exp_pos _).le h.nonneg) ?_
  obtain ⟨w, n, pw, e, b⟩ := h.mass
  have hw : Mass d.low.a d.low.b w (cost 545 * a) := ⟨d.low.order, n, pw, b⟩
  rintro ⟨t, x⟩ ⟨ht, hx⟩
  have := (hw.part ht).charge (c := cheap) (show (0 : ℝ) < 1 from zero_lt_one)
    (Real.exp_pos _).le ((reg_column (hf.eddy s).reg hx).ni.mono
      (s.board.interval.out d.low.left (d.low.within ht)))
    (fun u hu => by
      have hq : (u, x) ∈ d.b.slab d.low.span := ⟨⟨hu.1, hu.2.trans ht.2⟩, hx⟩
      rw [Vie.eddy, one_mul]
      trop [cheapB s _ hq, e _ hq])
  rw [one_mul] at this
  exact this.trans (by trop [h.nonneg])

lemma shrink {g} (hf : Subtone d f) (hg : Subtone d g)
    (hn : 0 ≤ M) (h : Low d (f - g) M) :
    Low d (echo d f - echo d g) (ratio * M) := by
  have hd := hf.sub hg
  have hk : Low d (Vie.eddy d.g (f - g)) (cheap * M) := by
    intro q hq
    rw [Vie.eddy]
    trop [cheapB s _ hq, h q hq]
  have hr := price s hd (mul_nonneg pos.le hn) (kick s (hd.eddy s) hk)
  intro q hq
  have en : Natural d.b d.desk.start (echo d) :=
    s.natural_drift.comp (natural_matrix s.board (s.span s.enter) s.vie.regB)
  rw [← en.sub hf.reg hg.reg ⟨d.low.within hq.1, hq.2⟩]
  exact hr q hq

end

def reply (d : Stage) (Q f : VF) :=
  Q + d.g.leray d.Ω (echo d f)

variable {Q : VF}

lemma payload (hf : Subtone d f) : d.b.Payload (echo d f) :=
  ⟨(tone s hf).reg, _, s.venue.outer, s.venue.workspace, holds s⟩

lemma sent [Projection] (hq : Subtone d Q) (hf : Subtone d f) :
    Subtone d (reply d Q f) :=
  hq.add ((tone s hf).leray s (payload s hf).packed)

variable [NearlyInternal.ColKernelTheory]

lemma leray {m} (hm : Subtone d m) (hk : d.b.Holds d.v.W m) (hn : 0 ≤ M)
    (hl : Low d m M) :
    Low d (d.g.leray d.Ω m) M := by
  rintro ⟨t, x⟩ ⟨ht, hx⟩
  have hu := d.low.within ht
  exact (s.vie.shot hu).out_norm s.board.openΩ
    (m := slice m t)
    ⟨reg_slice hm.reg hu, _, s.venue.outer, s.venue.workspace, hk _ hu⟩
    (fun y hy => hl (t, y) ⟨ht, hy⟩) hn _

variable [Projection]

lemma resound {g} (hf : Subtone d f) (hg : Subtone d g)
    (hn : 0 ≤ M) (hd : Low d (echo d f - echo d g) M) :
    Low d (reply d Q f - reply d Q g) M := by
  intro q hq
  rw [reply, reply, add_sub_add_left_eq_sub,
    ← (s.vie.leray_vie s.board).sub (payload s hf) (payload s hg)
      ⟨d.low.within hq.1, hq.2⟩]
  exact leray s ((tone s hf).sub (tone s hg)) ((holds s).sub (holds s)) hn hd q hq

variable [HarmonicTransfer.FarApart]

lemma picard {a} (h : d.Spray Q a) (n : ℕ) :
    ∃ f, Subtone d f ∧ Low d (echo d f) (cost 546 * a) ∧
      Low d (f - reply d Q f) (ratio ^ n * (cost 546 * a)) := by
  have ha := mul_nonneg (Real.exp_pos (p.B 546)).le h.nonneg
  have hq := s.recv h
  induction n with
  | zero =>
    rw [pow_zero, one_mul]
    have he := first s h
    refine ⟨Q, hq, he, fun q hp => ?_⟩
    rw [reply, sub_add_cancel_left, Pi.neg_apply, norm_neg]
    exact leray s (tone s hq) (holds s) ha he q hp
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    obtain ⟨f, hf, hb, hd⟩ := ih
    have hk := sent s hq hf
    have hn := mul_nonneg (pow_nonneg pos.le n) ha
    have he := shrink s hf hk hn hd
    refine ⟨_, hk, fun q hp => ?_, resound s hf hk (mul_nonneg pos.le hn) he⟩
    have hr := he q hp
    rw [Pi.sub_apply] at hr
    have hc := mul_le_of_le_one_left ha (pow_le_one₀ pos.le gain.le (n := n + 1))
    rw [pow_succ', mul_assoc] at hc
    rw [← sub_sub_self (echo d f q) (echo d (reply d Q f) q)]
    trop [hb q hp, hr.trans hc]

end Echo

open Echo

/-- The particular solution. Only approximate dynamics are required;
in particular there is no infinite sum. -/
lemma Whole.tune [NearlyInternal.ColKernelTheory] [Projection] [HarmonicTransfer.FarApart]
    (s : Whole d r) {Q a} (h : d.Spray Q a) :
    ∃ w : Booth d, Tune w a ∧ w.input = Q := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one
    (show 0 < (cost 814)⁻¹ / cost 546 from
      div_pos (inv_pos.mpr (Real.exp_pos _)) (Real.exp_pos _)) gain
  obtain ⟨f, hf, hb, hd⟩ := picard s h n
  have hk := sent s (s.recv h) hf
  let w : Booth d :=
    ⟨echo d f, Echo.reply d Q f, 0, (tone s hf).band s.toOK, hk.band s.toOK, ⟨_, Tab.zero⟩, holds s⟩
  have hw : w.input = Q := add_sub_cancel_right _ _
  have ha := mul_nonneg (Real.exp_pos (p.B 546)).le h.nonneg
  refine ⟨w, ⟨hw.symm ▸ h, rfl, tone s hf, hb.full ha (tone s hf), ?_,
    fun q hq he => s.natural_drift.zero_at (s.span hq.1) hq.2 (fun t ht => by
      rw [Vie.eddy, he t (ordConnected_Icc.uIcc_subset s.enter hq.1 ht), zero_mulVec])⟩, hw⟩
  intro q hq
  have hmul := mul_nonneg (pow_nonneg pos.le n) ha
  have he := (shrink s hf hk hmul hd).full (mul_nonneg pos.le hmul)
    ((tone s hf).sub (tone s hk)) q hq
  rw [eq_sub_of_add_eq (w.quiet s.toOK hq.1 hq.2 (fun _ _ => rfl)).symm]
  refine he.trans ((mul_le_of_le_one_left hmul gain.le).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((le_div_iff₀ (Real.exp_pos _)).mp hn.le) h.nonneg

lemma spray_zero : d.Spray 0 0 where
  nonneg := le_rfl
  band := ⟨_, Tab.zero⟩
  pose := by rw [mul_zero]; exact Tab.zero
  shut := fun _ _ _ => rfl
  beat := fun _ _ => .zero
  harmonic q _ := by
    have e : d.g.jac 0 q = 0 := jac_zero EventuallyEq.rfl
    simp [e, STF]
  mass := ⟨fun _ => 0, .const _, fun _ _ => le_rfl, fun _ _ => by simp, by simp⟩

lemma Tune.flat {w : Booth d} {a} (h : Tune w a) : w.Flat := h.spray.harmonic

lemma Tune.velocity [Projection] (s : Whole d r) {w : Booth d} {a} (h : Tune w a) :
    Subtone d w.v := by
  rw [w.velocity]
  exact (s.recv h.spray).add (h.beat.leray s (w.payload s.toOK).packed)

lemma Tune.y [Projection] (s : Whole d r) {w : Booth d} {a} (h : Tune w a) :
    Subtone d w.y :=
  (h.velocity s).offset s

end

/-! ## Campaign -/

variable [Params]

/-- A residual response w with a low particular z removed.
Use zero spray to cover the case of no low excitation.
`err` is the (possibly enlarged) error allowance.

All equations on working spans, regularity through collars. -/
class Campaign where
  d : Stage
  r : Cut
  ι : Type
  κ : Type
  σ : Type
  [rowIndex : Index ι]
  [targetIndex : Index κ]
  [signalIndex : Index σ]
  F : Film ι σ
  P : Panel κ σ
  c : Contest σ
  team : Team
  w : Booth d
  z : Booth d
  fuel : ℝ
  err : ℝ
  host : d.Hosting r P F
  contest : d.Case r P c team
  tune : Tune z fuel
  err_nn : 0 ≤ err
  flat : w.Flat
  credit : ∀ q ∈ d.b.slab d.all, ‖w.credit q‖ ≤ cost 812.45 * err
  pre : ∀ q ∈ d.b.slab d.all, q.1 ≤ start → ‖w.input q‖ ≤ err
  now : ∀ q ∈ d.b.slab span, ‖w.input q - team.Q q‖ ≤ err
  story : EqOn w.S (F.stress d c.signal (w.M + z.M)) (d.b.slab d.all)

namespace Campaign
attribute [implicit_reducible, scoped instance] rowIndex targetIndex signalIndex

variable [Campaign]

lemma whole : Whole d r := host.whole
lemma ok : OK d := whole.toOK
lemma size_nn : 0 ≤ c.size := contest.ok.nonneg
lemma fuel_nn : 0 ≤ fuel := tune.spray.nonneg

lemma no_action {q} (hq : q ∈ d.b.slab d.early) : w.S q = 0 := by
  have ha : q ∈ d.b.slab d.all := ⟨ok.useEarly hq.1, hq.2⟩
  have h i : F.actor i q = 0 :=
    by_contradiction (fun hn => (host.film.order i _ ha hn).1.not_ge hq.1.2)
  rw [story ha, Film.stress]
  simp [h, total_zero]

variable [HarmonicTransfer.FarApart] [NearlyInternal.ColKernelTheory]

lemma early {t} (ht : t ∈ d.early)
    (h : ∀ q ∈ d.b.slab d.all, q.1 ≤ t → ‖w.input q‖ ≤ err) :
    ∀ q ∈ d.b.slab d.all, q.1 ≤ t →
      ‖w.m q‖ ≤ cost 812.46 * err ∧ ‖w.v q‖ ≤ cost 812.46 * err := by
  have he : d.b.slab (Icc d.desk.start t) ⊆ d.b.slab d.early :=
    prod_mono (Icc_subset_Icc_right ht.2) subset_rfl
  have ha := he.trans (prod_mono ok.useEarly subset_rfl)
  intro q hq hqt
  have hw := w.early ok ht (fun _ hp => no_action (he hp))
    (mul_nonneg (Real.exp_pos _).le err_nn) (fun _ hp => credit _ (ha hp))
    (fun _ hp => (h _ (ha hp) hp.1.2).trans (by trop [err_nn])) q ⟨⟨hq.1.1, hqt⟩, hq.2⟩
  have hb : cost 812.4 * (cost 812.45 * err) ≤ cost 812.46 * err := by trop [err_nn]
  exact ⟨hw.1.trans hb, hw.2.trans hb⟩

lemma pre_bound {q} (hq : q ∈ d.b.slab d.all) (ht : q.1 ≤ start) :
    ‖w.m q‖ ≤ cost 812.46 * err ∧ ‖w.v q‖ ≤ cost 812.46 * err :=
  early (ok.useLow ok.lowStart) pre q hq ht

end Campaign

end PressureFeedback.PressureLaw.Stage

end

end OAI.MathematicalPhysics.NavierStokes
